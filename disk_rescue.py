#!/usr/bin/env python3
"""
Disk Rescue - recover chosen folders from an NTFS drive whose file system is
damaged ("disk structure is corrupted and unreadable", RAW, won't mount).

It reads the raw drive (read-only), finds NTFS file records itself, rebuilds the
folder tree, and lets you tick the folders you want copied to another drive.

Run:  python disk_rescue.py   (it asks for Administrator/sudo rights itself; Windows shows the UAC prompt)
Needs only Python 3.8+. Use --no-elevate to skip the permission request (e.g. for disk image files).

Source can be a physical drive (\\\\.\\PhysicalDrive1, /dev/sdb) or a disk image file.
Never saves anything onto the source drive. Runs locally; nothing leaves your PC.
"""
import csv
import json
import os
import re
import secrets
import socket
import struct
import sys
import threading
import time
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import urlparse, parse_qs

ALIGN = 4096
CHUNK = 4 * 1024 * 1024


def u16(b, o): return struct.unpack_from("<H", b, o)[0]
def u32(b, o): return struct.unpack_from("<I", b, o)[0]
def u64(b, o): return struct.unpack_from("<Q", b, o)[0]


# ----------------------------------------------------------- raw device I/O ---
def get_size(path, f):
    try:
        if os.path.isfile(path):
            return os.path.getsize(path)
    except OSError:
        pass
    if os.name == "nt":
        try:
            import ctypes
            import ctypes.wintypes as wt
            import msvcrt
            k = ctypes.windll.kernel32
            k.DeviceIoControl.argtypes = [wt.HANDLE, wt.DWORD, wt.LPVOID, wt.DWORD, wt.LPVOID,
                                          wt.DWORD, ctypes.POINTER(wt.DWORD), wt.LPVOID]
            k.DeviceIoControl.restype = wt.BOOL
            buf = ctypes.c_longlong(0)
            ret = wt.DWORD(0)
            if k.DeviceIoControl(msvcrt.get_osfhandle(f.fileno()), 0x7405C, None, 0,
                                 ctypes.byref(buf), 8, ctypes.byref(ret), None):
                return buf.value
        except Exception:
            pass
    try:
        return f.seek(0, 2)
    except OSError:
        return 0


class Device:
    """Read-only, sector-aligned reader. Unreadable blocks come back as zeros."""

    def __init__(self, path):
        self.path = path
        self.f = open(path, "rb", buffering=0)
        self.size = get_size(path, self.f)
        self.bad = 0
        self.lock = threading.Lock()

    def close(self):
        try:
            self.f.close()
        except OSError:
            pass

    def read(self, off, n):
        if n <= 0 or off < 0:
            return b""
        if self.size:
            n = min(n, max(0, self.size - off))
            if n <= 0:
                return b""
        a0 = off // ALIGN * ALIGN
        a1 = -(-(off + n) // ALIGN) * ALIGN
        with self.lock:
            data = self._raw(a0, a1 - a0)
        return data[off - a0: off - a0 + n]

    def _raw(self, off, n):
        out = bytearray()
        pos, end = off, off + n
        while pos < end:
            m = min(CHUNK, end - pos)
            try:
                self.f.seek(pos)
                b = self.f.read(m)
                if len(b) < m:
                    b += b"\0" * (m - len(b))
                out += b
            except OSError:
                for p in range(pos, pos + m, ALIGN):
                    try:
                        self.f.seek(p)
                        b = self.f.read(ALIGN)
                        out += b + b"\0" * (ALIGN - len(b))
                    except OSError:
                        out += b"\0" * ALIGN
                        self.bad += 1
            pos += m
        return bytes(out)


# ------------------------------------------------------------ NTFS parsing ---
def parse_boot(b):
    if len(b) < 512 or b[3:11] != b"NTFS    " or b[510:512] != b"\x55\xaa":
        return None
    bps = u16(b, 0x0B)
    spc = b[0x0D]
    if bps not in (512, 1024, 2048, 4096) or spc == 0:
        return None
    if spc > 128:
        spc = 1 << (256 - spc)
    cl = bps * spc
    c = struct.unpack_from("b", b, 0x40)[0]
    rec = c * cl if c > 0 else 1 << (-c)
    if rec < 512 or rec > 65536 or rec & (rec - 1):
        return None
    return dict(bps=bps, cluster=cl, rec=rec, size=(u64(b, 0x28) + 1) * bps,
                mft=u64(b, 0x30) * cl)


def apply_fixup(raw):
    n = len(raw)
    uo, uc = u16(raw, 4), u16(raw, 6)
    if uc < 2 or uo + uc * 2 > n or (uc - 1) * 512 > n:
        return None
    b = bytearray(raw)
    usn = raw[uo:uo + 2]
    for i in range(1, uc):
        e = i * 512
        if b[e - 2:e] != usn:
            return None
        b[e - 2:e] = raw[uo + 2 * i:uo + 2 * i + 2]
    return b


def decode_runs(b):
    runs, i, lcn, n = [], 0, 0, len(b)
    while i < n:
        h = b[i]
        if h == 0:
            break
        ls, os_ = h & 15, h >> 4
        i += 1
        if ls == 0 or i + ls + os_ > n:
            break
        length = int.from_bytes(b[i:i + ls], "little")
        i += ls
        if os_ == 0:
            runs.append((None, length))
        else:
            lcn += int.from_bytes(b[i:i + os_], "little", signed=True)
            runs.append((lcn, length))
        i += os_
    return runs


def parse_record(raw):
    if raw[:4] != b"FILE" or len(raw) < 48:
        return None
    b = apply_fixup(raw)
    if b is None:
        return None
    attr_off, flags = u16(b, 0x14), u16(b, 0x16)
    if attr_off < 0x18 or attr_off >= len(b):
        return None
    names, datas = [], []
    off, n = attr_off, len(b)
    while off + 16 <= n:
        t = u32(b, off)
        if t == 0xFFFFFFFF:
            break
        ln = u32(b, off + 4)
        if ln < 16 or off + ln > n or ln % 8:
            break
        nonres, nlen = b[off + 8], b[off + 9]
        if t == 0x30 and not nonres:
            cl, co = u32(b, off + 16), u16(b, off + 20)
            c = off + co
            if cl >= 66 and c + 66 <= n:
                par = u64(b, c)
                nl, ns = b[c + 64], b[c + 65]
                nm = bytes(b[c + 66:c + 66 + nl * 2]).decode("utf-16-le", "replace")
                names.append((ns, nm, par & 0xFFFFFFFFFFFF, par >> 48))
        elif t == 0x80 and nlen == 0:
            af = u16(b, off + 12)
            if not nonres:
                cl, co = u32(b, off + 16), u16(b, off + 20)
                datas.append(dict(res=bytes(b[off + co:off + co + cl]), vcn=0, size=cl,
                                  init=cl, flags=af, runs=None))
            elif off + 64 <= n:
                ro = u16(b, off + 32)
                datas.append(dict(res=None, vcn=u64(b, off + 16), size=u64(b, off + 48),
                                  init=u64(b, off + 56), flags=af,
                                  runs=decode_runs(bytes(b[off + ro:off + ln]))))
        off += ln
    return dict(num=u32(b, 0x2C) if attr_off >= 0x30 else None, seq=u16(b, 0x10),
                inuse=bool(flags & 1), isdir=bool(flags & 2),
                base=u64(b, 0x20) & 0xFFFFFFFFFFFF, names=names, datas=datas)


class Rec:
    __slots__ = ("num", "seq", "inuse", "isdir", "name", "parent", "pseq", "size",
                 "init", "res", "runs", "dflags")


class Index:
    def __init__(self):
        self.recs = {}
        self.ext = []
        self.children = {}
        self.tparent = {}
        self.synth = 1 << 40

    def add(self, num, p):
        if p["base"]:
            self.ext.append(p)
            return
        if num is None:
            num = p["num"]
        if num is None:
            self.synth += 1
            num = self.synth
        names = [x for x in p["names"] if x[0] != 2] or p["names"]
        if not names:
            return
        ns, nm, par, pseq = sorted(names, key=lambda x: 0 if x[0] in (1, 3) else 1)[0]
        old = self.recs.get(num)
        if old is not None and (old.inuse or (not p["inuse"] and old.seq >= p["seq"])):
            return
        r = Rec()
        r.num, r.seq, r.inuse, r.isdir, r.name = num, p["seq"], p["inuse"], p["isdir"], nm
        r.parent, r.pseq = par, pseq
        r.size = r.init = 0
        r.res = None
        r.runs = []
        r.dflags = 0
        ds = sorted(p["datas"], key=lambda d: d["vcn"])
        for d in ds:
            if d["vcn"] == 0:
                r.size, r.init, r.dflags, r.res = d["size"], d["init"], d["flags"], d["res"]
            if d["runs"]:
                r.runs += d["runs"]
        self.recs[num] = r

    def finish(self):
        for p in self.ext:  # extension records: more data runs of a big/fragmented file
            r = self.recs.get(p["base"])
            if r is None:
                continue
            for d in sorted(p["datas"], key=lambda d: d["vcn"]):
                if d["runs"]:
                    r.runs += d["runs"]
        self.ext = []
        ch, tp = {}, {}
        for num, r in self.recs.items():
            if num == 5 or (num < 24 and num < (1 << 40)):
                continue
            pr = self.recs.get(r.parent)
            if r.parent == 5:
                node = 5
            elif pr is not None and pr.isdir and not (pr.inuse and r.inuse and pr.seq != r.pseq):
                node = r.parent
            else:
                node = -(r.parent + 2)
                ch.setdefault(-1, set()).add(node)
            ch.setdefault(node, []).append(num)
            tp[num] = node
        for g in ch.get(-1, ()):
            tp[g] = -1
        self.children = ch
        self.tparent = tp

    # -- tree helpers
    def node_name(self, node):
        if node == 5:
            return ""
        if node == -1:
            return "[Orphaned - parent folder lost]"
        if node < -1:
            pn = -node - 2
            pr = self.recs.get(pn)
            return f"{pr.name} (record {pn})" if pr else f"unknown_folder_{pn}"
        return self.recs[node].name

    def path_parts(self, node):
        parts, seen = [], set()
        while node != 5 and node not in seen:
            seen.add(node)
            parts.append(self.node_name(node))
            if node == -1:
                break
            node = self.tparent.get(node, -1)
        return parts[::-1]

    def listing(self, node, show_deleted, cap=5000):
        out = []
        if node == -1:
            kids = [(g, True) for g in sorted(self.children.get(-1, ()))]
            for g, _ in kids:
                out.append(dict(id=g, name=self.node_name(g), isdir=True, size=0, deleted=False))
            return out, False
        nums = self.children.get(node, [])
        items = []
        for n in nums:
            r = self.recs[n]
            if r.inuse or show_deleted:
                items.append(r)
        items.sort(key=lambda r: (not r.isdir, r.name.lower()))
        trunc = len(items) > cap
        for r in items[:cap]:
            out.append(dict(id=r.num, name=r.name, isdir=r.isdir, size=r.size, deleted=not r.inuse))
        if node == 5 and self.children.get(-1):
            out.append(dict(id=-1, name=self.node_name(-1), isdir=True, size=0, deleted=False))
        return out, trunc

    def collect(self, node, include_deleted):
        """Yield (Rec, relative path parts) for every file under node."""
        if node >= 0 and node in self.recs and not self.recs[node].isdir:
            r = self.recs[node]
            yield r, self.path_parts(self.tparent.get(node, 5)) + [r.name]
            return
        base = self.path_parts(node) if node != 5 else []
        stack = [(node, base)]
        while stack:
            nd, parts = stack.pop()
            kids = self.children.get(nd, [])
            if nd == -1:
                kids = list(self.children.get(-1, ()))
                for g in kids:
                    stack.append((g, parts + [self.node_name(g)]))
                continue
            for n in kids:
                r = self.recs[n]
                if not r.inuse and not include_deleted:
                    continue
                if r.isdir:
                    stack.append((n, parts + [r.name]))
                else:
                    yield r, parts + [r.name]
            if nd == 5 and self.children.get(-1):
                stack.append((-1, [self.node_name(-1)]))


# ------------------------------------------------------ finding the volume ---
GPT_TYPES = {
    "a2a0d0ebe5b9334487c068b6b72699c7": "Basic data (NTFS/exFAT/FAT)",
    "28732ac11ff8d211ba4b00a0c93ec93b": "EFI system",
    "16e3c9e35c0bb84d817df92df00215ae": "Microsoft reserved",
    "a4bb94ded106404da16abfd50179d6ac": "Windows recovery",
}

def probe(dev, info=None):
    vols, seen = [], set()
    info = info if info is not None else []

    def add(start, size, kind, label):
        if start in seen or start < 0:
            return
        b = parse_boot(dev.read(start, 512))
        note = "NTFS boot sector OK"
        if not b and size >= 4096:
            bb = parse_boot(dev.read(start + size - 512, 512))
            if bb:
                b, note = bb, "boot sector damaged - using the backup copy"
        if not b:
            if kind != "ntfs-like":
                return
            note = "boot sector damaged - guessing layout (4 KB clusters)"
        seen.add(start)
        vols.append(dict(index=len(vols), start=start, size=(b["size"] if b else size),
                         boot=b, desc=f"{label}, {((b['size'] if b else size) or 0) / 1e9:.1f} GB - {note}"))

    sec0 = dev.read(0, 4096)
    lba = 512
    gpt = None
    if sec0[512:520] == b"EFI PART":
        gpt, lba = dev.read(512, 512), 512
    elif sec0[4096:4104] == b"EFI PART" or dev.read(4096, 8) == b"EFI PART":
        gpt, lba = dev.read(4096, 512), 4096
    if gpt:
        ent_lba, cnt, esz = u64(gpt, 72), u32(gpt, 80), u32(gpt, 84)
        if 0 < cnt <= 256 and 128 <= esz <= 1024:
            ents = dev.read(ent_lba * lba, cnt * esz)
            BASIC = bytes.fromhex("A2A0D0EBE5B9334487C068B6B72699C7")
            for i in range(cnt):
                e = ents[i * esz:(i + 1) * esz]
                if len(e) < 128 or e[:16] == b"\0" * 16:
                    continue
                s, last = u64(e, 32), u64(e, 40)
                kind = "ntfs-like" if e[:16] == BASIC else "other"
                info.append(f"#{i + 1}: {GPT_TYPES.get(e[:16].hex(), 'other type')} at {s * lba / 1e9:.1f} GB, {(last - s + 1) * lba / 1e9:.1f} GB")
                add(s * lba, (last - s + 1) * lba, kind, f"Partition {i + 1} at {s * lba / 1e9:.1f} GB")
    elif sec0[510:512] == b"\x55\xaa":
        for i in range(4):
            e = sec0[446 + 16 * i: 462 + 16 * i]
            t, s, n = e[4], u32(e, 8), u32(e, 12)
            if t and t != 0xEE and n:
                info.append(f"#{i + 1}: type 0x{t:02x} at {s * 512 / 1e9:.1f} GB, {n * 512 / 1e9:.1f} GB")
                add(s * 512, n * 512, "ntfs-like" if t in (0x07, 0x17, 0x27) else "other",
                    f"Partition {i + 1} at {s * 512 / 1e9:.1f} GB")
    add(0, dev.size, "whole", "Whole device")
    if not vols:  # scan the start of the disk for an NTFS boot sector
        limit = min(dev.size or 2 << 30, 2 << 30)
        pos = 0
        while pos < limit and len(vols) < 8:
            buf = dev.read(pos, CHUNK)
            if not buf:
                break
            i = buf.find(b"NTFS    ")
            while i != -1:
                s = pos + i - 3
                if s % 512 == 0 and parse_boot(buf[i - 3:i + 509] if i >= 3 else b""):
                    add(s, 0, "whole", f"NTFS found at {s / 1e9:.1f} GB")
                i = buf.find(b"NTFS    ", i + 1)
            pos += CHUNK
    vols = [v for v in vols if not any(o is not v and o["boot"] and o["start"] + o["size"] - o["boot"]["bps"] == v["start"]
                                       for o in vols)]  # drop backup-boot-sector "volumes"
    for k, v in enumerate(vols):
        v["index"] = k
    if not vols and dev.size:  # last resort: assume NTFS fills the device
        seen.add(0)
        vols.append(dict(index=0, start=0, size=dev.size, boot=None,
                         desc=f"No NTFS signature found - raw scan of the whole device ({dev.size / 1e9:.1f} GB)"))
    return vols


def deep_scan(dev, progress, cancel):
    """Search the whole drive for NTFS volumes whose partition entry/boot sector is lost."""
    hits, mfts, seen_hit = [], [], set()
    size = dev.size
    pos, step, t0 = 0, CHUNK - 4096, time.time()
    NAME = "$MFT".encode("utf-16-le")
    while pos < size:
        if cancel.is_set():
            break
        buf = dev.read(pos, CHUNK)
        if not buf:
            break
        i = buf.find(b"NTFS    ")
        while i != -1:
            a = pos + i - 3
            if i >= 3 and a % 512 == 0 and a not in seen_hit and i + 509 <= len(buf):
                b = parse_boot(buf[i - 3:i + 509])
                if b and b["size"] >= 8 << 20:
                    seen_hit.add(a)
                    hits.append((a, b))
            i = buf.find(b"NTFS    ", i + 1)
        j = buf.find(NAME)
        while j != -1:
            for rs in (1024, 4096):
                base = j // rs * rs
                if buf[base:base + 4] == b"FILE" and base + rs <= len(buf):
                    q = parse_record(buf[base:base + rs])
                    if q and q["num"] in (0, None) and any(n[1] == "$MFT" for n in q["names"]):
                        runs = [r for d in q["datas"] for r in (d["runs"] or [])]
                        if runs and runs[0][0] is not None:
                            mfts.append((pos + base, runs[0][0], rs))
            j = buf.find(NAME, j + 1)
        pos += step
        el = max(time.time() - t0, 0.001)
        eta = (size - pos) / (pos / el) if pos else 0
        progress(100.0 * min(pos, size) / max(size, 1), len(hits) + len(mfts),
                 f"Searching the whole drive ({eta / 60:.0f} min left)")
    vols, seen = [], set()

    def mft_ok(st, b):
        q = parse_record(dev.read(st + b["mft"], b["rec"]))
        return bool(q and any(n[1] == "$MFT" for n in q["names"]))

    for a, b in sorted(hits):
        cands = [a]
        s2 = a - (b["size"] - b["bps"])
        if s2 >= 0 and s2 != a:
            cands.append(s2)
        chosen, note = None, ""
        for st in cands:
            if mft_ok(st, b):
                chosen = st
                note = "NTFS volume found" + ("" if st == a else " (first boot sector lost - used the backup copy)")
                break
        if chosen is None:
            chosen, note = a, "boot sector found, file table damaged"
        if chosen in seen:
            continue
        seen.add(chosen)
        vols.append(dict(start=chosen, size=b["size"], boot=b,
                         desc=f"Lost volume at {chosen / 1e9:.1f} GB, {b['size'] / 1e9:.1f} GB - {note}"))
    for a, lcn, rs in mfts:
        st = a - lcn * 4096
        if st < 0 or st % 512 or st in seen or any(v["start"] <= st < v["start"] + v["size"] for v in vols):
            continue
        seen.add(st)
        b = dict(bps=512, cluster=4096, rec=rs, size=size - st, mft=lcn * 4096)
        vols.append(dict(start=st, size=b["size"], boot=b,
                         desc=f"Lost volume at {st / 1e9:.1f} GB - file table found, boot sector lost (guessing 4 KB clusters)"))
    vols.sort(key=lambda v: v["start"])
    for k, v in enumerate(vols):
        v["index"] = k
    return vols


def load_index(dev, vol, progress, cancel):
    idx = Index()
    b, start, size = vol["boot"], vol["start"], vol["size"] or dev.size - vol["start"]
    rs = b["rec"] if b else 1024
    cl = b["cluster"] if b else 4096
    vol["cluster"] = cl
    vol["rec"] = rs
    done = False
    if b:
        p = parse_record(dev.read(start + b["mft"], rs))
        runs = []
        if p:
            for d in sorted(p["datas"], key=lambda d: d["vcn"]):
                runs += d["runs"] or []
        if runs:
            total = sum(l for _, l in runs if _ is not None) * cl
            num = 0
            doneb = 0
            for lcn, length in runs:
                if lcn is None:
                    num += length * cl // rs
                    continue
                o, e = start + lcn * cl, start + (lcn + length) * cl
                while o < e:
                    if cancel.is_set():
                        return idx
                    m = min(CHUNK, e - o)
                    buf = dev.read(o, m)
                    for k in range(0, len(buf) - rs + 1, rs):
                        raw = buf[k:k + rs]
                        if raw[:4] == b"FILE":
                            q = parse_record(raw)
                            if q:
                                idx.add(num + k // rs, q)
                    num += m // rs
                    o += m
                    doneb += m
                    progress(100.0 * doneb / max(total, 1), len(idx.recs), "Reading file table")
            done = len(idx.recs) > 16
    if not done:  # file table unreadable: carve the whole volume for file records
        idx = Index()
        o, e = start, start + size
        pos = o
        while pos < e:
            if cancel.is_set():
                break
            buf = dev.read(pos, min(CHUNK, e - pos))
            if not buf:
                break
            i = buf.find(b"FILE")
            while i != -1:
                if i % rs == 0 and i + rs <= len(buf):
                    q = parse_record(buf[i:i + rs])
                    if q:
                        idx.add(None, q)
                i = buf.find(b"FILE", i + 1)
            pos += len(buf)
            progress(100.0 * (pos - o) / max(e - o, 1), len(idx.recs), "Scanning whole drive for files")
    idx.finish()
    return idx


# ------------------------------------------------------------- extraction ---
BAD = re.compile(r'[<>:"|?*\x00-\x1f]')


def safe(name):
    n = BAD.sub("_", name).rstrip(" .")
    return n or "_"


class Stats:
    def __init__(self):
        self.files_ok = self.files_skipped = self.files_failed = self.files_partial = 0
        self.bytes_copied = self.total_bytes = self.total_files = 0
        self.current = ""


class Recovery:
    def __init__(self, dev, vol, idx, dest, nodes, include_deleted, resume, log):
        self.dev, self.vol, self.idx = dev, vol, idx
        self.dest = Path(dest)
        self.nodes, self.deleted, self.resume, self.log = nodes, include_deleted, resume, log
        self.stats = Stats()
        self.cancel = threading.Event()
        self.problems = []

    def write_file(self, r, fo):
        cl, start = self.vol["cluster"], self.vol["start"]
        if r.res is not None:
            fo.write(r.res[:r.size])
            return 0
        if r.dflags & 0x0001:
            raise IOError("compressed NTFS file (not supported yet)")
        if r.dflags & 0x4000:
            raise IOError("encrypted (EFS) file - cannot be read without the key")
        bad0, written = self.dev.bad, 0
        for lcn, length in r.runs:
            n = min(length * cl, r.size - written)
            if n <= 0:
                break
            if lcn is None:
                left = n
                while left:
                    m = min(left, CHUNK)
                    fo.write(b"\0" * m)
                    left -= m
            else:
                off = start + lcn * cl
                if self.dev.size and off + n > self.dev.size + cl:
                    raise IOError("file points outside the disk (damaged record)")
                left = n
                while left:
                    if self.cancel.is_set():
                        raise InterruptedError
                    m = min(left, CHUNK)
                    buf = self.dev.read(off, m)
                    if len(buf) < m:
                        buf += b"\0" * (m - len(buf))
                    pos = written + (n - left)
                    if pos < r.init:  # bytes past "initialised size" are defined as zero
                        k = min(m, r.init - pos)
                        buf = buf[:k] + b"\0" * (m - k)
                    else:
                        buf = b"\0" * m
                    fo.write(buf)
                    self.stats.bytes_copied += m
                    off += m
                    left -= m
            written += n
        if written < r.size:
            raise IOError(f"only {written} of {r.size} bytes mapped (damaged record)")
        return self.dev.bad - bad0

    def run(self):
        files = []
        for nd in self.nodes:
            files += list(self.idx.collect(nd, self.deleted))
        seen, plan = set(), []
        for r, parts in files:
            p = self.dest.joinpath(*[safe(x) for x in parts])
            if str(p).lower() in seen:
                p = p.with_name(f"{p.stem} (rec {r.num}){p.suffix}")
            seen.add(str(p).lower())
            plan.append((r, p))
        self.stats.total_files = len(plan)
        self.stats.total_bytes = sum(r.size for r, _ in plan if r.res is None)
        self.log(f"{len(plan)} files, {self.stats.total_bytes / 1e9:.2f} GB to recover.")
        self.dest.mkdir(parents=True, exist_ok=True)
        for r, p in plan:
            if self.cancel.is_set():
                self.log("Cancelled.")
                break
            self.stats.current = str(p)
            try:
                if self.resume and p.exists() and p.stat().st_size == r.size:
                    self.stats.files_skipped += 1
                    continue
                p.parent.mkdir(parents=True, exist_ok=True)
                part = p.with_name(p.name + ".partial")
                try:
                    with open(part, "wb") as fo:
                        bad = self.write_file(r, fo)
                    os.replace(part, p)
                except BaseException:
                    try:
                        part.unlink()
                    except OSError:
                        pass
                    raise
                if bad:
                    self.stats.files_partial += 1
                    self.problems.append((str(p), f"{bad} unreadable block(s) - file may be damaged"))
                    self.log(f"[!] {p.name}: {bad} unreadable block(s) replaced by zeros")
                if not r.inuse:
                    self.problems.append((str(p), "deleted file - content may be overwritten/erased"))
                self.stats.files_ok += 1
            except InterruptedError:
                self.log("Cancelled.")
                break
            except (IOError, OSError) as e:
                self.stats.files_failed += 1
                self.problems.append((str(p), str(e)))
                self.log(f"[x] {p.name}: {e}")
        try:
            with open(self.dest / "rescue_report.csv", "w", newline="", encoding="utf-8") as fh:
                w = csv.writer(fh)
                w.writerow(["file", "note"])
                w.writerows(self.problems)
        except OSError:
            pass
        s = self.stats
        self.log(f"Done. recovered={s.files_ok} skipped={s.files_skipped} failed={s.files_failed} "
                 f"damaged={s.files_partial}. Report: rescue_report.csv in the destination.")


# ----------------------------------------------------------- web server ---
TOKEN = secrets.token_urlsafe(16)
S = {"dev": None, "vols": [], "vol": None, "idx": None, "scan": {}, "scan_thread": None,
     "scan_cancel": threading.Event(), "rec": None, "rec_thread": None, "log": [],
     "lock": threading.Lock()}


def list_devices():
    out = []
    if os.name == "nt":
        for n in range(16):
            p = rf"\\.\PhysicalDrive{n}"
            try:
                f = open(p, "rb", buffering=0)
                sz = get_size(p, f)
                f.close()
                out.append(dict(name=f"PhysicalDrive{n}  ({sz / 1e9:.0f} GB)", path=p))
            except PermissionError:
                return out + [dict(name="! Not running as Administrator - drives hidden", path="")]
            except OSError:
                continue
    else:
        try:
            for d in sorted(os.listdir("/sys/block")):
                if d.startswith(("loop", "ram", "zram", "dm-")):
                    continue
                sz = int(open(f"/sys/block/{d}/size").read()) * 512
                out.append(dict(name=f"/dev/{d}  ({sz / 1e9:.0f} GB)", path=f"/dev/{d}"))
        except OSError:
            pass
    return out


def list_roots():
    roots = []
    if os.name == "nt":
        import string
        roots = [dict(name=f"{c}:\\", path=f"{c}:\\") for c in string.ascii_uppercase if os.path.exists(f"{c}:\\")]
    else:
        for base in ("/", "/mnt", "/media", "/Volumes", str(Path.home())):
            if os.path.isdir(base):
                roots.append(dict(name=base, path=base))
    return roots


def ls_dirs(path):
    out = dict(path=path, dirs=[], error=None, parent=None)
    try:
        for e in sorted(os.scandir(path), key=lambda e: e.name.lower()):
            try:
                if e.is_dir(follow_symlinks=False):
                    out["dirs"].append(dict(name=e.name, path=e.path))
            except OSError:
                pass
    except OSError as e:
        out["error"] = e.strerror or str(e)
    pp = Path(path).parent
    out["parent"] = str(pp) if pp != Path(path) else None
    return out


def do_probe(path):
    if S["dev"]:
        S["dev"].close()
        S["dev"] = None
    S["idx"] = S["vol"] = None
    try:
        dev = Device(path)
    except PermissionError:
        return dict(error="Permission denied. Run this program as Administrator (Windows) or with sudo (Linux/macOS).")
    except OSError as e:
        return dict(error=f"Cannot open: {e.strerror or e}")
    S["dev"] = dev
    info = []
    vols = probe(dev, info)
    S["vols"] = vols
    return dict(size=dev.size, table=info,
                volumes=[dict(index=v["index"], desc=v["desc"]) for v in vols])


def do_deep():
    if not S["dev"]:
        return dict(error="Open a drive first.")
    if S["scan_thread"] and S["scan_thread"].is_alive():
        return dict(error="Already scanning.")
    S["scan"] = dict(pct=0, records=0, phase="Starting", done=False, error=None, deep=True)
    S["scan_cancel"] = threading.Event()

    def prog(pct, n, phase):
        S["scan"].update(pct=pct, records=n, phase=phase)

    def work():
        try:
            vols = deep_scan(S["dev"], prog, S["scan_cancel"])
            S["vols"] = vols
            S["scan"].update(done=True, pct=100, phase="Finished", found=[dict(index=v["index"], desc=v["desc"]) for v in vols])
            if not vols:
                S["scan"]["error"] = "No NTFS volume found anywhere on this drive."
        except Exception as e:
            S["scan"].update(done=True, error=f"Deep scan failed: {e}")

    S["scan_thread"] = threading.Thread(target=work, daemon=True)
    S["scan_thread"].start()
    return dict(ok=True)


def do_scan(vi):
    if not S["dev"] or vi >= len(S["vols"]):
        return dict(error="Open a drive first.")
    if S["scan_thread"] and S["scan_thread"].is_alive():
        return dict(error="Already scanning.")
    vol = S["vols"][vi]
    S["vol"], S["idx"] = vol, None
    S["scan"] = dict(pct=0, records=0, phase="Starting", done=False, error=None)
    S["scan_cancel"] = threading.Event()

    def prog(pct, n, phase):
        S["scan"].update(pct=pct, records=n, phase=phase)

    def work():
        try:
            idx = load_index(S["dev"], vol, prog, S["scan_cancel"])
            S["idx"] = idx
            S["scan"].update(done=True, records=len(idx.recs), pct=100, phase="Finished")
            if not idx.recs:
                S["scan"]["error"] = "No files could be found on this volume."
        except Exception as e:
            S["scan"].update(done=True, error=f"Scan failed: {e}")

    S["scan_thread"] = threading.Thread(target=work, daemon=True)
    S["scan_thread"].start()
    return dict(ok=True)


def jlog(m):
    with S["lock"]:
        S["log"].append(m)


def do_start(body):
    t = S["rec_thread"]
    if t and t.is_alive():
        return dict(error="A recovery is already running.")
    if not S["idx"]:
        return dict(error="Scan a drive first.")
    dest, nodes = (body.get("dest") or "").strip(), body.get("nodes") or []
    if not dest:
        return dict(error="Choose a destination folder.")
    if not nodes:
        return dict(error="Tick at least one folder or file.")
    src = S["dev"].path
    if os.name == "nt":
        m = re.match(r"^\\\\\.\\([A-Za-z]):$", src)
        if m and dest.upper().startswith(m.group(1).upper() + ":"):
            return dict(error="Destination is on the drive you are recovering from. Choose a different drive.")
    with S["lock"]:
        S["log"] = []
    r = Recovery(S["dev"], S["vol"], S["idx"], dest, [int(n) for n in nodes],
                 bool(body.get("deleted")), bool(body.get("resume", True)), jlog)
    S["rec"] = r

    def work():
        try:
            r.run()
        except Exception as e:
            jlog(f"[x] fatal: {e}")
        jlog("__done__")

    S["rec_thread"] = threading.Thread(target=work, daemon=True)
    S["rec_thread"].start()
    return dict(ok=True)


def do_status(since):
    r, t = S["rec"], S["rec_thread"]
    with S["lock"]:
        lines, n = S["log"][since:], len(S["log"])
    s = r.stats if r else Stats()
    return dict(running=bool(t and t.is_alive()), log=[l for l in lines if l != "__done__"], next=n,
                ok=s.files_ok, skipped=s.files_skipped, failed=s.files_failed, damaged=s.files_partial,
                bytes=s.bytes_copied, total_bytes=s.total_bytes, total_files=s.total_files,
                current=s.current, started=r is not None)


class H(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass

    def _auth(self, q):
        host = (self.headers.get("Host") or "").split(":")[0]
        return host in ("127.0.0.1", "localhost") and q.get("t", [""])[0] == TOKEN

    def _send(self, code, data, ctype="application/json"):
        b = data if isinstance(data, bytes) else json.dumps(data).encode()
        self.send_response(code)
        self.send_header("Content-Type", ctype + "; charset=utf-8")
        self.send_header("Content-Length", str(len(b)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(b)

    def do_GET(self):
        u = urlparse(self.path)
        q = parse_qs(u.query)
        g = lambda k, d="": q.get(k, [d])[0]
        if not self._auth(q):
            return self._send(403, dict(error="forbidden"))
        p = u.path
        if p == "/":
            return self._send(200, PAGE.replace("__TOKEN__", TOKEN).encode(), "text/html")
        if p == "/api/devices":
            return self._send(200, dict(devices=list_devices(), admin=_is_admin()))
        if p == "/api/probe":
            return self._send(200, do_probe(g("path")))
        if p == "/api/scan_status":
            return self._send(200, dict(S["scan"]))
        if p == "/api/tree":
            if not S["idx"]:
                return self._send(200, dict(error="not scanned"))
            items, trunc = S["idx"].listing(int(g("node", "5")), g("deleted") == "1")
            return self._send(200, dict(items=items, truncated=trunc))
        if p == "/api/status":
            return self._send(200, do_status(int(g("since", "0"))))
        if p == "/api/roots":
            return self._send(200, dict(roots=list_roots()))
        if p == "/api/ls":
            return self._send(200, ls_dirs(g("path")))
        self._send(404, dict(error="not found"))

    def do_POST(self):
        u = urlparse(self.path)
        q = parse_qs(u.query)
        if not self._auth(q):
            return self._send(403, dict(error="forbidden"))
        body = json.loads(self.rfile.read(int(self.headers.get("Content-Length") or 0)) or b"{}")
        if u.path == "/api/deepscan":
            return self._send(200, do_deep())
        if u.path == "/api/scan":
            return self._send(200, do_scan(int(body.get("volume", 0))))
        if u.path == "/api/start":
            return self._send(200, do_start(body))
        if u.path == "/api/cancel":
            for k in ("rec",):
                if S[k]:
                    S[k].cancel.set()
            S["scan_cancel"].set()
            return self._send(200, dict(ok=True))
        self._send(404, dict(error="not found"))


def _is_admin():
    try:
        if os.name == "nt":
            import ctypes
            return bool(ctypes.windll.shell32.IsUserAnAdmin())
        return os.geteuid() == 0
    except Exception:
        return False


def ensure_admin():
    """Ask for administrator / root rights (UAC prompt on Windows) by relaunching."""
    if _is_admin() or "--no-elevate" in sys.argv:
        return
    script = os.path.abspath(sys.argv[0])
    args = [a for a in sys.argv[1:]]
    try:
        if os.name == "nt":
            import ctypes
            import subprocess
            params = subprocess.list2cmdline([script] + args)
            rc = ctypes.windll.shell32.ShellExecuteW(None, "runas", sys.executable, params, None, 1)
            if rc > 32:  # elevated copy started - this one can close
                sys.exit(0)
            print("Administrator permission was declined - continuing without it (raw drives won't open).")
        else:
            import shutil
            sudo = shutil.which("sudo")
            if sudo:
                print("Raw drive access needs root - asking for your password with sudo...")
                os.execv(sudo, [sudo, sys.executable, script] + args)
    except SystemExit:
        raise
    except Exception as e:
        print(f"Could not ask for administrator rights ({e}). Start the program as Administrator manually.")


def main():
    ensure_admin()
    s = socket.socket()
    s.bind(("127.0.0.1", 0))
    port = s.getsockname()[1]
    s.close()
    srv = ThreadingHTTPServer(("127.0.0.1", port), H)
    url = f"http://127.0.0.1:{port}/?t={TOKEN}"
    print("Disk Rescue is running. If the browser doesn't open, visit:\n  " + url + "\nCtrl+C to quit.")
    threading.Timer(0.6, lambda: webbrowser.open(url)).start()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass


PAGE = r'''<!doctype html><html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><title>Disk Rescue</title>
<style>
:root{--bg:#f6f7f9;--card:#fff;--ink:#1c2333;--mut:#6b7385;--line:#e2e5ec;--acc:#2f6bff;--ok:#1a9d5c;--bad:#d64545}
@media(prefers-color-scheme:dark){:root{--bg:#12151c;--card:#1b2030;--ink:#e8ebf3;--mut:#8f98ad;--line:#2b3247;--acc:#5b8bff;--ok:#3ccf8a;--bad:#ff6b6b}}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--ink);font:14px/1.45 system-ui,Segoe UI,sans-serif}
header{padding:16px 24px;border-bottom:1px solid var(--line);display:flex;align-items:baseline;gap:12px;flex-wrap:wrap}
h1{font-size:18px;margin:0}header span{color:var(--mut)}
main{display:grid;grid-template-columns:1.15fr 1fr;gap:16px;padding:16px 24px;max-width:1300px;margin:auto}
@media(max-width:900px){main{grid-template-columns:1fr}}
.card{background:var(--card);border:1px solid var(--line);border-radius:12px;padding:14px}
h2{font-size:12px;text-transform:uppercase;letter-spacing:.06em;color:var(--mut);margin:0 0 10px}
.row{display:flex;gap:8px;align-items:center;margin-bottom:8px;flex-wrap:wrap}
input[type=text],select{flex:1;padding:8px 10px;border:1px solid var(--line);border-radius:8px;background:transparent;color:var(--ink);min-width:0;font:inherit}
select option{background:var(--card)}
button{padding:8px 14px;border-radius:8px;border:1px solid var(--line);background:transparent;color:var(--ink);cursor:pointer;font:inherit}
button:hover{border-color:var(--acc)}button.pri{background:var(--acc);border-color:var(--acc);color:#fff;font-weight:600}
button:disabled{opacity:.5;cursor:default}
.chips{display:flex;flex-wrap:wrap;gap:6px;margin-bottom:8px}.chip{padding:3px 10px;border-radius:99px;border:1px solid var(--line);font-size:12px;cursor:pointer}
.chip:hover{border-color:var(--acc);color:var(--acc)}
#tree{height:400px;overflow:auto;border:1px solid var(--line);border-radius:8px;padding:6px}
.node{white-space:nowrap}.line{display:flex;align-items:center;gap:4px;padding:1px 2px;border-radius:4px}.line:hover{background:rgba(127,127,127,.1)}
.tw{width:16px;text-align:center;cursor:pointer;color:var(--mut);user-select:none}.kids{margin-left:18px}
.size{color:var(--mut);font-size:12px;margin-left:6px}.err{color:var(--bad);font-size:12px;margin:4px 0 4px 22px}.del{color:var(--bad);font-size:11px;margin-left:6px}
.bar{height:10px;background:var(--line);border-radius:99px;overflow:hidden;margin:8px 0}.bar>div{height:100%;width:0;background:var(--acc);transition:width .3s}
.stats{display:flex;gap:14px;flex-wrap:wrap;font-size:13px}.stats b{font-size:16px}
#log{height:170px;overflow:auto;background:rgba(127,127,127,.08);border-radius:8px;padding:8px;font:12px/1.4 ui-monospace,Consolas,monospace;white-space:pre-wrap}
.note{font-size:12px;color:var(--mut);margin-top:8px}.sel{color:var(--mut);font-size:12px;margin:6px 0 0}
.warn{background:rgba(214,69,69,.12);border:1px solid var(--bad);border-radius:8px;padding:8px 10px;margin-bottom:8px;font-size:13px}
dialog{border:1px solid var(--line);border-radius:12px;background:var(--card);color:var(--ink);width:min(560px,92vw);padding:14px}
dialog::backdrop{background:rgba(0,0,0,.4)}#dl{height:300px;overflow:auto;border:1px solid var(--line);border-radius:8px;margin:8px 0}
#dl div{padding:4px 10px;cursor:pointer}#dl div:hover{background:rgba(127,127,127,.12)}
</style></head><body>
<header><h1>Disk Rescue</h1><span>Recover chosen folders from a drive Windows can't open. The source drive is only ever read.</span></header>
<main>
<section class="card"><h2>1 · Open the damaged drive</h2>
 <div id="adminwarn"></div>
 <div class="chips" id="devs"></div>
 <div class="row"><input type="text" id="src" placeholder="Drive path, e.g. \\.\PhysicalDrive1  or  /dev/sdb  or  C:\image.img"><button onclick="openDrive()">Open</button></div>
 <div class="row" id="volrow" hidden><select id="vol"></select><button class="pri" id="scanbtn" onclick="scan()">Scan for files</button></div>
 <div class="row" id="deeprow" hidden><button id="deepbtn" onclick="deep()">Can't see your drive? Deep scan the whole disk</button><button onclick="stopJob()">Stop</button></div>
 <div class="note" id="tbl"></div>
 <div class="bar" id="sbar" hidden><div id="spb"></div></div><div class="note" id="sinfo"></div>
 <h2 style="margin-top:12px">2 · Tick what to recover</h2>
 <label class="note"><input type="checkbox" id="showdel" onchange="reloadTree()"> Also show deleted files (SSDs often erase these – may come back empty)</label>
 <div id="tree" style="margin-top:6px"><div class="note" style="margin:8px">Open a drive and scan it first.</div></div>
 <div class="sel" id="sel">Nothing selected</div>
</section>
<section>
 <div class="card"><h2>3 · Where to save</h2>
  <div class="row"><input type="text" id="dest" placeholder="Folder on a DIFFERENT drive"><button onclick="openPicker()">Browse…</button></div>
  <label><input type="checkbox" id="resume" checked> Resume: skip files already recovered</label>
  <div class="note">Never save onto the drive you're recovering from.</div>
 </div>
 <div class="card" style="margin-top:16px"><h2>4 · Recover</h2>
  <div class="row"><button class="pri" id="go" onclick="start()">Start recovery</button><button onclick="stopJob()">Stop</button><span id="msg" style="color:var(--bad)"></span></div>
  <div class="bar"><div id="pb"></div></div>
  <div class="stats"><span>Recovered <b id="sOk">0</b></span><span>Skipped <b id="sSk">0</b></span><span>Failed <b id="sBad">0</b></span><span>Damaged <b id="sDm">0</b></span><span><b id="sGb">0</b> / <span id="sTot">0</span> GB</span></div>
  <div class="note" id="cur" style="white-space:nowrap;overflow:hidden;text-overflow:ellipsis"></div>
  <div id="log"></div>
  <div class="note">A <code>rescue_report.csv</code> listing any problem files is saved in the destination.</div>
 </div>
</section></main>
<dialog id="dlg"><b>Choose destination folder</b><div class="note" id="dpath"></div><div id="dl"></div>
 <div class="row"><input type="text" id="newf" placeholder="New folder name (optional)"><button onclick="mk()">Create here</button></div>
 <div class="row" style="justify-content:flex-end"><button onclick="dlg.close()">Cancel</button><button class="pri" onclick="useHere()">Use this folder</button></div></dialog>
<script>
const T="__TOKEN__",$=id=>document.getElementById(id);
const api=(p,o)=>fetch(p+(p.includes('?')?'&':'?')+'t='+T,o).then(r=>r.json());
const fmt=n=>n>1e9?(n/1e9).toFixed(1)+' GB':n>1e6?(n/1e6).toFixed(1)+' MB':n>1e3?(n/1e3).toFixed(0)+' KB':n+' B';
let since=0;
api('/api/devices').then(d=>{
 if(!d.admin)$('adminwarn').innerHTML='<div class="warn"><b>Not running as administrator.</b> Reading a raw drive needs it. Close this, then start the program again with “Run as administrator” (Windows) or <code>sudo</code> (Linux/macOS).</div>';
 d.devices.forEach(r=>{if(!r.path)return;const c=document.createElement('span');c.className='chip';c.textContent=r.name;c.onclick=()=>{$('src').value=r.path;openDrive()};$('devs').append(c)})});
async function openDrive(){const p=$('src').value.trim();if(!p)return;$('sinfo').textContent='Opening…';$('volrow').hidden=true;$('deeprow').hidden=true;$('tbl').textContent='';
 const r=await api('/api/probe?path='+encodeURIComponent(p));
 if(r.error){$('sinfo').innerHTML='<span style="color:var(--bad)">'+r.error+'</span>';return}
 $('deeprow').hidden=false;$('tbl').textContent=r.table&&r.table.length?'Partition table: '+r.table.join('  |  '):'No readable partition table.';
 if(!r.volumes.length){$('sinfo').textContent='No NTFS volume found in the partition table. Try the deep scan below.';return}
 fillVols(r.volumes);$('volrow').hidden=false;$('sinfo').textContent='Drive opened ('+fmt(r.size)+'). Pick the volume and press Scan.'}
function fillVols(vs){$('vol').innerHTML='';vs.forEach(v=>{const o=document.createElement('option');o.value=v.index;o.textContent=v.desc;$('vol').append(o)})}
let deepMode=false;
async function deep(){deepMode=true;$('deepbtn').disabled=true;$('sbar').hidden=false;$('volrow').hidden=true;
 const r=await api('/api/deepscan',{method:'POST',body:'{}'});if(r.error){$('sinfo').textContent=r.error;$('deepbtn').disabled=false;return}pollScan()}
async function scan(){deepMode=false;$('scanbtn').disabled=true;$('sbar').hidden=false;$('tree').innerHTML='';
 const r=await api('/api/scan',{method:'POST',body:JSON.stringify({volume:+$('vol').value})});
 if(r.error){$('sinfo').textContent=r.error;$('scanbtn').disabled=false;return}pollScan()}
async function pollScan(){const s=await api('/api/scan_status');
 $('spb').style.width=s.pct+'%';$('sinfo').textContent=(s.phase||'')+' – '+(s.records||0)+' items found';
 if(!s.done){setTimeout(pollScan,700);return}
 $('scanbtn').disabled=false;$('deepbtn').disabled=false;
 if(s.error){$('sinfo').innerHTML='<span style="color:var(--bad)">'+s.error+'</span>';return}
 if(s.deep){fillVols(s.found);$('volrow').hidden=false;$('sinfo').textContent='Deep scan finished – '+s.found.length+' volume(s) found. Pick yours (check the size) and press Scan for files.';return}
 $('sinfo').textContent='Scan finished – '+s.records+' items found.';reloadTree()}
function reloadTree(){$('tree').innerHTML='';fill($('tree'),5,false)}
function mkNode(it,checked){
 const isDir=it.isdir;const n=document.createElement('div');n.className='node';n.dataset.id=it.id;n.dataset.dir=isDir?1:0;
 const l=document.createElement('div');l.className='line';
 const tw=document.createElement('span');tw.className='tw';tw.textContent=isDir?'▸':'';
 const cb=document.createElement('input');cb.type='checkbox';cb.checked=checked;
 const nm=document.createElement('span');nm.textContent=(isDir?'📁 ':'📄 ')+it.name;
 l.append(tw,cb,nm);
 if(!isDir){const s=document.createElement('span');s.className='size';s.textContent=fmt(it.size);l.append(s)}
 if(it.deleted){const d=document.createElement('span');d.className='del';d.textContent='deleted';l.append(d)}
 n.append(l);cb.onchange=()=>{n.querySelectorAll('input[type=checkbox]').forEach(c=>c.checked=cb.checked);upd()};
 if(isDir){const k=document.createElement('div');k.className='kids';k.hidden=true;n.append(k);let loaded=false;
  const tog=async()=>{if(!loaded){loaded=true;tw.textContent='…';await fill(k,it.id,cb.checked)}k.hidden=!k.hidden;tw.textContent=k.hidden?'▸':'▾'};
  tw.onclick=tog;nm.onclick=tog;nm.style.cursor='pointer'}
 return n}
async function fill(el,id,checked){
 const d=await api('/api/tree?node='+id+'&deleted='+($('showdel').checked?1:0));
 if(d.error){el.append(Object.assign(document.createElement('div'),{className:'err',textContent:d.error}));return}
 d.items.forEach(x=>el.append(mkNode(x,checked)));
 if(!d.items.length&&id!==5)el.append(Object.assign(document.createElement('div'),{className:'err',textContent:'(empty)'}));
 if(d.truncated)el.append(Object.assign(document.createElement('div'),{className:'err',textContent:'(first 5000 entries shown – tick the parent folder to include everything)'}));
 upd()}
function picks(el){const out=[];for(const n of el.children){if(!n.classList||!n.classList.contains('node'))continue;
 const cb=n.querySelector(':scope>.line>input');
 if(cb.checked)out.push(+n.dataset.id);else if(n.dataset.dir==='1'){const k=n.querySelector(':scope>.kids');if(k)out.push(...picks(k))}}return out}
function upd(){const p=picks($('tree'));$('sel').textContent=p.length?p.length+' item(s) selected (folders include everything inside)':'Nothing selected'}
async function start(){$('msg').textContent='';
 const r=await api('/api/start',{method:'POST',body:JSON.stringify({dest:$('dest').value.trim(),nodes:picks($('tree')),deleted:$('showdel').checked,resume:$('resume').checked})});
 if(r.error){$('msg').textContent=r.error;return}since=0;$('log').textContent='';$('go').disabled=true;poll()}
async function stopJob(){await api('/api/cancel',{method:'POST',body:'{}'})}
async function poll(){const s=await api('/api/status?since='+since);since=s.next;
 if(s.log.length){const L=$('log');L.textContent+=s.log.join('\n')+'\n';L.scrollTop=L.scrollHeight}
 $('sOk').textContent=s.ok;$('sSk').textContent=s.skipped;$('sBad').textContent=s.failed;$('sDm').textContent=s.damaged;
 $('sGb').textContent=(s.bytes/1e9).toFixed(2);$('sTot').textContent=(s.total_bytes/1e9).toFixed(2);
 $('pb').style.width=(s.total_bytes?Math.min(100,100*s.bytes/s.total_bytes):(s.running?0:100))+'%';
 $('cur').textContent=s.running?s.current:(s.started?'Finished':'');
 if(s.running)setTimeout(poll,500);else{$('go').disabled=false}}
const dlg=$('dlg');let dcur='';
async function openPicker(){dlg.showModal();await browse('')}
async function browse(p){const dl=$('dl');dl.innerHTML='';
 if(!p){const d=await api('/api/roots');$('dpath').textContent='Drives';dcur='';d.roots.forEach(r=>row(r.name,r.path));return}
 const d=await api('/api/ls?path='+encodeURIComponent(p));dcur=p;$('dpath').textContent=p;
 row('⬆ ..',d.parent||'');if(d.error){dl.append(Object.assign(document.createElement('div'),{textContent:'Cannot open: '+d.error}));return}
 d.dirs.forEach(x=>row('📁 '+x.name,x.path))}
function row(t,p){const e=document.createElement('div');e.textContent=t;e.onclick=()=>browse(p);$('dl').append(e)}
function useHere(){if(dcur){$('dest').value=dcur;dlg.close()}}
function mk(){const n=$('newf').value.trim();if(!n||!dcur)return;const sep=dcur.includes('\\')?'\\':'/';$('dest').value=dcur.replace(/[\\\/]$/,'')+sep+n;dlg.close()}
</script></body></html>'''


if __name__ == "__main__":
    main()
