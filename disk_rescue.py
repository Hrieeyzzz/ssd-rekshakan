#!/usr/bin/env python3
"""
Disk Rescue - recover chosen folders and deleted files from an NTFS drive whose
file system is damaged ("disk structure is corrupted and unreadable", RAW,
won't mount) or where files were deleted / quick-formatted.

It reads the raw drive (read-only), parses NTFS $MFT records (live + deleted),
restores $Recycle.Bin original filenames, decompresses LZNT1 compressed files,
checks whether deleted clusters were overwritten, and can carve unallocated free
space for permanently deleted photos, documents, videos, audio, and archives.

Run:  python disk_rescue.py   (asks for Administrator/sudo rights itself; Windows shows UAC)
Needs only Python 3.8+. Use --no-elevate to skip the permission request (e.g. for disk image files).

Source can be a Windows drive letter (C:, D:, F:, ...), a physical drive
(\\\\.\\PhysicalDrive1, /dev/sdb), or a disk image file.
Never saves anything onto the source drive. Runs locally; nothing leaves your PC.
"""
import bisect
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

# Virtual tree node IDs (-1..-99 reserved; orphan parent folders use <= -100)
NODE_ROOT = 5
NODE_ORPHAN = -1
NODE_DELETED_ALL = -2
NODE_CARVED_ROOT = -3
NODE_CARVED_IMG = -4
NODE_CARVED_DOC = -5
NODE_CARVED_MEDIA = -6
NODE_CARVED_ARCH = -7


def u16(b, o): return struct.unpack_from("<H", b, o)[0]
def u32(b, o): return struct.unpack_from("<I", b, o)[0]
def u64(b, o): return struct.unpack_from("<Q", b, o)[0]


# ------------------------------------------------ Windows drive discovery ---
def normalize_source_path(path):
    """Turn 'D', 'D:', 'D:\\', 'f:/', '\\\\.\\d:\\' into '\\\\.\\D:' on Windows."""
    p = (path or "").strip()
    if not p:
        return ""
    if os.name == "nt":
        m = re.match(r"^(?:\\\\\.\\)?([A-Za-z])(?::[\\/]?)?$", p)
        if m and not (len(p) == 1 and os.path.isfile(p)):
            return rf"\\.\{m.group(1).upper()}:"
    return p


def _win_k32():
    import ctypes
    import ctypes.wintypes as wt
    k = ctypes.WinDLL("kernel32", use_last_error=True)
    k.SetErrorMode.argtypes = [wt.UINT]
    k.SetErrorMode.restype = wt.UINT
    k.GetLogicalDrives.argtypes = []
    k.GetLogicalDrives.restype = wt.DWORD
    k.GetDriveTypeW.argtypes = [wt.LPCWSTR]
    k.GetDriveTypeW.restype = wt.UINT
    k.GetVolumeInformationW.argtypes = [
        wt.LPCWSTR, wt.LPWSTR, wt.DWORD,
        ctypes.POINTER(wt.DWORD), ctypes.POINTER(wt.DWORD), ctypes.POINTER(wt.DWORD),
        wt.LPWSTR, wt.DWORD,
    ]
    k.GetVolumeInformationW.restype = wt.BOOL
    k.GetDiskFreeSpaceExW.argtypes = [
        wt.LPCWSTR,
        ctypes.POINTER(ctypes.c_ulonglong),
        ctypes.POINTER(ctypes.c_ulonglong),
        ctypes.POINTER(ctypes.c_ulonglong),
    ]
    k.GetDiskFreeSpaceExW.restype = wt.BOOL
    k.CreateFileW.argtypes = [wt.LPCWSTR, wt.DWORD, wt.DWORD, wt.LPVOID, wt.DWORD, wt.DWORD, wt.HANDLE]
    k.CreateFileW.restype = wt.HANDLE
    k.DeviceIoControl.argtypes = [
        wt.HANDLE, wt.DWORD, wt.LPVOID, wt.DWORD,
        wt.LPVOID, wt.DWORD, ctypes.POINTER(wt.DWORD), wt.LPVOID,
    ]
    k.DeviceIoControl.restype = wt.BOOL
    k.CloseHandle.argtypes = [wt.HANDLE]
    k.CloseHandle.restype = wt.BOOL
    return k


def _win_volume_extent_info(k, raw_path):
    """Query disk number, starting byte offset, and byte length for \\\\.\\X: (works without Admin)."""
    import ctypes
    import ctypes.wintypes as wt

    class DISK_EXTENT(ctypes.Structure):
        _fields_ = [
            ("DiskNumber", wt.DWORD),
            ("StartingOffset", ctypes.c_longlong),
            ("ExtentLength", ctypes.c_longlong),
        ]

    class VOLUME_DISK_EXTENTS(ctypes.Structure):
        _fields_ = [
            ("NumberOfDiskExtents", wt.DWORD),
            ("Extents", DISK_EXTENT * 16),
        ]

    invalid = ctypes.c_void_p(-1).value
    disk_num, start_off, length = None, None, 0
    h = k.CreateFileW(raw_path, 0, 0x7, None, 3, 0, None)
    if h is not None and h != invalid:
        try:
            vde = VOLUME_DISK_EXTENTS()
            ret = wt.DWORD(0)
            ok = k.DeviceIoControl(h, 0x00560000, None, 0,
                                   ctypes.byref(vde), ctypes.sizeof(vde), ctypes.byref(ret), None)
            if ok or ctypes.get_last_error() == 234:
                cnt = min(int(vde.NumberOfDiskExtents), 16)
                if cnt > 0:
                    disk_num = int(vde.Extents[0].DiskNumber)
                    start_off = int(vde.Extents[0].StartingOffset)
                    length = sum(int(vde.Extents[i].ExtentLength) for i in range(cnt))
        finally:
            k.CloseHandle(h)
    if length <= 0:
        h2 = k.CreateFileW(raw_path, 0x80000000, 0x7, None, 3, 0, None)
        if h2 is not None and h2 != invalid:
            try:
                buf = ctypes.c_longlong(0)
                ret = wt.DWORD(0)
                if k.DeviceIoControl(h2, 0x0007405C, None, 0,
                                     ctypes.byref(buf), 8, ctypes.byref(ret), None):
                    length = int(buf.value)
            finally:
                k.CloseHandle(h2)
    return disk_num, start_off, length


def _win_scan_drives(k=None):
    """Discover all Windows drive letters (C:, D:, F:, ...) and physical disks."""
    import ctypes
    import ctypes.wintypes as wt
    k = k or _win_k32()
    old_mode = k.SetErrorMode(0x8001)
    drives = []
    disk_letters = {}
    try:
        mask = k.GetLogicalDrives()
        for i in range(26):
            if not (mask & (1 << i)):
                continue
            letter = chr(65 + i)
            root = f"{letter}:\\"
            raw_path = rf"\\.\{letter}:"
            dtype = k.GetDriveTypeW(root)
            if dtype in (1, 4, 5):
                continue

            disk_num, start_off, size = _win_volume_extent_info(k, raw_path)

            vname = ctypes.create_unicode_buffer(261)
            fsname = ctypes.create_unicode_buffer(261)
            serial = wt.DWORD(0)
            maxcomp = wt.DWORD(0)
            flags = wt.DWORD(0)
            ctypes.set_last_error(0)
            vol_ok = bool(k.GetVolumeInformationW(
                root, vname, 260, ctypes.byref(serial),
                ctypes.byref(maxcomp), ctypes.byref(flags), fsname, 260
            ))
            vol_err = 0 if vol_ok else ctypes.get_last_error()

            free_b, total_b = None, 0
            if vol_ok:
                fb = ctypes.c_ulonglong(0)
                tb = ctypes.c_ulonglong(0)
                tfb = ctypes.c_ulonglong(0)
                if k.GetDiskFreeSpaceExW(root, ctypes.byref(fb), ctypes.byref(tb), ctypes.byref(tfb)):
                    free_b = int(fb.value)
                    total_b = int(tb.value)
                    if size <= 0:
                        size = total_b

            if size <= 0 and not vol_ok and vol_err in (21, 433) and (dtype == 2 or letter in ("A", "B")):
                continue

            if vol_ok:
                label = vname.value.strip()
                fs = fsname.value.strip() or "Mounted"
                status = "ok"
            else:
                label = ""
                if vol_err == 1005:
                    fs, status = "RAW / unreadable", "damaged"
                elif vol_err in (1392, 1393):
                    fs, status = "Corrupted", "damaged"
                elif vol_err in (23, 1117):
                    fs, status = "Read error / bad sectors", "damaged"
                elif vol_err == 5:
                    fs, status = "Locked / access denied", "locked"
                elif vol_err == 21:
                    fs, status = "Not ready", "damaged"
                else:
                    fs, status = f"Unreadable (code {vol_err})", "damaged"

            default_title = "USB / Removable" if dtype == 2 else "Local Disk"
            title = label if label else (fs if status != "ok" else default_title)
            sz_txt = f"{size / 1e9:.0f} GB" if size >= 1e9 else (f"{size / 1e6:.0f} MB" if size > 0 else "? GB")
            sub = f"{sz_txt} · {fs}" if status == "ok" or label else f"{sz_txt} · Needs rescue"
            summary = f"{letter}:  {title} ({sz_txt}, {fs})"

            entry = dict(
                kind="letter",
                letter=f"{letter}:",
                title=title,
                sub=sub,
                label=label,
                fs=fs,
                size=size,
                free=free_b,
                status=status,
                removable=(dtype == 2),
                disk=disk_num,
                offset=start_off,
                name=summary,
                path=raw_path,
            )
            drives.append(entry)
            if disk_num is not None:
                disk_letters.setdefault(disk_num, []).append(entry)

        disks = []
        invalid = ctypes.c_void_p(-1).value
        seen_disks = set()
        for n in range(16):
            p = rf"\\.\PhysicalDrive{n}"
            sz = 0
            exists = False
            try:
                f = open(p, "rb", buffering=0)
                sz = get_size(p, f)
                f.close()
                exists = True
            except PermissionError:
                h = k.CreateFileW(p, 0, 0x7, None, 3, 0, None)
                if h is not None and h != invalid:
                    k.CloseHandle(h)
                    exists = True
                elif n in disk_letters:
                    exists = True
            except OSError:
                if n in disk_letters:
                    exists = True
            if not exists:
                continue
            seen_disks.add(n)
            lets = sorted(disk_letters.get(n, []), key=lambda x: (x["offset"] or 0, x["letter"]))
            if sz <= 0 and lets:
                sz = max(((x["offset"] or 0) + (x["size"] or 0) for x in lets), default=0)
            let_str = ", ".join(x["letter"] for x in lets) if lets else "no drive letter"
            sz_str = f" · {sz / 1e9:.0f} GB" if sz > 0 else ""
            disks.append(dict(
                kind="disk",
                disk=n,
                letters=[x["letter"] for x in lets],
                size=sz,
                name=f"Disk {n} ({let_str}){sz_str}",
                path=p,
            ))
        for n in sorted(set(disk_letters) - seen_disks):
            lets = sorted(disk_letters[n], key=lambda x: (x["offset"] or 0, x["letter"]))
            let_str = ", ".join(x["letter"] for x in lets)
            disks.append(dict(
                kind="disk",
                disk=n,
                letters=[x["letter"] for x in lets],
                size=0,
                name=f"Disk {n} ({let_str})",
                path=rf"\\.\PhysicalDrive{n}",
            ))
        return drives, disks
    finally:
        k.SetErrorMode(old_mode)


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
            k = _win_k32()
            buf = ctypes.c_longlong(0)
            ret = wt.DWORD(0)
            if k.DeviceIoControl(msvcrt.get_osfhandle(f.fileno()), 0x0007405C, None, 0,
                                 ctypes.byref(buf), 8, ctypes.byref(ret), None) and buf.value > 0:
                return int(buf.value)
            m = re.match(r"^\\\\\.\\([A-Za-z]):$", path)
            if m:
                _, _, ext_len = _win_volume_extent_info(k, path)
                if ext_len > 0:
                    return ext_len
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


# ----------------------------------------- NTFS parsing & LZNT1 compression ---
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


def _detect_other_vbr(b):
    if len(b) < 512:
        return None
    if b[3:11] == b"EXFAT   ":
        return "exFAT"
    if b[82:87] == b"FAT32":
        return "FAT32"
    if b[54:57] == b"FAT":
        return "FAT"
    return None


def _lznt1_decompress(src, target_len):
    """Decompress an NTFS LZNT1 compression unit (up to 64 KB) to target_len bytes."""
    out = bytearray()
    pos, n = 0, len(src)
    while pos + 2 <= n and len(out) < target_len:
        hdr = u16(src, pos)
        pos += 2
        if hdr == 0:
            break
        clen = (hdr & 0x0FFF) + 1
        end = min(pos + clen, n)
        if not (hdr & 0x8000):
            out += src[pos:end]
        else:
            sub = bytearray()
            i = pos
            while i < end and len(sub) < 4096:
                tag = src[i]
                i += 1
                for bit in range(8):
                    if i >= end or len(sub) >= 4096:
                        break
                    if not (tag & (1 << bit)):
                        sub.append(src[i])
                        i += 1
                    else:
                        if i + 2 > end:
                            i = end
                            break
                        tok = src[i] | (src[i + 1] << 8)
                        i += 2
                        d = len(sub) - 1
                        if d < 0:
                            break
                        l_mask, o_shift = 0x0FFF, 12
                        while d >= 0x10:
                            l_mask >>= 1
                            o_shift -= 1
                            d >>= 1
                        length = (tok & l_mask) + 3
                        offset = (tok >> o_shift) + 1
                        if offset > len(sub):
                            break
                        for _ in range(min(length, 4096 - len(sub))):
                            sub.append(sub[-offset])
            out += sub
        pos = end
    if len(out) < target_len:
        out += b"\0" * (target_len - len(out))
    return bytes(out[:target_len])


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
                datas.append(dict(res=bytes(b[off + co:off + co + cl]), vcn=0, last_vcn=0,
                                  size=cl, init=cl, flags=af, cunit=0, runs=None))
            elif off + 64 <= n:
                ro = u16(b, off + 32)
                cunit = b[off + 34]
                datas.append(dict(res=None, vcn=u64(b, off + 16), last_vcn=u64(b, off + 24),
                                  size=u64(b, off + 48), init=u64(b, off + 56), flags=af,
                                  cunit=cunit, runs=decode_runs(bytes(b[off + ro:off + ln]))))
        off += ln
    base_ref = u64(b, 0x20)
    return dict(num=u32(b, 0x2C) if attr_off >= 0x30 else None, seq=u16(b, 0x10),
                inuse=bool(flags & 1), isdir=bool(flags & 2),
                base=base_ref & 0xFFFFFFFFFFFF, bseq=base_ref >> 48,
                names=names, datas=datas)


def parse_recycle_i(buf):
    """Parse Windows $Recycle.Bin $Ixxxxxx metadata (Vista/7/8 v1 & Win10/11 v2) -> (orig_path, orig_size)."""
    if not buf or len(buf) < 28:
        return None
    ver = u64(buf, 0)
    orig_sz = u64(buf, 8)
    if ver == 1:
        if len(buf) < 28:
            return None
        raw = buf[24:min(len(buf), 544)]
        path = raw.decode("utf-16-le", "replace").split("\x00", 1)[0].strip()
    elif ver == 2:
        chars = u32(buf, 24)
        if chars == 0 or chars > 4096 or 28 + chars * 2 > len(buf):
            return None
        raw = buf[28:28 + chars * 2]
        path = raw.decode("utf-16-le", "replace").split("\x00", 1)[0].strip()
    else:
        return None
    if not path:
        return None
    return path, orig_sz


class Rec:
    __slots__ = ("num", "seq", "inuse", "isdir", "name", "orig_name", "orig_path",
                 "parent", "pseq", "size", "init", "res", "runs", "dflags",
                 "cunit", "del_status", "recycle_meta")


class Index:
    def __init__(self):
        self.recs = {}
        self._raw_base = {}
        self.ext = []
        self.children = {}
        self.tparent = {}
        self.deleted_nums = []
        self.carved_groups = {
            NODE_CARVED_IMG: [],
            NODE_CARVED_DOC: [],
            NODE_CARVED_MEDIA: [],
            NODE_CARVED_ARCH: [],
        }
        self._live_starts = []
        self._live_ends = []
        self.synth = 1 << 40
        self.carve_seq = 1 << 42

    def add(self, num, p):
        if p["base"]:
            self.ext.append(p)
            return
        if num is None:
            num = p["num"]
        if num is None:
            self.synth += 1
            num = self.synth
        old = self._raw_base.get(num)
        if old is not None and (old["inuse"] or (not p["inuse"] and old["seq"] >= p["seq"])):
            return
        p["resolved_num"] = num
        self._raw_base[num] = p

    def _assemble_rec(self, num, p, ext_list):
        all_names = list(p["names"])
        all_datas = list(p["datas"])
        for ep in ext_list:
            if p["inuse"]:
                if not ep["inuse"] or (ep["bseq"] and ep["bseq"] != p["seq"]):
                    continue
            else:
                if ep["bseq"] and ep["bseq"] not in (p["seq"], max(0, p["seq"] - 1)):
                    continue
            all_names.extend(ep["names"])
            all_datas.extend(ep["datas"])

        names = [x for x in all_names if x[0] != 2] or all_names
        if not names:
            return None
        ns, nm, par, pseq = sorted(names, key=lambda x: 0 if x[0] in (1, 3) else 1)[0]
        r = Rec()
        r.num, r.seq, r.inuse, r.isdir, r.name = num, p["seq"], p["inuse"], p["isdir"], nm
        r.orig_name = ""
        r.orig_path = ""
        r.parent, r.pseq = par, pseq
        r.size = r.init = 0
        r.res = None
        r.runs = []
        r.dflags = 0
        r.cunit = 0
        r.del_status = ""
        r.recycle_meta = False

        ds = sorted(all_datas, key=lambda d: d["vcn"])
        cur_vcn = 0
        for d in ds:
            if d["vcn"] == 0:
                r.size, r.init, r.dflags, r.res = d["size"], d["init"], d["flags"], d["res"]
                r.cunit = d.get("cunit", 0)
            if d["runs"]:
                if d["vcn"] > cur_vcn:
                    gap = d["vcn"] - cur_vcn
                    r.runs.append((None, gap))
                    cur_vcn += gap
                r.runs.extend(d["runs"])
                cur_vcn += sum(l for _, l in d["runs"])
        return r

    def _build_live_clusters(self):
        ivs = []
        for r in self.recs.values():
            if not r.inuse or not r.runs:
                continue
            for lcn, length in r.runs:
                if lcn is not None and length > 0 and lcn >= 0:
                    ivs.append((lcn, lcn + length))
        if not ivs:
            self._live_starts, self._live_ends = [], []
            return
        ivs.sort()
        merged_s = [ivs[0][0]]
        merged_e = [ivs[0][1]]
        for s, e in ivs[1:]:
            if s <= merged_e[-1]:
                if e > merged_e[-1]:
                    merged_e[-1] = e
            else:
                merged_s.append(s)
                merged_e.append(e)
        self._live_starts = merged_s
        self._live_ends = merged_e

    def is_range_overwritten(self, lcn, length):
        """Return True if [lcn, lcn + length) overlaps any cluster owned by a live file."""
        if not self._live_starts or lcn is None or length <= 0:
            return False
        end = lcn + length
        idx = bisect.bisect_right(self._live_starts, end - 1) - 1
        if idx >= 0 and self._live_ends[idx] > lcn:
            return True
        return False

    def is_cluster_live(self, lcn):
        if not self._live_starts:
            return False
        idx = bisect.bisect_right(self._live_starts, lcn) - 1
        return idx >= 0 and self._live_ends[idx] > lcn

    def _resolve_recycle_bin(self, dev=None, vol=None):
        """Match $Recycle.Bin\\<SID>\\$Ixxxxxx metadata with $Rxxxxxx content to restore real names."""
        cl = vol.get("cluster", 4096) if vol else 4096
        vstart = vol.get("start", 0) if vol else 0
        for num, r in self.recs.items():
            if not r.isdir or r.name.upper() != "$RECYCLE.BIN":
                continue
            # Direct children or SID subfolders inside $Recycle.Bin
            folders = [num] + [c for c in self.children.get(num, []) if self.recs[c].isdir]
            for fnum in folders:
                kids = self.children.get(fnum, [])
                i_map = {}
                r_map = {}
                for k in kids:
                    kr = self.recs[k]
                    if len(kr.name) > 2 and kr.name[:2].upper() == "$I":
                        i_map[kr.name[2:].lower()] = kr
                    elif len(kr.name) > 2 and kr.name[:2].upper() == "$R":
                        r_map[kr.name[2:].lower()] = kr
                for key, ir in i_map.items():
                    rr = r_map.get(key)
                    if rr is None:
                        continue
                    buf = ir.res
                    if buf is None and dev is not None and ir.runs and ir.runs[0][0] is not None:
                        buf = dev.read(vstart + ir.runs[0][0] * cl, min(max(ir.size, 544), 8192))
                    parsed = parse_recycle_i(buf) if buf else None
                    if parsed:
                        orig_path, _ = parsed
                        # Strip drive prefix like 'D:\'
                        rel = re.sub(r"^[A-Za-z]:[\\/]*", "", orig_path)
                        orig_base = rel.replace("/", "\\").split("\\")[-1] or rr.name
                        rr.orig_name = orig_base
                        rr.orig_path = rel
                        rr.del_status = "recycle"
                        ir.recycle_meta = True

    def _classify_deleted(self, cl=4096):
        self.deleted_nums = []
        for num, r in self.recs.items():
            if num == NODE_ROOT or (num < 24 and num < (1 << 40)):
                continue
            if r.recycle_meta:
                continue
            if r.del_status == "recycle":
                self.deleted_nums.append(num)
                continue
            if r.inuse:
                continue
            if r.isdir:
                r.del_status = "deleted"
                continue
            # Deleted file: assess cluster integrity
            if r.size == 0 or r.res is not None:
                r.del_status = "intact"
            elif not r.runs:
                r.del_status = "wiped"
            else:
                mapped = sum(l for _, l in r.runs) * cl
                conflict = any(self.is_range_overwritten(lcn, l) for lcn, l in r.runs if lcn is not None)
                if conflict or (not (r.dflags & 0x0001) and mapped < r.size):
                    r.del_status = "partial"
                else:
                    r.del_status = "intact"
            self.deleted_nums.append(num)
        self.deleted_nums.sort(key=lambda n: (
            0 if self.recs[n].del_status in ("recycle", "intact") else 1,
            (self.recs[n].orig_name or self.recs[n].name).lower()
        ))

    def finish(self, dev=None, vol=None):
        ext_by_base = {}
        for ep in self.ext:
            ext_by_base.setdefault(ep["base"], []).append(ep)
        self.ext = []
        for num, p in self._raw_base.items():
            r = self._assemble_rec(num, p, ext_by_base.get(num, ()))
            if r is not None:
                self.recs[num] = r
        self._raw_base = {}

        ch, tp = {}, {}
        for num, r in self.recs.items():
            if num == NODE_ROOT or (num < 24 and num < (1 << 40)):
                continue
            pr = self.recs.get(r.parent)
            if r.parent == NODE_ROOT:
                node = NODE_ROOT
            elif pr is not None and pr.isdir and (
                (pr.inuse and r.pseq == pr.seq)
                or (not pr.inuse and r.pseq in (pr.seq, max(0, pr.seq - 1)))
            ):
                node = r.parent
            else:
                node = -(r.parent + 100)
                ch.setdefault(NODE_ORPHAN, set()).add(node)
            ch.setdefault(node, []).append(num)
            tp[num] = node
        for g in ch.get(NODE_ORPHAN, ()):
            tp[g] = NODE_ORPHAN
        self.children = ch
        self.tparent = tp

        self._build_live_clusters()
        self._resolve_recycle_bin(dev, vol)
        cl = vol.get("cluster", 4096) if vol else 4096
        self._classify_deleted(cl)

    def add_carved(self, group_node, name, lcn, n_clusters, byte_size):
        self.carve_seq += 1
        num = self.carve_seq
        r = Rec()
        r.num = num
        r.seq = 1
        r.inuse = False
        r.isdir = False
        r.name = name
        r.orig_name = ""
        r.orig_path = ""
        r.parent = group_node
        r.pseq = 1
        r.size = byte_size
        r.init = byte_size
        r.res = None
        r.runs = [(lcn, n_clusters)]
        r.dflags = 0
        r.cunit = 0
        r.del_status = "carved"
        r.recycle_meta = False
        self.recs[num] = r
        self.tparent[num] = group_node
        self.carved_groups[group_node].append(num)
        return num

    def total_carved(self):
        return sum(len(v) for v in self.carved_groups.values())

    # -- tree helpers
    def node_name(self, node):
        if node == NODE_ROOT:
            return ""
        if node == NODE_ORPHAN:
            return "[Orphaned - parent folder lost]"
        if node == NODE_DELETED_ALL:
            return f"[Deleted & Recycle Bin Files ({len(self.deleted_nums)})]"
        if node == NODE_CARVED_ROOT:
            return f"[Carved Deleted Files - MFT Lost ({self.total_carved()})]"
        if node == NODE_CARVED_IMG:
            return "Carved_Photos_Images"
        if node == NODE_CARVED_DOC:
            return "Carved_Documents_Office"
        if node == NODE_CARVED_MEDIA:
            return "Carved_Videos_Audio"
        if node == NODE_CARVED_ARCH:
            return "Carved_Archives_Databases"
        if node <= -100:
            pn = -node - 100
            pr = self.recs.get(pn)
            return f"{pr.name} (record {pn})" if pr else f"unknown_folder_{pn}"
        r = self.recs[node]
        return r.orig_name or r.name

    def path_parts(self, node):
        if node in (NODE_CARVED_IMG, NODE_CARVED_DOC, NODE_CARVED_MEDIA, NODE_CARVED_ARCH):
            return ["Carved_Files", self.node_name(node)]
        parts, seen = [], set()
        while node != NODE_ROOT and node not in seen:
            seen.add(node)
            parts.append(self.node_name(node))
            if node in (NODE_ORPHAN, NODE_CARVED_ROOT):
                break
            node = self.tparent.get(node, NODE_ORPHAN)
        return parts[::-1]

    def _has_deleted_descendant(self, node, memo):
        if node in memo:
            return memo[node]
        memo[node] = False
        if node == NODE_ORPHAN:
            res = any(self._has_deleted_descendant(g, memo) for g in self.children.get(NODE_ORPHAN, ()))
            memo[node] = res
            return res
        for n in self.children.get(node, ()):
            r = self.recs[n]
            if r.recycle_meta:
                continue
            if not r.inuse or r.del_status == "recycle":
                memo[node] = True
                return True
            if r.isdir and self._has_deleted_descendant(n, memo):
                memo[node] = True
                return True
        return False

    def _rec_item(self, r, with_path=False):
        disp = r.orig_name or r.name
        hint = ""
        if with_path:
            if r.orig_path:
                parent_p = "\\".join(r.orig_path.replace("/", "\\").split("\\")[:-1])
                hint = parent_p or "Root"
            else:
                pp = self.path_parts(self.tparent.get(r.num, NODE_ROOT))
                hint = "\\".join(pp) if pp else "Root"
        elif r.orig_path:
            hint = f"was: {r.orig_path}"
        return dict(
            id=r.num,
            name=disp,
            hint=hint,
            isdir=r.isdir,
            size=r.size,
            deleted=(not r.inuse) or r.del_status in ("recycle", "carved"),
            status=r.del_status,
        )

    def listing(self, node, show_deleted, only_deleted=False, cap=5000):
        if only_deleted:
            show_deleted = True
        out = []
        if node == NODE_DELETED_ALL:
            trunc = len(self.deleted_nums) > cap
            for n in self.deleted_nums[:cap]:
                out.append(self._rec_item(self.recs[n], with_path=True))
            return out, trunc
        if node == NODE_CARVED_ROOT:
            labels = [
                (NODE_CARVED_IMG, f"Photos & Images ({len(self.carved_groups[NODE_CARVED_IMG])})"),
                (NODE_CARVED_DOC, f"Documents & Office ({len(self.carved_groups[NODE_CARVED_DOC])})"),
                (NODE_CARVED_MEDIA, f"Videos & Audio ({len(self.carved_groups[NODE_CARVED_MEDIA])})"),
                (NODE_CARVED_ARCH, f"Archives & Databases ({len(self.carved_groups[NODE_CARVED_ARCH])})"),
            ]
            for gid, nm in labels:
                if self.carved_groups[gid]:
                    out.append(dict(id=gid, name=nm, hint="", isdir=True, size=0, deleted=True, status="carved"))
            return out, False
        if node in self.carved_groups:
            nums = self.carved_groups[node]
            trunc = len(nums) > cap
            for n in nums[:cap]:
                out.append(self._rec_item(self.recs[n]))
            return out, trunc
        if node == NODE_ORPHAN:
            memo = {} if only_deleted else None
            for g in sorted(self.children.get(NODE_ORPHAN, ())):
                if only_deleted and not self._has_deleted_descendant(g, memo):
                    continue
                out.append(dict(id=g, name=self.node_name(g), hint="", isdir=True, size=0, deleted=False, status=""))
            return out, False

        if node == NODE_ROOT:
            if show_deleted and self.deleted_nums:
                out.append(dict(id=NODE_DELETED_ALL, name=self.node_name(NODE_DELETED_ALL),
                                hint="all deleted + Recycle Bin files in one list",
                                isdir=True, size=0, deleted=True, status="summary"))
            if self.total_carved() > 0:
                out.append(dict(id=NODE_CARVED_ROOT, name=self.node_name(NODE_CARVED_ROOT),
                                hint="recovered from unallocated clusters",
                                isdir=True, size=0, deleted=True, status="carved"))

        nums = self.children.get(node, [])
        items = []
        memo = {} if only_deleted else None
        for n in nums:
            r = self.recs[n]
            if r.recycle_meta:
                continue
            if only_deleted:
                if (not r.inuse) or r.del_status == "recycle":
                    items.append(r)
                elif r.isdir and self._has_deleted_descendant(n, memo):
                    items.append(r)
            elif r.inuse or show_deleted:
                items.append(r)
        items.sort(key=lambda r: (not r.isdir, (r.orig_name or r.name).lower()))
        trunc = len(items) > cap
        for r in items[:cap]:
            out.append(self._rec_item(r))
        if node == NODE_ROOT and self.children.get(NODE_ORPHAN):
            if not only_deleted or self._has_deleted_descendant(NODE_ORPHAN, memo):
                out.append(dict(id=NODE_ORPHAN, name=self.node_name(NODE_ORPHAN), hint="",
                                isdir=True, size=0, deleted=False, status=""))
        return out, trunc

    def search(self, query, show_deleted, only_deleted=False, cap=500):
        q = (query or "").strip().lower()
        if not q:
            return [], False
        if only_deleted:
            show_deleted = True
        matches = []
        for num, r in self.recs.items():
            if num == NODE_ROOT or (num < 24 and num < (1 << 40)) or r.recycle_meta or r.isdir:
                continue
            is_del = (not r.inuse) or r.del_status in ("recycle", "carved")
            if only_deleted and not is_del:
                continue
            if not show_deleted and not r.inuse:
                continue
            nm = (r.orig_name or r.name).lower()
            if q in nm or (r.orig_path and q in r.orig_path.lower()):
                matches.append(r)
        matches.sort(key=lambda r: (
            0 if r.del_status in ("recycle", "intact", "carved") or r.inuse else 1,
            (r.orig_name or r.name).lower()
        ))
        trunc = len(matches) > cap
        return [self._rec_item(r, with_path=True) for r in matches[:cap]], trunc

    def _file_dest_parts(self, r):
        if r.orig_path:
            parts = [p for p in r.orig_path.replace("/", "\\").split("\\") if p]
            if parts:
                return parts
        return self.path_parts(self.tparent.get(r.num, NODE_ROOT)) + [r.orig_name or r.name]

    def collect(self, node, include_deleted):
        """Yield (Rec, relative path parts) for every file under node."""
        if node == NODE_DELETED_ALL:
            for n in self.deleted_nums:
                r = self.recs[n]
                if not r.isdir and not r.recycle_meta:
                    yield r, self._file_dest_parts(r)
            return
        if node == NODE_CARVED_ROOT:
            for gid, nums in self.carved_groups.items():
                gname = self.node_name(gid)
                for n in nums:
                    r = self.recs[n]
                    yield r, ["Carved_Files", gname, r.name]
            return
        if node in self.carved_groups:
            gname = self.node_name(node)
            for n in self.carved_groups[node]:
                r = self.recs[n]
                yield r, ["Carved_Files", gname, r.name]
            return
        if node >= 0 and node in self.recs and not self.recs[node].isdir:
            r = self.recs[node]
            yield r, self._file_dest_parts(r)
            return
        base = self.path_parts(node) if node != NODE_ROOT else []
        stack = [(node, base)]
        while stack:
            nd, parts = stack.pop()
            if nd == NODE_ORPHAN:
                for g in self.children.get(NODE_ORPHAN, ()):
                    stack.append((g, parts + [self.node_name(g)]))
                continue
            for n in self.children.get(nd, ()):
                r = self.recs[n]
                if r.recycle_meta:
                    continue
                if not r.inuse and not include_deleted:
                    continue
                if r.isdir:
                    stack.append((n, parts + [r.orig_name or r.name]))
                elif r.orig_path and include_deleted:
                    yield r, self._file_dest_parts(r)
                else:
                    yield r, parts + [r.orig_name or r.name]
            if nd == NODE_ROOT and self.children.get(NODE_ORPHAN):
                stack.append((NODE_ORPHAN, [self.node_name(NODE_ORPHAN)]))


# ----------------------------------------- free-space deleted file carver ---
def _carve_jpeg(dev, off, max_sz=64 << 20):
    buf = dev.read(off, 262144)
    if len(buf) < 16 or buf[:3] != b"\xff\xd8\xff":
        return 0
    if buf[3] not in (0xC0, 0xC2, 0xC4, 0xDB, 0xE0, 0xE1, 0xE2, 0xE3, 0xEC, 0xED, 0xEE, 0xFE):
        return 0
    pos = 2
    cap = len(buf)

    def ensure(need):
        nonlocal buf, cap
        if need <= cap:
            return True
        if cap >= max_sz:
            return False
        nxt = min(max_sz, max(cap * 2, need + 262144))
        more = dev.read(off + cap, nxt - cap)
        if not more:
            return False
        buf = buf + more
        cap = len(buf)
        return need <= cap

    while pos < max_sz:
        if not ensure(pos + 4):
            return 0
        if buf[pos] != 0xFF:
            return 0
        while pos < cap and buf[pos] == 0xFF:
            pos += 1
            if pos >= cap and not ensure(pos + 2):
                return 0
        m = buf[pos]
        pos += 1
        if m == 0xD9:
            return pos
        if m == 0x00 or m == 0x01 or 0xD0 <= m <= 0xD8:
            continue
        if not ensure(pos + 2):
            return 0
        slen = (buf[pos] << 8) | buf[pos + 1]
        if slen < 2:
            return 0
        pos += slen
        if m == 0xDA:  # Start of Scan: scan entropy stream until unescaped marker
            while pos < max_sz:
                if not ensure(pos + 4096) and pos >= cap:
                    return 0
                j = buf.find(b"\xff", pos)
                if j == -1:
                    pos = cap
                    if cap >= max_sz:
                        return 0
                    continue
                if j + 1 >= cap and not ensure(j + 2):
                    return 0
                nx = buf[j + 1]
                if nx == 0x00 or nx == 0xFF or 0xD0 <= nx <= 0xD7:
                    pos = j + 2
                    continue
                if nx == 0xD9:
                    return j + 2
                pos = j
                break
    return 0


def _carve_png(dev, off, max_sz=128 << 20):
    pos = 8
    for _ in range(65536):
        hdr = dev.read(off + pos, 8)
        if len(hdr) < 8:
            return 0
        ln = struct.unpack_from(">I", hdr, 0)[0]
        ct = hdr[4:8]
        if ln > max_sz or pos + 12 + ln > max_sz:
            return 0
        if not all((65 <= c <= 90) or (97 <= c <= 122) for c in ct):
            return 0
        pos += 12 + ln
        if ct == b"IEND":
            return pos
    return 0


def _carve_gif(dev, off, max_sz=64 << 20):
    buf = dev.read(off, 262144)
    if len(buf) < 14 or buf[:6] not in (b"GIF87a", b"GIF89a"):
        return 0
    cap = len(buf)

    def ensure(need):
        nonlocal buf, cap
        if need <= cap:
            return True
        if cap >= max_sz:
            return False
        nxt = min(max_sz, max(cap * 2, need + 262144))
        more = dev.read(off + cap, nxt - cap)
        if not more:
            return False
        buf = buf + more
        cap = len(buf)
        return need <= cap

    flags = buf[10]
    pos = 13 + (3 * (1 << ((flags & 7) + 1)) if (flags & 0x80) else 0)
    while pos < max_sz:
        if not ensure(pos + 2):
            return 0
        b0 = buf[pos]
        pos += 1
        if b0 == 0x3B:
            return pos
        if b0 == 0x21:  # extension
            pos += 1  # label
        elif b0 == 0x2C:  # image descriptor
            if not ensure(pos + 10):
                return 0
            iflags = buf[pos + 8]
            pos += 9 + (3 * (1 << ((iflags & 7) + 1)) if (iflags & 0x80) else 0)
            pos += 1  # LZW min code size
        else:
            return 0
        # Walk sub-blocks
        while True:
            if not ensure(pos + 1):
                return 0
            sb = buf[pos]
            pos += 1
            if sb == 0:
                break
            pos += sb
    return 0


def _carve_pdf(dev, off, max_sz=128 << 20):
    step = 1 << 20
    pos = 0
    tail = b""
    last_eof = 0
    while pos < max_sz:
        chunk = dev.read(off + pos, step)
        if not chunk:
            break
        work = tail + chunk
        base = pos - len(tail)
        idx = work.find(b"%%EOF")
        while idx != -1:
            end = idx + 5
            while end < len(work) and work[end] in (10, 13, 32):
                end += 1
            last_eof = base + end
            # If followed by null padding at end of cluster, PDF ended here
            if end + 8 <= len(work) and work[end:end + 8] == b"\0" * 8:
                return last_eof
            idx = work.find(b"%%EOF", idx + 5)
        if last_eof and chunk[-64:] == b"\0" * 64:
            return last_eof
        tail = chunk[-16:]
        pos += len(chunk)
    return last_eof


def _carve_zip_office(dev, off, hdr, max_sz=256 << 20):
    # Classify OOXML (.docx/.xlsx/.pptx), ODF, EPUB, or generic .zip
    head4k = dev.read(off, 4096)
    ext, grp = "zip", NODE_CARVED_ARCH
    if b"word/" in head4k:
        ext, grp = "docx", NODE_CARVED_DOC
    elif b"xl/" in head4k:
        ext, grp = "xlsx", NODE_CARVED_DOC
    elif b"ppt/" in head4k:
        ext, grp = "pptx", NODE_CARVED_DOC
    elif b"[Content_Types].xml" in head4k:
        # Check slightly deeper in case [Content_Types].xml exceeds 4 KB
        head64k = dev.read(off, 65536)
        if b"word/" in head64k:
            ext, grp = "docx", NODE_CARVED_DOC
        elif b"xl/" in head64k:
            ext, grp = "xlsx", NODE_CARVED_DOC
        elif b"ppt/" in head64k:
            ext, grp = "pptx", NODE_CARVED_DOC
    elif b"application/vnd.oasis.opendocument.text" in head4k:
        ext, grp = "odt", NODE_CARVED_DOC
    elif b"application/epub+zip" in head4k:
        ext, grp = "epub", NODE_CARVED_DOC

    step = 1 << 20
    pos = 0
    tail = b""
    while pos < max_sz:
        chunk = dev.read(off + pos, step)
        if not chunk:
            break
        work = tail + chunk
        base = pos - len(tail)
        i = work.find(b"PK\x05\x06")
        while i != -1:
            if i + 22 <= len(work):
                cd_sz = u32(work, i + 12)
                cd_off = u32(work, i + 16)
                cmt = u16(work, i + 20)
                abs_i = base + i
                if cd_off + cd_sz == abs_i or cd_off == 0xFFFFFFFF:
                    return abs_i + 22 + cmt, ext, grp
            i = work.find(b"PK\x05\x06", i + 4)
        tail = chunk[-65560:] if len(chunk) > 65560 else chunk
        pos += len(chunk)
    return 0, ext, grp


def _carve_mp4(dev, off, hdr, max_sz=2 << 30):
    brand = hdr[8:12]
    ext = "mov" if brand == b"qt  " else ("m4a" if brand == b"M4A " else "mp4")
    pos = 0
    saw_media = False
    for _ in range(4096):
        bh = dev.read(off + pos, 16)
        if len(bh) < 8:
            break
        sz = struct.unpack_from(">I", bh, 0)[0]
        bt = bh[4:8]
        if not all(32 <= c <= 126 for c in bt):
            break
        min_h = 8
        if sz == 1:
            if len(bh) < 16:
                break
            sz = struct.unpack_from(">Q", bh, 8)[0]
            min_h = 16
        if sz < min_h or pos + sz > max_sz:
            break
        if bt in (b"moov", b"mdat", b"moof"):
            saw_media = True
        pos += sz
    return (pos if saw_media and pos > 32 else 0), ext


_MP3_BR_V1_L3 = (0, 32, 40, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320, 0)
_MP3_SR_V1 = (44100, 48000, 32000, 0)


def _carve_mp3(dev, off, hdr, max_sz=64 << 20):
    if hdr[:3] != b"ID3" or hdr[3] > 4 or any(b & 0x80 for b in hdr[6:10]):
        return 0
    id3_sz = 10 + ((hdr[6] << 21) | (hdr[7] << 14) | (hdr[8] << 7) | hdr[9])
    if id3_sz > (16 << 20):
        return 0
    pos = id3_sz
    frames = 0
    buf = dev.read(off + pos, 262144)
    bpos = 0
    while pos < max_sz and bpos + 4 <= len(buf):
        # Allow padding zeros right after ID3 tag
        if frames == 0 and buf[bpos] == 0:
            while bpos < len(buf) and buf[bpos] == 0:
                bpos += 1
                pos += 1
            if bpos + 4 > len(buf):
                break
        h = struct.unpack_from(">I", buf, bpos)[0]
        if (h & 0xFFE00000) != 0xFFE00000:
            break
        ver = (h >> 19) & 3
        lay = (h >> 17) & 3
        bri = (h >> 12) & 15
        sri = (h >> 10) & 3
        pad = (h >> 9) & 1
        if ver != 3 or lay != 1 or bri in (0, 15) or sri == 3:
            break
        flen = (144 * _MP3_BR_V1_L3[bri] * 1000) // _MP3_SR_V1[sri] + pad
        if flen < 24:
            break
        pos += flen
        bpos += flen
        frames += 1
        if bpos + 4096 > len(buf) and pos < max_sz:
            buf = dev.read(off + pos, 262144)
            bpos = 0
    return pos if frames >= 8 else 0


_CARVE_FIRST_BYTES = frozenset((0xFF, 0x89, 0x25, 0x50, 0x52, 0x00, 0x47, 0x42, 0x37, 0x53, 0x49))


def carve_free_space(dev, vol, idx, progress, cancel, max_files=50000):
    """Scan unallocated clusters on vol for intact deleted files whose MFT entries were lost/wiped."""
    start = vol["start"]
    size = vol["size"] or (dev.size - start)
    cl = vol.get("cluster", 4096)
    total_clusters = size // cl
    # Reset previous carve results so re-running doesn't duplicate
    for gid, nums in idx.carved_groups.items():
        for n in nums:
            idx.recs.pop(n, None)
            idx.tparent.pop(n, None)
        nums.clear()

    # Also skip clusters already pointed to by MFT deleted records that are intact/recycled
    known_starts = set()
    for r in idx.recs.values():
        if r.runs and r.runs[0][0] is not None:
            known_starts.add(r.runs[0][0])

    lcn = 0
    found = 0
    t0 = time.time()
    buf_lcn = -1
    buf = b""
    step_cl = max(1, CHUNK // cl)

    while lcn < total_clusters and found < max_files:
        if cancel.is_set():
            break
        if idx.is_cluster_live(lcn) or lcn in known_starts:
            lcn += 1
            continue
        if not (buf_lcn <= lcn < buf_lcn + len(buf) // cl):
            read_cl = min(step_cl, total_clusters - lcn)
            buf = dev.read(start + lcn * cl, read_cl * cl)
            buf_lcn = lcn
            if not buf:
                break
            el = max(time.time() - t0, 0.001)
            done_b = lcn * cl
            eta = (size - done_b) / (done_b / el) if done_b else 0
            progress(100.0 * lcn / max(total_clusters, 1), found,
                     f"Carving unallocated space ({found} files recovered, ~{eta / 60:.0f} min left)")

        k = (lcn - buf_lcn) * cl
        if k + 32 > len(buf):
            lcn += 1
            continue
        b0 = buf[k]
        if b0 not in _CARVE_FIRST_BYTES:
            lcn += 1
            continue

        hdr = buf[k:k + 32]
        abs_off = start + lcn * cl
        fsz, ext, grp = 0, "", None

        if hdr[:3] == b"\xff\xd8\xff":
            fsz = _carve_jpeg(dev, abs_off)
            ext, grp = "jpg", NODE_CARVED_IMG
        elif hdr[:8] == b"\x89PNG\r\n\x1a\n":
            fsz = _carve_png(dev, abs_off)
            ext, grp = "png", NODE_CARVED_IMG
        elif hdr[:6] in (b"GIF87a", b"GIF89a"):
            fsz = _carve_gif(dev, abs_off)
            ext, grp = "gif", NODE_CARVED_IMG
        elif hdr[:2] == b"BM":
            cand = u32(hdr, 2)
            if u32(hdr, 6) == 0 and u32(hdr, 14) in (12, 40, 52, 56, 108, 124) and 54 <= u32(hdr, 10) < cand <= (128 << 20):
                fsz, ext, grp = cand, "bmp", NODE_CARVED_IMG
        elif hdr[:5] == b"%PDF-" and 48 <= hdr[5] <= 57:
            fsz = _carve_pdf(dev, abs_off)
            ext, grp = "pdf", NODE_CARVED_DOC
        elif hdr[:4] == b"PK\x03\x04":
            fsz, ext, grp = _carve_zip_office(dev, abs_off, hdr)
        elif hdr[:4] == b"RIFF" and hdr[8:12] in (b"WAVE", b"AVI ", b"WEBP"):
            rlen = u32(hdr, 4)
            if 16 <= rlen <= (2 << 30):
                fsz = 8 + rlen
                tag = hdr[8:12]
                if tag == b"WEBP":
                    ext, grp = "webp", NODE_CARVED_IMG
                elif tag == b"WAVE":
                    ext, grp = "wav", NODE_CARVED_MEDIA
                else:
                    ext, grp = "avi", NODE_CARVED_MEDIA
        elif hdr[4:8] == b"ftyp":
            fsz, ext = _carve_mp4(dev, abs_off, hdr)
            grp = NODE_CARVED_MEDIA
        elif hdr[:3] == b"ID3":
            fsz = _carve_mp3(dev, abs_off, hdr)
            ext, grp = "mp3", NODE_CARVED_MEDIA
        elif hdr[:6] == b"7z\xbc\xaf\x27\x1c":
            nh_off, nh_sz = u64(hdr, 12), u64(hdr, 20)
            tot = 32 + nh_off + nh_sz
            if 0 < nh_sz <= (64 << 20) and tot <= (2 << 30):
                fsz, ext, grp = tot, "7z", NODE_CARVED_ARCH
        elif hdr[:16] == b"SQLite format 3\x00":
            ps = struct.unpack_from(">H", hdr, 16)[0]
            ps = 65536 if ps == 1 else ps
            pc = struct.unpack_from(">I", hdr, 28)[0]
            if ps in (512, 1024, 2048, 4096, 8192, 16384, 32768, 65536) and pc > 0 and ps * pc <= (2 << 30):
                fsz, ext, grp = ps * pc, "sqlite", NODE_CARVED_ARCH

        if fsz > 0 and grp is not None and abs_off + fsz <= start + size + cl:
            n_cl = (fsz + cl - 1) // cl
            found += 1
            idx.add_carved(grp, f"recovered_{found:05d}_at_{lcn}.{ext}", lcn, n_cl, fsz)
            lcn += max(1, n_cl)
        else:
            lcn += 1

    progress(100.0, found, "Finished carving")
    return found


# ------------------------------------------------------ finding the volume ---
GPT_TYPES = {
    "a2a0d0ebe5b9334487c068b6b72699c7": "Basic data (NTFS/exFAT/FAT)",
    "28732ac11ff8d211ba4b00a0c93ec93b": "EFI system",
    "16e3c9e35c0bb84d817df92df00215ae": "Microsoft reserved",
    "a4bb94ded106404da16abfd50179d6ac": "Windows recovery",
}


def _probe_default_mft(dev, start, size):
    mft_off = 0xC0000000
    if size and size < mft_off + 4096:
        return None
    buf = dev.read(start + mft_off, 4096)
    if len(buf) < 1024 or buf[:4] != b"FILE":
        return None
    for rs in (1024, 4096):
        if len(buf) < rs:
            continue
        q = parse_record(buf[:rs])
        if q and q["num"] in (0, None) and any(n[1] == "$MFT" for n in q["names"]):
            runs = [r for d in q["datas"] for r in (d["runs"] or [])]
            if runs and runs[0][0] and mft_off % runs[0][0] == 0:
                cl = mft_off // runs[0][0]
                if cl in (512, 1024, 2048, 4096, 8192, 16384, 32768, 65536):
                    return dict(bps=512, cluster=cl, rec=rs, size=size, mft=mft_off)
    return None


def _disk_offset_letters(dev_path):
    if os.name != "nt":
        return {}
    m = re.match(r"^\\\\\.\\PhysicalDrive(\d+)$", dev_path, re.IGNORECASE)
    if not m:
        return {}
    target_disk = int(m.group(1))
    try:
        drives, _ = _win_scan_drives()
        out = {}
        for d in drives:
            if d["disk"] == target_disk and d["offset"] is not None:
                lbl = f"{d['letter']} ({d['label']})" if d["label"] else d["letter"]
                out[d["offset"]] = lbl
        return out
    except Exception:
        return {}


def probe(dev, info=None):
    vols, seen = [], set()
    info = info if info is not None else []
    m_let = re.match(r"^\\\\\.\\([A-Za-z]):$", dev.path) if os.name == "nt" else None
    whole_label = f"Drive {m_let.group(1).upper()}:" if m_let else "Whole device"
    offset_map = _disk_offset_letters(dev.path)

    def match_letter(byte_off):
        for off, lbl in offset_map.items():
            if abs(off - byte_off) <= 4096:
                return lbl
        return None

    def add(start, size, kind, label):
        if start in seen or start < 0:
            return
        b = parse_boot(dev.read(start, 512))
        note = "NTFS boot sector OK"
        if not b and size >= 4096:
            for tail in (512, 4096):
                if size >= tail:
                    bb = parse_boot(dev.read(start + size - tail, 512))
                    if bb:
                        b, note = bb, "boot sector damaged - using the backup copy"
                        break
        if not b and kind == "ntfs-like":
            bm = _probe_default_mft(dev, start, size)
            if bm:
                b, note = bm, "boot sector damaged - $MFT found at default offset"
        if not b:
            if kind != "ntfs-like":
                return
            note = "boot sector damaged - guessing layout (4 KB clusters)"
        seen.add(start)
        vsize = (b["size"] if b else size) or 0
        vols.append(dict(index=len(vols), start=start, size=vsize,
                         boot=b, desc=f"{label}, {vsize / 1e9:.1f} GB - {note}"))

    sec0 = dev.read(0, 4096)
    vbr_ntfs = parse_boot(sec0[:512])
    vbr_other = _detect_other_vbr(sec0[:512])
    if vbr_other and m_let:
        info.append(f"{whole_label} currently has a {vbr_other} boot sector (Disk Rescue recovers NTFS drives; use Deep scan or Carve if it was previously NTFS)")

    if not m_let and not vbr_ntfs and not vbr_other:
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
                    pstart, psize = s * lba, (last - s + 1) * lba
                    kind = "ntfs-like" if e[:16] == BASIC else "other"
                    dlet = match_letter(pstart)
                    tag = f"Drive {dlet} · Partition {i + 1}" if dlet else f"Partition {i + 1} at {pstart / 1e9:.1f} GB"
                    info.append(f"#{i + 1}{f' [{dlet}]' if dlet else ''}: {GPT_TYPES.get(e[:16].hex(), 'other type')} at {pstart / 1e9:.1f} GB, {psize / 1e9:.1f} GB")
                    add(pstart, psize, kind, tag)
        elif sec0[510:512] == b"\x55\xaa" and all(sec0[446 + 16 * j] in (0x00, 0x80) for j in range(4)):
            for i in range(4):
                e = sec0[446 + 16 * i: 462 + 16 * i]
                t, s, n = e[4], u32(e, 8), u32(e, 12)
                if t and t != 0xEE and n:
                    pstart, psize = s * 512, n * 512
                    dlet = match_letter(pstart)
                    tag = f"Drive {dlet} · Partition {i + 1}" if dlet else f"Partition {i + 1} at {pstart / 1e9:.1f} GB"
                    info.append(f"#{i + 1}{f' [{dlet}]' if dlet else ''}: type 0x{t:02x} at {pstart / 1e9:.1f} GB, {psize / 1e9:.1f} GB")
                    add(pstart, psize, "ntfs-like" if t in (0x07, 0x17, 0x27) else "other", tag)

    add(0, dev.size, "ntfs-like" if (m_let and not vbr_other) else "whole", whole_label)
    if not vols:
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
                                       for o in vols)]
    for k, v in enumerate(vols):
        v["index"] = k
    if not vols and dev.size:
        seen.add(0)
        vols.append(dict(index=0, start=0, size=dev.size, boot=None,
                         desc=f"No NTFS signature found on {whole_label} - raw scan ({dev.size / 1e9:.1f} GB)"))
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
                    progress(100.0 * doneb / max(total, 1), len(idx._raw_base), "Reading file table")
            done = len(idx._raw_base) > 16
    if not done:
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
            progress(100.0 * (pos - o) / max(e - o, 1), len(idx._raw_base), "Scanning whole drive for files")
    idx.finish(dev, vol)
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

    def _write_compressed(self, r, fo):
        cl, start = self.vol["cluster"], self.vol["start"]
        cu_cl = 1 << (r.cunit if 0 < r.cunit <= 8 else 4)
        flat = []
        max_clusters = (r.size + cl - 1) // cl + cu_cl
        for lcn, length in r.runs:
            take = min(length, max(0, max_clusters - len(flat)))
            if take <= 0:
                break
            if lcn is None:
                flat.extend([None] * take)
            else:
                flat.extend(range(lcn, lcn + take))

        bad0 = self.dev.bad
        written = 0
        saw_nonzero = False
        idx_c = 0
        while written < r.size and idx_c < len(flat):
            if self.cancel.is_set():
                raise InterruptedError
            unit = flat[idx_c:idx_c + cu_cl]
            if len(unit) < cu_cl:
                unit = unit + [None] * (cu_cl - len(unit))
            idx_c += cu_cl
            want = min(cu_cl * cl, r.size - written)
            alloc = [x for x in unit if x is not None]
            if not alloc:
                fo.write(b"\0" * want)
            elif len(alloc) == cu_cl and unit[-1] is not None:
                # Uncompressed 16-cluster unit
                raw = bytearray()
                for c_lcn in unit:
                    b = self.dev.read(start + c_lcn * cl, cl)
                    raw += b + b"\0" * (cl - len(b))
                chunk = bytes(raw[:want])
                if not saw_nonzero and any(chunk):
                    saw_nonzero = True
                fo.write(chunk)
                self.stats.bytes_copied += len(chunk)
            else:
                # Compressed unit stored in leading allocated clusters
                comp = bytearray()
                for c_lcn in unit:
                    if c_lcn is None:
                        break
                    b = self.dev.read(start + c_lcn * cl, cl)
                    comp += b + b"\0" * (cl - len(b))
                decomp = _lznt1_decompress(bytes(comp), want)
                if not saw_nonzero and any(decomp):
                    saw_nonzero = True
                fo.write(decomp)
                self.stats.bytes_copied += len(decomp)
            written += want
        return self.dev.bad - bad0, written, saw_nonzero

    def write_file(self, r, fo):
        cl, start = self.vol["cluster"], self.vol["start"]
        if r.res is not None:
            data = r.res[:r.size]
            fo.write(data)
            return 0, len(data), bool(any(data))
        if r.dflags & 0x4000:
            raise IOError("encrypted (EFS) file - cannot be read without the Windows EFS key")
        if r.size > 0 and not r.runs:
            raise IOError("file data pointers were wiped on deletion (try 'Carve deleted files')")
        if r.dflags & 0x0001:
            return self._write_compressed(r, fo)

        bad0, written = self.dev.bad, 0
        saw_nonzero = False
        eff_init = r.init if (r.inuse or r.init > 0) else r.size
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
                    if written > 0:
                        break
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
                    if pos < eff_init:
                        k = min(m, eff_init - pos)
                        buf = buf[:k] + b"\0" * (m - k)
                    else:
                        buf = b"\0" * m
                    if not saw_nonzero and any(buf):
                        saw_nonzero = True
                    fo.write(buf)
                    self.stats.bytes_copied += m
                    off += m
                    left -= m
            written += n
        if written == 0 and r.size > 0:
            raise IOError(f"0 of {r.size} bytes mapped (damaged record)")
        return self.dev.bad - bad0, written, saw_nonzero

    def run(self):
        files = []
        for nd in self.nodes:
            files += list(self.idx.collect(nd, self.deleted))
        seen_recs, seen_paths, plan = set(), set(), []
        for r, parts in files:
            if r.num in seen_recs:
                continue
            seen_recs.add(r.num)
            p = self.dest.joinpath(*[safe(x) for x in parts])
            if str(p).lower() in seen_paths:
                p = p.with_name(f"{p.stem} (rec {r.num}){p.suffix}")
            seen_paths.add(str(p).lower())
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
                        bad, written, saw_nz = self.write_file(r, fo)
                    os.replace(part, p)
                except BaseException:
                    try:
                        part.unlink()
                    except OSError:
                        pass
                    raise
                damaged = False
                if bad:
                    damaged = True
                    self.problems.append((str(p), f"{bad} unreadable block(s) - file may be damaged"))
                    self.log(f"[!] {p.name}: {bad} unreadable block(s) replaced by zeros")
                if written < r.size:
                    damaged = True
                    self.problems.append((str(p), f"partial recovery: salvaged {written} of {r.size} bytes"))
                    self.log(f"[!] {p.name}: partial recovery ({written} of {r.size} bytes salvaged)")
                if not r.inuse and r.res is None and r.size >= 512 and not saw_nz:
                    damaged = True
                    self.problems.append((str(p), "all bytes are zero - content likely erased by SSD TRIM"))
                    self.log(f"[!] {p.name}: all zero bytes (likely erased by SSD TRIM)")
                elif r.del_status == "partial":
                    damaged = True
                    self.problems.append((str(p), "deleted file - some clusters were reused by newer files"))
                    self.log(f"[!] {p.name}: some clusters overlapped newer files - check file integrity")
                if damaged:
                    self.stats.files_partial += 1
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
                 f"warnings/partial={s.files_partial}. Report: rescue_report.csv in the destination.")


# ----------------------------------------------------------- web server ---
TOKEN = secrets.token_urlsafe(16)
S = {"dev": None, "vols": [], "vol": None, "idx": None, "scan": {}, "scan_thread": None,
     "scan_cancel": threading.Event(), "rec": None, "rec_thread": None, "log": [],
     "lock": threading.Lock()}


def list_devices():
    if os.name == "nt":
        try:
            return _win_scan_drives()
        except Exception:
            return [], []
    drives, disks = [], []
    mounts = {}
    try:
        for line in open("/proc/mounts", encoding="utf-8", errors="replace"):
            parts = line.split()
            if len(parts) >= 3 and parts[0].startswith("/dev/"):
                mounts[parts[0]] = (parts[1], parts[2])
    except OSError:
        pass
    try:
        for d in sorted(os.listdir("/sys/block")):
            if d.startswith(("loop", "ram", "zram", "dm-")):
                continue
            sz = int(open(f"/sys/block/{d}/size").read()) * 512
            disks.append(dict(kind="disk", name=f"/dev/{d}  ({sz / 1e9:.0f} GB)", path=f"/dev/{d}", size=sz))
            for sub in sorted(os.listdir(f"/sys/block/{d}")):
                if os.path.isfile(f"/sys/block/{d}/{sub}/partition"):
                    psz = int(open(f"/sys/block/{d}/{sub}/size").read()) * 512
                    devp = f"/dev/{sub}"
                    mnt, fs = mounts.get(devp, ("", "partition"))
                    sz_txt = f"{psz / 1e9:.0f} GB" if psz >= 1e9 else f"{psz / 1e6:.0f} MB"
                    drives.append(dict(
                        kind="letter",
                        letter=sub,
                        title=mnt or f"/dev/{sub}",
                        sub=f"{sz_txt} · {fs}",
                        size=psz,
                        status="ok",
                        name=f"{devp}  ({sz_txt})",
                        path=devp,
                    ))
    except OSError:
        pass
    if sys.platform == "darwin" and not disks:
        try:
            for d in sorted(os.listdir("/dev")):
                if re.match(r"^disk\d+$", d):
                    disks.append(dict(kind="disk", name=f"/dev/{d}", path=f"/dev/{d}", size=0))
                elif re.match(r"^disk\d+s\d+$", d):
                    drives.append(dict(kind="letter", letter=d, title=f"/dev/{d}", sub="partition",
                                       size=0, status="ok", name=f"/dev/{d}", path=f"/dev/{d}"))
        except OSError:
            pass
    return drives, disks


def list_roots():
    roots = []
    if os.name == "nt":
        import ctypes
        import ctypes.wintypes as wt
        k = _win_k32()
        old_mode = k.SetErrorMode(0x8001)
        try:
            mask = k.GetLogicalDrives()
            for i in range(26):
                if not (mask & (1 << i)):
                    continue
                c = chr(65 + i)
                root = f"{c}:\\"
                dtype = k.GetDriveTypeW(root)
                if dtype in (1, 5):
                    continue
                vname = ctypes.create_unicode_buffer(261)
                fsname = ctypes.create_unicode_buffer(261)
                if not k.GetVolumeInformationW(root, vname, 260, None, None, None, fsname, 260):
                    continue
                fb = ctypes.c_ulonglong(0)
                tb = ctypes.c_ulonglong(0)
                tfb = ctypes.c_ulonglong(0)
                free_b = None
                if k.GetDiskFreeSpaceExW(root, ctypes.byref(fb), ctypes.byref(tb), ctypes.byref(tfb)):
                    free_b = int(fb.value)
                lbl = vname.value.strip() or ("Network Drive" if dtype == 4 else "Local Disk")
                free_txt = f"{free_b / 1e9:.0f} GB free" if free_b is not None else "Mounted"
                roots.append(dict(
                    letter=f"{c}:",
                    label=lbl,
                    free=free_b,
                    name=f"{c}:\\  {lbl} ({free_txt})",
                    path=root,
                ))
        finally:
            k.SetErrorMode(old_mode)
    else:
        for base in ("/", "/mnt", "/media", "/Volumes", str(Path.home())):
            if os.path.isdir(base):
                roots.append(dict(letter=base, label="", free=None, name=base, path=base))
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
    path = normalize_source_path(path)
    if not path:
        return dict(error="Choose a drive (e.g. D: or F:) or enter a path.")
    if S["dev"]:
        S["dev"].close()
        S["dev"] = None
    S["idx"] = S["vol"] = None
    try:
        dev = Device(path)
    except PermissionError:
        return dict(error="Permission denied. Run this program as Administrator (Windows) or with sudo (Linux/macOS).")
    except OSError as e:
        return dict(error=f"Cannot open {path}: {e.strerror or e}")
    S["dev"] = dev
    info = []
    vols = probe(dev, info)
    S["vols"] = vols
    return dict(path=path, size=dev.size, table=info,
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
            S["scan"].update(done=True, records=len(idx.recs), deleted=len(idx.deleted_nums), pct=100, phase="Finished")
            if not idx.recs:
                S["scan"]["error"] = "No files could be found on this volume. Try 'Carve deleted files' to scan raw free space."
        except Exception as e:
            S["scan"].update(done=True, error=f"Scan failed: {e}")

    S["scan_thread"] = threading.Thread(target=work, daemon=True)
    S["scan_thread"].start()
    return dict(ok=True)


def do_carve(vi=0):
    if not S["dev"]:
        return dict(error="Open a drive first.")
    if S["scan_thread"] and S["scan_thread"].is_alive():
        return dict(error="Already scanning.")
    if not S["vol"]:
        if not S["vols"]:
            return dict(error="Open a drive first.")
        S["vol"] = S["vols"][min(vi, len(S["vols"]) - 1)]
    if not S["idx"]:
        S["idx"] = Index()
    S["scan"] = dict(pct=0, records=0, phase="Starting free-space carve", done=False, error=None, carve=True)
    S["scan_cancel"] = threading.Event()

    def prog(pct, n, phase):
        S["scan"].update(pct=pct, records=n, phase=phase)

    def work():
        try:
            found = carve_free_space(S["dev"], S["vol"], S["idx"], prog, S["scan_cancel"])
            S["scan"].update(done=True, records=found, pct=100, phase="Finished carving")
        except Exception as e:
            S["scan"].update(done=True, error=f"Carve failed: {e}")

    S["scan_thread"] = threading.Thread(target=work, daemon=True)
    S["scan_thread"].start()
    return dict(ok=True)


def jlog(m):
    with S["lock"]:
        S["log"].append(m)


def _same_volume_error(src_path, vol, dest_path, drives_override=None):
    if os.name != "nt":
        return None
    dm = re.match(r"^([A-Za-z]):", dest_path)
    if not dm:
        return None
    dest_let = dm.group(1).upper()
    sm = re.match(r"^\\\\\.\\([A-Za-z]):$", src_path)
    if sm and sm.group(1).upper() == dest_let:
        return f"Destination is on Drive {dest_let}:, which you are recovering from. Choose a different drive."
    pm = re.match(r"^\\\\\.\\PhysicalDrive(\d+)$", src_path, re.IGNORECASE)
    if pm and vol:
        disk_num = int(pm.group(1))
        try:
            drives = drives_override if drives_override is not None else _win_scan_drives()[0]
            for d in drives:
                if d["letter"].upper() == f"{dest_let}:" and d["disk"] == disk_num:
                    d0 = d["offset"] or 0
                    d1 = d0 + (d["size"] or 0)
                    v0 = vol.get("start", 0)
                    v1 = v0 + (vol.get("size") or 0)
                    if d1 > d0 and v1 > v0 and d0 < v1 and v0 < d1:
                        return f"Destination ({dest_let}:) overlaps the volume you are recovering from. Choose a different drive."
        except Exception:
            pass
    return None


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
    err = _same_volume_error(S["dev"].path, S["vol"], dest)
    if err:
        return dict(error=err)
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
            drives, disks = list_devices()
            return self._send(200, dict(devices=drives, disks=disks, admin=_is_admin(), nt=(os.name == "nt")))
        if p == "/api/probe":
            return self._send(200, do_probe(g("path")))
        if p == "/api/scan_status":
            return self._send(200, dict(S["scan"]))
        if p == "/api/tree":
            if not S["idx"]:
                return self._send(200, dict(error="not scanned"))
            items, trunc = S["idx"].listing(int(g("node", "5")), g("deleted") == "1", g("only_deleted") == "1")
            return self._send(200, dict(items=items, truncated=trunc))
        if p == "/api/search":
            if not S["idx"]:
                return self._send(200, dict(error="not scanned"))
            items, trunc = S["idx"].search(g("q"), g("deleted") == "1", g("only_deleted") == "1")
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
        if u.path == "/api/carve":
            return self._send(200, do_carve(int(body.get("volume", 0))))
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
            if rc > 32:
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
:root{--bg:#f6f7f9;--card:#fff;--ink:#1c2333;--mut:#6b7385;--line:#e2e5ec;--acc:#2f6bff;--ok:#1a9d5c;--bad:#d64545;--amber:#d97706}
@media(prefers-color-scheme:dark){:root{--bg:#12151c;--card:#1b2030;--ink:#e8ebf3;--mut:#8f98ad;--line:#2b3247;--acc:#5b8bff;--ok:#3ccf8a;--bad:#ff6b6b;--amber:#f59e0b}}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--ink);font:14px/1.45 system-ui,Segoe UI,sans-serif}
header{padding:16px 24px;border-bottom:1px solid var(--line);display:flex;align-items:baseline;gap:12px;flex-wrap:wrap}
h1{font-size:18px;margin:0}header span{color:var(--mut)}
main{display:grid;grid-template-columns:1.18fr 1fr;gap:16px;padding:16px 24px;max-width:1340px;margin:auto}
@media(max-width:900px){main{grid-template-columns:1fr}}
.card{background:var(--card);border:1px solid var(--line);border-radius:12px;padding:14px}
.sec-hd{display:flex;align-items:center;justify-content:space-between;gap:8px;margin:0 0 10px}
h2{font-size:12px;text-transform:uppercase;letter-spacing:.06em;color:var(--mut);margin:0 0 10px}
.sec-hd h2{margin:0}
.linkbtn{padding:3px 9px;font-size:12px;border-radius:6px}
.row{display:flex;gap:8px;align-items:center;margin-bottom:8px;flex-wrap:wrap}
input[type=text],select{flex:1;padding:8px 10px;border:1px solid var(--line);border-radius:8px;background:transparent;color:var(--ink);min-width:0;font:inherit}
select option{background:var(--card)}
button{padding:8px 14px;border-radius:8px;border:1px solid var(--line);background:transparent;color:var(--ink);cursor:pointer;font:inherit}
button:hover{border-color:var(--acc)}button.pri{background:var(--acc);border-color:var(--acc);color:#fff;font-weight:600}
button:disabled{opacity:.5;cursor:default}
.drives{display:grid;grid-template-columns:repeat(auto-fill,minmax(175px,1fr));gap:8px;margin-bottom:10px}
.dcard{display:flex;align-items:center;gap:10px;padding:8px 10px;border:1px solid var(--line);border-radius:10px;cursor:pointer;user-select:none;transition:border-color .15s,background .15s}
.dcard:hover{border-color:var(--acc)}
.dcard.active{border-color:var(--acc);background:rgba(47,107,255,.1)}
.dcard.damaged{border-color:var(--amber)}
.dcard.damaged.active{border-color:var(--acc)}
.dlet{min-width:40px;height:40px;padding:0 6px;border-radius:8px;background:rgba(47,107,255,.12);color:var(--acc);font-weight:700;font-size:16px;display:flex;align-items:center;justify-content:center;flex-shrink:0}
.dcard.damaged .dlet{background:rgba(217,119,6,.16);color:var(--amber)}
.dmeta{min-width:0;flex:1}
.dtitle{font-weight:600;font-size:13px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.dsub{font-size:11.5px;color:var(--mut);white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.dcard.damaged .dsub{color:var(--amber);font-weight:500}
.chips{display:flex;flex-wrap:wrap;gap:6px;margin-bottom:8px;align-items:center}
.chip{padding:3px 10px;border-radius:99px;border:1px solid var(--line);font-size:12px;cursor:pointer;user-select:none}
.chip:hover{border-color:var(--acc);color:var(--acc)}
.chip.active{border-color:var(--acc);background:rgba(47,107,255,.12);color:var(--acc);font-weight:600}
.chip.disabled{opacity:.45;cursor:not-allowed;pointer-events:none}
.sublbl{font-size:12px;color:var(--mut);margin:2px 0 6px}
.toolbar{display:flex;gap:6px;align-items:center;flex-wrap:wrap;margin:6px 0}
.seg{display:inline-flex;border:1px solid var(--line);border-radius:8px;overflow:hidden}
.seg button{border:0;border-radius:0;padding:5px 10px;font-size:12.5px}
.seg button.on{background:var(--acc);color:#fff;font-weight:600}
#tree{height:400px;overflow:auto;border:1px solid var(--line);border-radius:8px;padding:6px}
.node{white-space:nowrap}.line{display:flex;align-items:center;gap:4px;padding:1.5px 2px;border-radius:4px}.line:hover{background:rgba(127,127,127,.1)}
.tw{width:16px;text-align:center;cursor:pointer;color:var(--mut);user-select:none}.kids{margin-left:18px}
.size{color:var(--mut);font-size:12px;margin-left:6px}.hint{color:var(--mut);font-size:11.5px;margin-left:6px}
.err{color:var(--bad);font-size:12px;margin:4px 0 4px 22px}
.tag{font-size:11px;padding:0 6px;border-radius:99px;margin-left:6px;border:1px solid transparent}
.tag.ok{color:var(--ok);background:rgba(26,157,92,.12);border-color:rgba(26,157,92,.3)}
.tag.warn{color:var(--amber);background:rgba(217,119,6,.12);border-color:rgba(217,119,6,.3)}
.tag.bad{color:var(--bad);background:rgba(214,69,69,.12);border-color:rgba(214,69,69,.3)}
.tag.carve{color:var(--acc);background:rgba(47,107,255,.12);border-color:rgba(47,107,255,.3)}
.bar{height:10px;background:var(--line);border-radius:99px;overflow:hidden;margin:8px 0}.bar>div{height:100%;width:0;background:var(--acc);transition:width .3s}
.stats{display:flex;gap:14px;flex-wrap:wrap;font-size:13px}.stats b{font-size:16px}
#log{height:170px;overflow:auto;background:rgba(127,127,127,.08);border-radius:8px;padding:8px;font:12px/1.4 ui-monospace,Consolas,monospace;white-space:pre-wrap}
.note{font-size:12px;color:var(--mut);margin-top:8px}.sel{color:var(--mut);font-size:12px;margin:6px 0 0}
.warn{background:rgba(214,69,69,.12);border:1px solid var(--bad);border-radius:8px;padding:8px 10px;margin-bottom:8px;font-size:13px}
dialog{border:1px solid var(--line);border-radius:12px;background:var(--card);color:var(--ink);width:min(560px,92vw);padding:14px}
dialog::backdrop{background:rgba(0,0,0,.4)}#dl{height:300px;overflow:auto;border:1px solid var(--line);border-radius:8px;margin:8px 0}
#dl div{padding:5px 10px;cursor:pointer}#dl div:hover{background:rgba(127,127,127,.12)}
</style></head><body>
<header><h1>Disk Rescue</h1><span>Recover folders &amp; deleted files from damaged, RAW, or formatted NTFS drives. Strictly read-only on source.</span></header>
<main>
<section class="card">
 <div class="sec-hd"><h2>1 · Open the drive</h2><button class="linkbtn" onclick="loadDevs()">↻ Refresh drives</button></div>
 <div id="adminwarn"></div>
 <div id="letwrap" hidden><div class="sublbl" id="letlbl">Click a drive (C:, D:, F:, …):</div><div class="drives" id="devs"></div></div>
 <div id="diskwrap" hidden><div class="sublbl" id="disklbl">Whole physical disks (use if your drive has no letter):</div><div class="chips" id="disks"></div></div>
 <div class="row"><input type="text" id="src" placeholder="Drive letter (e.g. D: or F:), \\.\PhysicalDrive1, or C:\image.img" onkeydown="if(event.key==='Enter')openDrive()"><button onclick="openDrive()">Open</button></div>
 <div class="row" id="volrow" hidden><select id="vol"></select><button class="pri" id="scanbtn" onclick="scan()">Scan for files</button><button id="carvebtn" onclick="carve()" title="Scan unallocated clusters for deleted photos, PDFs, Office docs, videos, audio & archives whose MFT records were lost">Carve deleted files</button></div>
 <div class="row" id="deeprow" hidden><button id="deepbtn" onclick="deep()">Partition lost? Deep scan whole disk</button><button onclick="stopJob()">Stop</button></div>
 <div class="note" id="tbl"></div>
 <div class="bar" id="sbar" hidden><div id="spb"></div></div><div class="note" id="sinfo"></div>

 <h2 style="margin-top:14px">2 · Tick what to recover</h2>
 <div class="toolbar">
  <div class="seg">
   <button id="mAll" class="on" onclick="setMode('all')">All files</button>
   <button id="mInc" onclick="setMode('inc')">+ Show deleted</button>
   <button id="mDel" onclick="setMode('del')">Deleted only</button>
  </div>
  <input type="text" id="q" placeholder="Search filename or .ext (e.g. .jpg, .pdf)" oninput="onSearch()" style="padding:5px 9px;font-size:12.5px">
  <button class="linkbtn" id="tickall" onclick="tickVisible()" hidden>Tick all shown</button>
 </div>
 <div id="tree" style="margin-top:6px"><div class="note" style="margin:8px">Click a drive above (like D: or F:) and press <b>Scan for files</b>. For permanently deleted or quick-formatted files, also try <b>Carve deleted files</b>.</div></div>
 <div class="sel" id="sel">Nothing selected</div>
 <div class="note">Status badges: <span class="tag ok">intact / Recycle Bin</span> clusters untouched · <span class="tag warn">partial</span> some clusters overwritten · <span class="tag carve">carved</span> found in raw free space (Note: SSDs with TRIM may zero deleted blocks).</div>
</section>
<section>
 <div class="card"><h2>3 · Where to save</h2>
  <div id="dstwrap" hidden><div class="sublbl">Quick pick destination drive:</div><div class="chips" id="dstroots"></div></div>
  <div class="row"><input type="text" id="dest" placeholder="Folder on a DIFFERENT drive, e.g. E:\Recovered"><button onclick="openPicker()">Browse…</button></div>
  <label><input type="checkbox" id="resume" checked> Resume: skip files already recovered</label>
  <div class="note">Never save onto the drive you're recovering from (stop writing to that drive immediately so deleted files aren't overwritten).</div>
 </div>
 <div class="card" style="margin-top:16px"><h2>4 · Recover</h2>
  <div class="row"><button class="pri" id="go" onclick="start()">Start recovery</button><button onclick="stopJob()">Stop</button><span id="msg" style="color:var(--bad)"></span></div>
  <div class="bar"><div id="pb"></div></div>
  <div class="stats"><span>Recovered <b id="sOk">0</b></span><span>Skipped <b id="sSk">0</b></span><span>Failed <b id="sBad">0</b></span><span>Warnings/Partial <b id="sDm">0</b></span><span><b id="sGb">0</b> / <span id="sTot">0</span> GB</span></div>
  <div class="note" id="cur" style="white-space:nowrap;overflow:hidden;text-overflow:ellipsis"></div>
  <div id="log"></div>
  <div class="note">A <code>rescue_report.csv</code> listing any overwritten, TRIM-zeroed, or damaged files is saved in the destination.</div>
 </div>
</section></main>
<dialog id="dlg"><b>Choose destination folder</b><div class="note" id="dpath"></div><div id="dl"></div>
 <div class="row"><input type="text" id="newf" placeholder="New folder name (optional)"><button onclick="mk()">Create here</button></div>
 <div class="row" style="justify-content:flex-end"><button onclick="dlg.close()">Cancel</button><button class="pri" onclick="useHere()">Use this folder</button></div></dialog>
<script>
const T="__TOKEN__",$=id=>document.getElementById(id);
const api=(p,o)=>fetch(p+(p.includes('?')?'&':'?')+'t='+T,o).then(r=>r.json());
const fmt=n=>n>1e9?(n/1e9).toFixed(1)+' GB':n>1e6?(n/1e6).toFixed(1)+' MB':n>1e3?(n/1e3).toFixed(0)+' KB':n+' B';
let since=0,curSrc='',cachedRoots=[],mode='all',scanned=false,qTimer=null;
function showDel(){return mode!=='all'}
function onlyDel(){return mode==='del'}
function setMode(m){
 mode=m;
 $('mAll').classList.toggle('on',m==='all');
 $('mInc').classList.toggle('on',m==='inc');
 $('mDel').classList.toggle('on',m==='del');
 if(scanned)reloadTree();
}
function srcLetter(p){const m=(p||'').match(/^(?:\\\\\.\\)?([A-Za-z]):?[\\\/]?$/);return m?m[1].toUpperCase()+':':''}
function markActive(path){
 curSrc=path||'';
 document.querySelectorAll('.dcard,.chip[data-src]').forEach(el=>{el.classList.toggle('active',el.dataset.src===curSrc)});
 renderDstRoots();
}
function renderDstRoots(){
 const box=$('dstroots');box.innerHTML='';
 const sLet=srcLetter(curSrc);
 if(!cachedRoots.length){$('dstwrap').hidden=true;return}
 $('dstwrap').hidden=false;
 cachedRoots.forEach(r=>{
  if(!r.letter||r.letter.startsWith('/'))return;
  const same=sLet&&r.letter.toUpperCase()===sLet;
  const c=document.createElement('span');
  c.className='chip'+(same?' disabled':'');
  c.textContent=same?(r.letter+' (source drive)'):r.name;
  if(!same)c.onclick=()=>{const sep=r.path.includes('\\')?'\\':'/';$('dest').value=r.path.replace(/[\\\/]$/,'')+sep+'Recovered_Files';renderDstRoots()};
  if(!same&&$('dest').value.toUpperCase().startsWith(r.letter.toUpperCase()))c.classList.add('active');
  box.append(c);
 });
 if(!box.children.length)$('dstwrap').hidden=true;
}
async function loadDevs(){
 const [d,rt]=await Promise.all([api('/api/devices'),api('/api/roots')]);
 cachedRoots=rt.roots||[];
 $('adminwarn').innerHTML=d.admin?'':'<div class="warn"><b>Not running as administrator.</b> Drives are listed below, but opening a raw drive needs Administrator rights. Close this and start again with “Run as administrator” (Windows) or <code>sudo</code> (Linux/macOS).</div>';
 const devs=$('devs');devs.innerHTML='';
 const list=d.devices||[];
 if(list.length){
  $('letwrap').hidden=false;
  $('letlbl').textContent=d.nt?'Click a drive (C:, D:, F:, …):':'Partitions / volumes:';
  list.forEach(r=>{
   if(!r.path)return;
   const card=document.createElement('div');
   card.className='dcard'+(r.status==='damaged'?' damaged':'')+(r.path===curSrc?' active':'');
   card.dataset.src=r.path;
   const badge=document.createElement('div');badge.className='dlet';badge.textContent=r.letter||'?';
   const meta=document.createElement('div');meta.className='dmeta';
   const t=document.createElement('div');t.className='dtitle';t.textContent=r.title||r.name;
   const s=document.createElement('div');s.className='dsub';s.textContent=r.sub||'';
   meta.append(t,s);card.append(badge,meta);
   card.title=r.name;
   card.onclick=()=>{$('src').value=r.path;markActive(r.path);openDrive()};
   devs.append(card);
  });
 }else{$('letwrap').hidden=true}
 const disks=$('disks');disks.innerHTML='';
 const dlist=d.disks||[];
 if(dlist.length){
  $('diskwrap').hidden=false;
  $('disklbl').textContent=list.length?'Whole physical disks (use if your drive has no letter):':'Physical disks:';
  dlist.forEach(r=>{
   if(!r.path)return;
   const c=document.createElement('span');c.className='chip'+(r.path===curSrc?' active':'');c.dataset.src=r.path;
   c.textContent=r.name;c.onclick=()=>{$('src').value=r.path;markActive(r.path);openDrive()};
   disks.append(c);
  });
 }else{$('diskwrap').hidden=true}
 renderDstRoots();
}
loadDevs();
$('dest').addEventListener('input',renderDstRoots);
async function openDrive(){const p=$('src').value.trim();if(!p)return;$('sinfo').textContent='Opening…';$('volrow').hidden=true;$('deeprow').hidden=true;$('tbl').textContent='';scanned=false;
 const r=await api('/api/probe?path='+encodeURIComponent(p));
 if(r.error){$('sinfo').innerHTML='<span style="color:var(--bad)">'+r.error+'</span>';return}
 if(r.path){$('src').value=r.path;markActive(r.path)}
 $('deeprow').hidden=false;$('tbl').textContent=r.table&&r.table.length?'Info: '+r.table.join('  |  '):'';
 if(!r.volumes.length){$('sinfo').textContent='No NTFS volume found in the partition table. Try the deep scan below.';return}
 fillVols(r.volumes);$('volrow').hidden=false;
 const letName=srcLetter(r.path||p);
 $('sinfo').textContent=r.volumes.length===1&&letName
  ?'Drive '+letName+' opened ('+fmt(r.size)+'). Press “Scan for files” (or “Carve deleted files” if quick-formatted).'
  :'Drive opened ('+fmt(r.size)+'). Pick the volume and press “Scan for files”.'}
function fillVols(vs){$('vol').innerHTML='';vs.forEach(v=>{const o=document.createElement('option');o.value=v.index;o.textContent=v.desc;$('vol').append(o)})}
function lockScanBtns(v){$('scanbtn').disabled=v;$('carvebtn').disabled=v;$('deepbtn').disabled=v}
async function deep(){lockScanBtns(true);$('sbar').hidden=false;$('volrow').hidden=true;
 const r=await api('/api/deepscan',{method:'POST',body:'{}'});if(r.error){$('sinfo').textContent=r.error;lockScanBtns(false);return}pollScan()}
async function scan(){lockScanBtns(true);$('sbar').hidden=false;$('tree').innerHTML='';
 const r=await api('/api/scan',{method:'POST',body:JSON.stringify({volume:+$('vol').value})});
 if(r.error){$('sinfo').textContent=r.error;lockScanBtns(false);return}pollScan()}
async function carve(){lockScanBtns(true);$('sbar').hidden=false;
 const r=await api('/api/carve',{method:'POST',body:JSON.stringify({volume:+$('vol').value||0})});
 if(r.error){$('sinfo').textContent=r.error;lockScanBtns(false);return}pollScan()}
async function pollScan(){const s=await api('/api/scan_status');
 $('spb').style.width=s.pct+'%';$('sinfo').textContent=(s.phase||'')+' – '+(s.records||0)+' items';
 if(!s.done){setTimeout(pollScan,650);return}
 lockScanBtns(false);
 if(s.error){$('sinfo').innerHTML='<span style="color:var(--bad)">'+s.error+'</span>';return}
 if(s.deep){fillVols(s.found);$('volrow').hidden=false;$('sinfo').textContent='Deep scan finished – '+s.found.length+' volume(s) found. Pick yours and press Scan for files.';return}
 scanned=true;
 if(s.carve){
  if(mode==='all')setMode('inc');else reloadTree();
  $('sinfo').textContent='Free-space carving finished – '+s.records+' deleted file(s) carved from unallocated space.';
  return;
 }
 const delNote=s.deleted?' ('+s.deleted+' deleted/recycled files found – click “+ Show deleted” or “Deleted only” to view)':'';
 $('sinfo').textContent='Scan finished – '+s.records+' items'+delNote+'.';
 reloadTree()}
function onSearch(){clearTimeout(qTimer);qTimer=setTimeout(()=>{if(scanned)reloadTree()},200)}
function tickVisible(){
 document.querySelectorAll('#tree>.node>.line>input[type=checkbox]').forEach(cb=>{cb.checked=true});
 upd();
}
async function reloadTree(){
 const tree=$('tree');tree.innerHTML='';
 const q=$('q').value.trim();
 if(q){
  const d=await api('/api/search?q='+encodeURIComponent(q)+'&deleted='+(showDel()?1:0)+'&only_deleted='+(onlyDel()?1:0));
  if(d.error){tree.append(Object.assign(document.createElement('div'),{className:'err',textContent:d.error}));return}
  $('tickall').hidden=!d.items.length;
  d.items.forEach(x=>tree.append(mkNode(x,false)));
  if(!d.items.length)tree.append(Object.assign(document.createElement('div'),{className:'note',style:'margin:8px',textContent:'No matching files found.'+(showDel()?'':' Try switching to “+ Show deleted” or “Carve deleted files”.')}));
  if(d.truncated)tree.append(Object.assign(document.createElement('div'),{className:'err',textContent:'(first 500 matches shown – refine your search)'}));
  upd();return;
 }
 $('tickall').hidden=true;
 await fill(tree,5,false);
}
function mkBadge(it){
 const st=it.status;
 if(!it.deleted&&!st)return null;
 const sp=document.createElement('span');
 if(st==='recycle'){sp.className='tag ok';sp.textContent='Recycle Bin · intact'}
 else if(st==='intact'){sp.className='tag ok';sp.textContent='deleted · intact'}
 else if(st==='partial'){sp.className='tag warn';sp.textContent='deleted · partial'}
 else if(st==='wiped'){sp.className='tag bad';sp.textContent='deleted · runs wiped (use Carve)'}
 else if(st==='carved'){sp.className='tag carve';sp.textContent='carved'}
 else if(st==='summary'){sp.className='tag ok';sp.textContent='quick view'}
 else if(it.deleted){sp.className='tag warn';sp.textContent='deleted'}
 else return null;
 return sp;
}
function mkNode(it,checked){
 const isDir=it.isdir;const n=document.createElement('div');n.className='node';n.dataset.id=it.id;n.dataset.dir=isDir?1:0;
 const l=document.createElement('div');l.className='line';
 const tw=document.createElement('span');tw.className='tw';tw.textContent=isDir?'▸':'';
 const cb=document.createElement('input');cb.type='checkbox';cb.checked=checked;
 const icon=it.id===-2?'🗑️ ':it.id===-3?'🔍 ':(isDir?'📁 ':'📄 ');
 const nm=document.createElement('span');nm.textContent=icon+it.name;
 l.append(tw,cb,nm);
 if(!isDir){const s=document.createElement('span');s.className='size';s.textContent=fmt(it.size);l.append(s)}
 const b=mkBadge(it);if(b)l.append(b);
 if(it.hint){const h=document.createElement('span');h.className='hint';h.textContent='('+it.hint+')';l.append(h)}
 n.append(l);cb.onchange=()=>{n.querySelectorAll('input[type=checkbox]').forEach(c=>c.checked=cb.checked);upd()};
 if(isDir){const k=document.createElement('div');k.className='kids';k.hidden=true;n.append(k);let loaded=false;
  const tog=async()=>{if(!loaded){loaded=true;tw.textContent='…';await fill(k,it.id,cb.checked)}k.hidden=!k.hidden;tw.textContent=k.hidden?'▸':'▾'};
  tw.onclick=tog;nm.onclick=tog;nm.style.cursor='pointer'}
 return n}
async function fill(el,id,checked){
 const d=await api('/api/tree?node='+id+'&deleted='+(showDel()?1:0)+'&only_deleted='+(onlyDel()?1:0));
 if(d.error){el.append(Object.assign(document.createElement('div'),{className:'err',textContent:d.error}));return}
 d.items.forEach(x=>el.append(mkNode(x,checked)));
 if(!d.items.length&&id===5)el.append(Object.assign(document.createElement('div'),{className:'note',style:'margin:8px',textContent:onlyDel()?'No deleted MFT records found. Click “Carve deleted files” above to scan raw free space.':'No files found.'}));
 if(!d.items.length&&id!==5)el.append(Object.assign(document.createElement('div'),{className:'err',textContent:'(empty)'}));
 if(d.truncated)el.append(Object.assign(document.createElement('div'),{className:'err',textContent:'(first 5000 entries shown – tick the parent folder to include everything)'}));
 upd()}
function picks(el){const out=[];for(const n of el.children){if(!n.classList||!n.classList.contains('node'))continue;
 const cb=n.querySelector(':scope>.line>input');
 if(cb.checked)out.push(+n.dataset.id);else if(n.dataset.dir==='1'){const k=n.querySelector(':scope>.kids');if(k)out.push(...picks(k))}}return out}
function upd(){const p=picks($('tree'));$('sel').textContent=p.length?p.length+' item(s) selected (folders include everything inside)':'Nothing selected'}
async function start(){$('msg').textContent='';
 const nodes=picks($('tree'));
 const incDel=showDel()||nodes.some(n=>n===-2||n===-3||n<-3);
 const r=await api('/api/start',{method:'POST',body:JSON.stringify({dest:$('dest').value.trim(),nodes:nodes,deleted:incDel,resume:$('resume').checked})});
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
 if(!p){const d=await api('/api/roots');cachedRoots=d.roots||[];renderDstRoots();$('dpath').textContent='Drives';dcur='';
  const sLet=srcLetter(curSrc);
  d.roots.forEach(r=>{if(sLet&&r.letter&&r.letter.toUpperCase()===sLet)return;row('💾 '+r.name,r.path)});return}
 const d=await api('/api/ls?path='+encodeURIComponent(p));dcur=p;$('dpath').textContent=p;
 row('⬆ ..',d.parent||'');if(d.error){dl.append(Object.assign(document.createElement('div'),{textContent:'Cannot open: '+d.error}));return}
 d.dirs.forEach(x=>row('📁 '+x.name,x.path))}
function row(t,p){const e=document.createElement('div');e.textContent=t;e.onclick=()=>browse(p);$('dl').append(e)}
function useHere(){if(dcur){$('dest').value=dcur;renderDstRoots();dlg.close()}}
function mk(){const n=$('newf').value.trim();if(!n||!dcur)return;const sep=dcur.includes('\\')?'\\':'/';$('dest').value=dcur.replace(/[\\\/]$/,'')+sep+n;renderDstRoots();dlg.close()}
</script></body></html>'''


if __name__ == "__main__":
    main()
