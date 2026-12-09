#!/usr/bin/env python3
"""Replace the build-stamp placeholder inside a compiled .sb3.

Usage: python3 tools/stamp_build.py symSC.sb3 "2026-11-15 19:42:03"
"""
import json
import os
import re
import sys
import tempfile
import zipfile

STAMP_RE = re.compile(r"symSC build (?:BUILD_STAMP|\d{4}-\d{2}-\d{2} \d{2}:\d{2}:\d{2})")


def walk(value, stamp):
    if isinstance(value, str):
        if value.startswith("symSC build "):
            return "symSC build " + stamp
        return STAMP_RE.sub(lambda _m: "symSC build " + stamp, value)
    if isinstance(value, list):
        return [walk(item, stamp) for item in value]
    if isinstance(value, dict):
        return {key: walk(item, stamp) for key, item in value.items()}
    return value


def atomic_write_sb3(path, entries):
    fd, tmp = tempfile.mkstemp(suffix=".sb3", dir=os.path.dirname(os.path.abspath(path)) or ".")
    os.close(fd)
    try:
        with zipfile.ZipFile(tmp, "w", compression=zipfile.ZIP_DEFLATED) as zf:
            for info, data in entries:
                zf.writestr(info, data)
        os.replace(tmp, path)
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)


def main():
    if len(sys.argv) < 3:
        sys.stderr.write("usage: stamp_build.py <file.sb3> <stamp>\n")
        return 1
    path = sys.argv[1]
    stamp = " ".join(sys.argv[2:])
    with zipfile.ZipFile(path) as zf:
        entries = [(info, zf.read(info.filename)) for info in zf.infolist()]
    out = []
    for info, data in entries:
        if info.filename == "project.json":
            project = json.loads(data.decode("utf-8"))
            data = json.dumps(walk(project, stamp), ensure_ascii=False,
                              separators=(",", ":")).encode("utf-8")
        out.append((info, data))
    atomic_write_sb3(path, out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
