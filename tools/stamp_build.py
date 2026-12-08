#!/usr/bin/env python3
"""Replace the build-stamp placeholder inside a compiled .sb3.

Usage: python3 tools/stamp_build.py symSC.sb3 "2026-11-15 19:42:03"
"""
import json
import sys
import zipfile


def walk(value, stamp):
    if isinstance(value, str):
        return value.replace("symSC build BUILD_STAMP", "symSC build " + stamp)
    if isinstance(value, list):
        return [walk(item, stamp) for item in value]
    if isinstance(value, dict):
        return {key: walk(item, stamp) for key, item in value.items()}
    return value


def main():
    if len(sys.argv) < 3:
        sys.stderr.write("usage: stamp_build.py <file.sb3> <stamp>\n")
        return 1
    path = sys.argv[1]
    stamp = " ".join(sys.argv[2:])
    with zipfile.ZipFile(path) as zf:
        entries = [(info, zf.read(info.filename)) for info in zf.infolist()]
    with zipfile.ZipFile(path, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        for info, data in entries:
            if info.filename == "project.json":
                project = json.loads(data.decode("utf-8"))
                data = json.dumps(walk(project, stamp), ensure_ascii=False,
                                  separators=(",", ":")).encode("utf-8")
            zf.writestr(info, data)
    return 0


if __name__ == "__main__":
    sys.exit(main())
