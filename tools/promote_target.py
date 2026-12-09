#!/usr/bin/env python3
"""Move one sprite target directly after Stage in an .sb3.

Usage: python3 tools/promote_target.py <file.sb3> <target-name>

Target order in project.json is the Scratch sprite layer/list order.  Moving
asker to index 1 makes it the first character without changing any blocks or
broadcast references.
"""
import json
import os
import sys
import tempfile
import zipfile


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
    if len(sys.argv) != 3:
        sys.stderr.write("usage: promote_target.py <file.sb3> <target-name>\n")
        return 2
    path, name = sys.argv[1], sys.argv[2]
    with zipfile.ZipFile(path) as zf:
        entries = [(info, zf.read(info.filename)) for info in zf.infolist()]
    out = []
    found = False
    for info, data in entries:
        if info.filename == "project.json":
            project = json.loads(data.decode("utf-8"))
            targets = project.get("targets", [])
            idx = next((i for i, t in enumerate(targets) if t.get("name") == name), -1)
            if idx >= 0:
                if targets[idx].get("isStage"):
                    sys.stderr.write("promote_target: refusing to move Stage target %r\n" % name)
                    return 1
                found = True
                if idx != 1:
                    target = targets.pop(idx)
                    targets.insert(1, target)
            data = json.dumps(project, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
        out.append((info, data))
    if not found:
        sys.stderr.write("promote_target: target %r not found, left order unchanged\n" % name)
    atomic_write_sb3(path, out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
