#!/usr/bin/env python3
"""Set Scratch rotationCenterX/Y for every printer glyph costume.

The SVG canvases have transparent padding, so the renderer must not default to
the padded canvas centre.  Each glyph keeps its original content-centre from the
SVG rotationCenter comment (or the original canvas centre when absent).
"""
import json
import os
import re
import sys
import tempfile
import zipfile


def center_from_svg(data):
    s = data.decode("utf-8")
    wm = re.search(r'\bwidth="([\d.]+)"\s+height="([\d.]+)"', s)
    vm = re.search(r'\bviewBox="([-\d.]+)[,\s]+([-\d.]+)[,\s]+([-\d.]+)[,\s]+([-\d.]+)"', s)
    if not wm or not vm:
        return None
    w, h = float(wm.group(1)), float(wm.group(2))
    x0, y0 = float(vm.group(1)), float(vm.group(2))
    cm = re.search(r'<!--rotationCenter:([-\d.]+):([-\d.]+)-->', s)
    if cm:
        return float(cm.group(1)), float(cm.group(2))
    return x0 + w / 2, y0 + h / 2


def main():
    if len(sys.argv) != 2:
        sys.stderr.write("usage: set_glyph_rotation.py <file.sb3>\n")
        return 2
    path = sys.argv[1]
    with zipfile.ZipFile(path) as zf:
        entries = [(info, zf.read(info.filename)) for info in zf.infolist()]
    entry_map = {i.filename: d for i, d in entries}
    out = []
    for info, data in entries:
        if info.filename == "project.json":
            project = json.loads(data.decode("utf-8"))
            printer = next(t for t in project.get("targets", []) if t.get("name") == "printer")
            for c in printer.get("costumes", []):
                svg = entry_map.get(c.get("md5ext"))
                if svg is None:
                    continue
                center = center_from_svg(svg)
                if center:
                    c["rotationCenterX"] = round(center[0], 6)
                    c["rotationCenterY"] = round(center[1], 6)
            data = json.dumps(project, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
        out.append((info, data))
    fd, tmp = tempfile.mkstemp(suffix=".sb3", dir=os.path.dirname(os.path.abspath(path)) or ".")
    os.close(fd)
    try:
        with zipfile.ZipFile(tmp, "w", compression=zipfile.ZIP_DEFLATED) as zf:
            for info, data in out:
                zf.writestr(info, data)
        os.replace(tmp, path)
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)
    print("set glyph rotation centers:", path)


if __name__ == "__main__":
    sys.exit(main())
