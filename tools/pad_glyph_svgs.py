#!/usr/bin/env python3
"""Add a transparent margin around every Source Code Pro glyph costume.

This changes only the SVG canvas/viewBox and its transparent background rect;
glyph path coordinates are untouched, so at the same print size the glyphs
keep their size and centre, while the costume's transparent rectangle grows.
It can patch the source SVGs and an already-built .sb3 directly (no compile).
"""
import hashlib
import json
import os
import re
import sys
import tempfile
import zipfile
from pathlib import Path

PAD = 24.0
SVG_DIR = Path("assets/glyphs")


def fmt(v):
    return ("%.3f" % v).rstrip("0").rstrip(".")


def parse_size(svg):
    m = re.search(r'\bwidth="([\d.]+)"\s+height="([\d.]+)"', svg)
    if not m:
        raise ValueError("width/height not found")
    return float(m.group(1)), float(m.group(2))


def pad_svg(svg, pad=PAD):
    w, h = parse_size(svg)
    vm = re.search(r'\bviewBox="([-\d.]+)[,\s]+([-\d.]+)[,\s]+([-\d.]+)[,\s]+([-\d.]+)"', svg)
    if vm and float(vm.group(1)) < 0:
        # already padded with negative origin
        return svg
    nw, nh = w + 2 * pad, h + 2 * pad
    svg = re.sub(r'\bwidth="[\d.]+"\s+height="[\d.]+"',
                 'width="%s" height="%s"' % (fmt(nw), fmt(nh)), svg, count=1)
    svg = re.sub(r'\bviewBox="[^"]*"',
                 'viewBox="%s %s %s %s"' % (fmt(-pad), fmt(-pad), fmt(nw), fmt(nh)),
                 svg, count=1)
    # The transparent background rect is the first <rect> in every glyph.
    svg = re.sub(
        r'<rect\b[^>]*fill-opacity="0"[^>]*/>',
        '<rect x="%s" y="%s" width="%s" height="%s" fill="#ffffff" fill-opacity="0"/>'
        % (fmt(-pad), fmt(-pad), fmt(nw), fmt(nh)),
        svg, count=1)
    return svg


def patch_sources():
    changed = 0
    for p in sorted(SVG_DIR.glob("*.svg")):
        old = p.read_text(encoding="utf-8")
        new = pad_svg(old)
        if new != old:
            p.write_text(new, encoding="utf-8")
            changed += 1
    print("padded source svgs:", changed)


def printer_paths():
    line = next(l for l in Path("printer.gs").read_text(encoding="utf-8").splitlines()
                if l.startswith("costumes "))
    return re.findall(r'"(assets/glyphs/[^"]+\.svg)"', line)


def patch_sb3(path, out_path=None):
    src = PrinterPaths = printer_paths()
    with zipfile.ZipFile(path) as zf:
        entries = [(info, zf.read(info.filename)) for info in zf.infolist()]
    project = None
    for info, data in entries:
        if info.filename == "project.json":
            project = json.loads(data.decode("utf-8"))
            break
    if project is None:
        raise SystemExit("project.json not found")
    printer = next(t for t in project["targets"] if t.get("name") == "printer")
    costumes = printer["costumes"]
    if len(costumes) != len(src):
        raise SystemExit("costume count mismatch: %d vs %d" % (len(costumes), len(src)))
    old_entries = {c["md5ext"] for c in costumes}
    new_assets = {}
    for c, src_path in zip(costumes, src):
        data = Path(src_path).read_bytes()
        md5 = hashlib.md5(data).hexdigest()
        md5ext = md5 + ".svg"
        c["assetId"] = md5
        c["md5ext"] = md5ext
        new_assets[md5ext] = data
    out = []
    for info, data in entries:
        if info.filename in old_entries:
            continue
        if info.filename == "project.json":
            data = json.dumps(project, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
        out.append((info, data))
    for name, data in new_assets.items():
        info = zipfile.ZipInfo(name)
        info.compress_type = zipfile.ZIP_DEFLATED
        out.append((info, data))
    target = out_path or path
    fd, tmp = tempfile.mkstemp(suffix=".sb3", dir=os.path.dirname(os.path.abspath(target)) or ".")
    os.close(fd)
    try:
        with zipfile.ZipFile(tmp, "w", compression=zipfile.ZIP_DEFLATED) as zf:
            for info, data in out:
                zf.writestr(info, data)
        os.replace(tmp, target)
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)
    print("patched sb3:", target, "costumes:", len(new_assets))


if __name__ == "__main__":
    patch_sources()
    for p in sys.argv[1:]:
        patch_sb3(p)
