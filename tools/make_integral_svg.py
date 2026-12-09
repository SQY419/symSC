#!/usr/bin/env python3
"""Build the integral costume from the workspace integrate.svg.

Adds a transparent bounding rectangle around the sign (like every other glyph
costume) and scales the stroke so the visible sign is 0.95 of the costume box.
"""
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
OUT = HERE / 'assets' / 'glyphs' / 'big_int.svg'
DEFAULT_SRCS = [
    HERE / 'integrate.svg',
    HERE.parent / 'integrate.svg',
    OUT,
]
BOX_H = 111.27913          # costume height, keeps the printer's scale factor
STROKE = 2.4               # stroke width in stage px at 100%
INSET = 0.95               # visible sign size relative to the costume box
FILL = '#ff0000'


def resolve_src(argv):
    if len(argv) > 1:
        p = Path(argv[1])
        if not p.exists():
            raise FileNotFoundError('source SVG not found: %s' % p)
        return p
    for cand in DEFAULT_SRCS:
        if cand.exists():
            return cand
    raise FileNotFoundError('no source integrate SVG found (pass path as argv[1])')


def cubic(p0, p1, p2, p3, n=24):
    pts = []
    for k in range(1, n + 1):
        t = k / n
        u = 1 - t
        pts.append((u**3*p0[0] + 3*u*u*t*p1[0] + 3*u*t*t*p2[0] + t**3*p3[0],
                    u**3*p0[1] + 3*u*u*t*p1[1] + 3*u*t*t*p2[1] + t**3*p3[1]))
    return pts


def sample_path(d):
    toks = re.findall(r'[MLCmlcQqZzHhVvSs]|[-+]?\d*\.?\d+', d)
    i = 0; cmd = None; cur = (0.0, 0.0); start = (0.0, 0.0); pts = []
    while i < len(toks):
        t = toks[i]
        if re.match(r'[A-Za-z]', t):
            cmd = t; i += 1
            if cmd in 'Zz':
                cur = start
            continue
        if cmd in 'Cc':
            x1, y1, x2, y2, x, y = (float(toks[i + k]) for k in range(6)); i += 6
            if cmd == 'c':
                x1 += cur[0]; y1 += cur[1]; x2 += cur[0]; y2 += cur[1]; x += cur[0]; y += cur[1]
            p0 = cur; cur = (x, y); pts += cubic(p0, (x1, y1), (x2, y2), (x, y))
        elif cmd in 'Qq':
            x1, y1, x, y = (float(toks[i + k]) for k in range(4)); i += 4
            if cmd == 'q':
                x1 += cur[0]; y1 += cur[1]; x += cur[0]; y += cur[1]
            p0 = cur
            for k in range(1, 13):
                tt = k / 12.0; u = 1.0 - tt
                pts.append((u*u*p0[0] + 2*u*tt*x1 + tt*tt*x, u*u*p0[1] + 2*u*tt*y1 + tt*tt*y))
            cur = (x, y)
        elif cmd in 'Mm':
            x, y = float(toks[i]), float(toks[i + 1]); i += 2
            if cmd == 'm':
                x += cur[0]; y += cur[1]
            cur = start = (x, y); pts.append(cur)
            cmd = 'L' if cmd == 'M' else 'l'
        elif cmd in 'Ll':
            x, y = float(toks[i]), float(toks[i + 1]); i += 2
            if cmd == 'l':
                x += cur[0]; y += cur[1]
            cur = (x, y); pts.append(cur)
        elif cmd in 'Hh':
            x = float(toks[i]); i += 1
            if cmd == 'h':
                x += cur[0]
            cur = (x, cur[1]); pts.append(cur)
        elif cmd in 'Vv':
            y = float(toks[i]); i += 1
            if cmd == 'v':
                y += cur[1]
            cur = (cur[0], y); pts.append(cur)
        else:
            i += 1
    return pts


def extract_ink_path(src):
    for attrs in re.findall(r'<path\b([^>]*)>', src):
        if 'fill-opacity="0"' in attrs:
            continue
        dm = re.search(r'\bd="([^"]*)"', attrs)
        if dm:
            return dm.group(1)
    m = re.search(r'<path\b[^>]*\bd="([^"]*)"', src)
    if not m:
        raise ValueError('no <path d="..."> found in source SVG')
    return m.group(1)


def main():
    src_path = resolve_src(sys.argv)
    src = src_path.read_text(encoding='utf-8')
    m = re.search(r'translate\(([-\d.]+)[,\s]+([-\d.]+)\)', src)
    tx, ty = (float(m.group(1)), float(m.group(2))) if m else (0.0, 0.0)
    d = extract_ink_path(src)
    pts = sample_path(d)
    half = STROKE / 2
    xs = [p[0] + tx for p in pts]; ys = [p[1] + ty for p in pts]
    ink_w = (max(xs) + half) - (min(xs) - half)
    ink_h = (max(ys) + half) - (min(ys) - half)
    cx = (max(xs) + min(xs)) / 2; cy = (max(ys) + min(ys)) / 2
    k = BOX_H * INSET / ink_h                    # uniform scale of the source
    box_w = round(BOX_H * ink_w / ink_h, 5)
    svg = (
        '<svg xmlns="http://www.w3.org/2000/svg" width="%s" height="%s" '
        'viewBox="0 0 %s %s"><rect x="0" y="0" width="%s" height="%s" fill="#ffffff" '
        'fill-opacity="0"/><g transform="translate(%s,%s) scale(%s)" fill="none" '
        'stroke="%s" stroke-width="%s" stroke-linecap="round" '
        'stroke-miterlimit="10"><path d="%s"/></g></svg>\n'
        % (box_w, BOX_H, box_w, BOX_H, box_w, BOX_H,
           round(box_w / 2 - (cx - tx) * k, 5), round(BOX_H / 2 - (cy - ty) * k, 5), round(k, 6),
           FILL, round(STROKE / k, 6), d))
    OUT.write_text(svg, encoding='utf-8')
    print('aspect %.5f  box %.2f x %.2f  scale %.6f' % (box_w / BOX_H, box_w, BOX_H, k))

if __name__ == '__main__':
    main()
