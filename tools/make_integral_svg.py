#!/usr/bin/env python3
"""Build the integral costume from the workspace integrate.svg.

Adds a transparent bounding rectangle around the sign (like every other glyph
costume) and scales the stroke so the visible sign is 0.95 of the costume box.
"""
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
SRC = HERE.parent / 'integrate.svg'
OUT = HERE / 'assets' / 'glyphs' / 'big_int.svg'
BOX_H = 111.27913          # costume height, keeps the printer's scale factor
STROKE = 2.4               # stroke width in stage px at 100%
INSET = 0.95               # visible sign size relative to the costume box
FILL = '#ff0000'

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
    i = 0; cur = (0.0, 0.0); pts = []
    while i < len(toks):
        t = toks[i]
        if re.match(r'[A-Za-z]', t):
            cmd = t; i += 1
            continue
        if cmd in 'Cc':
            x1, y1, x2, y2, x, y = (float(toks[i + k]) for k in range(6)); i += 6
            if cmd == 'c': x1 += cur[0]; y1 += cur[1]; x2 += cur[0]; y2 += cur[1]; x += cur[0]; y += cur[1]
            p0 = cur; cur = (x, y); pts += cubic(p0, (x1, y1), (x2, y2), (x, y))
        elif cmd in 'Mm':
            x, y = float(toks[i]), float(toks[i + 1]); i += 2
            cur = (x, y); pts.append(cur); cmd = 'L'
        else:
            i += 1
    return pts

def main():
    src = SRC.read_text()
    m = re.search(r'translate\(([-\d.]+),([-\d.]+)\)', src)
    tx, ty = float(m.group(1)), float(m.group(2))
    d = re.search(r'<path d="([^"]*)"', src).group(1)
    pts = sample_path(d)
    half = STROKE / 2
    xs = [p[0] for p in pts]; ys = [p[1] for p in pts]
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
           round(box_w / 2 - cx * k, 5), round(BOX_H / 2 - cy * k, 5), round(k, 6),
           FILL, round(STROKE / k, 6), d))
    OUT.write_text(svg)
    print('aspect %.5f  box %.2f x %.2f  scale %.6f' % (box_w / BOX_H, box_w, BOX_H, k))

if __name__ == '__main__':
    main()
