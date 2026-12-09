#!/usr/bin/env python3
"""Tall parentheses costumes: the ( and ) glyphs stretched vertically.

  parenL2 / parenR2   2x tall, same width
  parenL3 / parenR3   3x tall, same width

The stroke keeps its width (only y is scaled) and the ink stays centred in the
costume box, so the printer can stamp them at any size.
"""
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
GLYPHS = HERE / 'assets' / 'glyphs'
SRC = {'L': 'ascii_040', 'R': 'ascii_041'}


def fmt(v):
    return ('%.6f' % v).rstrip('0').rstrip('.')


def path_y_bounds(d):
    toks = re.findall(r'[MLQHVCZmlqhvcz]|[-+]?\d*\.?\d+', d)
    i = 0
    cmd = None
    cur = (0.0, 0.0)
    start = (0.0, 0.0)
    ys = []
    while i < len(toks):
        t = toks[i]
        if re.match(r'[A-Za-z]', t):
            cmd = t
            i += 1
            if cmd in 'Zz':
                cur = start
            continue
        if cmd in 'Mm':
            x, y = float(toks[i]), float(toks[i + 1]); i += 2
            if cmd == 'm':
                x += cur[0]; y += cur[1]
            cur = start = (x, y)
            ys.append(y)
            cmd = 'L' if cmd == 'M' else 'l'
        elif cmd in 'Ll':
            x, y = float(toks[i]), float(toks[i + 1]); i += 2
            if cmd == 'l':
                x += cur[0]; y += cur[1]
            cur = (x, y)
            ys.append(y)
        elif cmd in 'Hh':
            x = float(toks[i]); i += 1
            if cmd == 'h':
                x += cur[0]
            cur = (x, cur[1])
            ys.append(cur[1])
        elif cmd in 'Vv':
            y = float(toks[i]); i += 1
            if cmd == 'v':
                y += cur[1]
            cur = (cur[0], y)
            ys.append(y)
        elif cmd in 'Qq':
            _, y1, x, y = (float(toks[i + k]) for k in range(4)); i += 4
            if cmd == 'q':
                y1 += cur[1]; x += cur[0]; y += cur[1]
            ys.extend([y1, y])
            cur = (x, y)
        elif cmd in 'Cc':
            _, y1, _, y2, x, y = (float(toks[i + k]) for k in range(6)); i += 6
            if cmd == 'c':
                y1 += cur[1]; y2 += cur[1]; x += cur[0]; y += cur[1]
            ys.extend([y1, y2, y])
            cur = (x, y)
        else:
            i += 1
    return min(ys), max(ys)


def source_metrics():
    ref = (GLYPHS / (SRC['L'] + '.svg')).read_text(encoding='utf-8')
    vm = re.search(r'\bviewBox="([-\d.]+)[,\s]+([-\d.]+)[,\s]+([-\d.]+)[,\s]+([-\d.]+)"', ref)
    if not vm:
        raise ValueError('viewBox not found in %s.svg' % SRC['L'])
    vx, vy, vw, vh = (float(g) for g in vm.groups())
    pad = -vx if vx < 0 else 0.0
    pad_y = -vy if vy < 0 else 0.0
    box_w = vw - 2 * pad
    box_h = vh - 2 * pad_y
    d = re.search(r'<path\b[^>]*\bd="([^"]*)"', ref).group(1)
    y_min, y_max = path_y_bounds(d)
    ink_cy = (y_min + y_max) / 2.0
    return box_w, box_h, pad, ink_cy


def build(src_name, k, box_w, box_h, pad, ink_cy):
    src = (GLYPHS / (src_name + '.svg')).read_text(encoding='utf-8')
    d = re.search(r'<path\b[^>]*\bd="([^"]*)"', src).group(1)
    h = box_h * k
    ty = h / 2.0 - k * ink_cy
    nw = box_w + 2 * pad
    nh = h + 2 * pad
    return (
        '<svg xmlns="http://www.w3.org/2000/svg" width="%s" height="%s" '
        'viewBox="%s %s %s %s"><rect x="%s" y="%s" width="%s" height="%s" '
        'fill="#ffffff" fill-opacity="0"/><g transform="translate(0,%s) '
        'scale(1,%s)"><path d="%s" fill="#ff0000"/></g></svg>'
        '<!--rotationCenter:%s:%s-->\n'
        % (fmt(nw), fmt(nh), fmt(-pad), fmt(-pad), fmt(nw), fmt(nh),
           fmt(-pad), fmt(-pad), fmt(nw), fmt(nh), round(ty, 5), k, d,
           fmt(box_w / 2.0), fmt(h / 2.0)))


def main():
    box_w, box_h, pad, ink_cy = source_metrics()
    for k in (2, 3):
        for side, src in SRC.items():
            out = GLYPHS / ('paren%s%d.svg' % (side, k))
            out.write_text(build(src, k, box_w, box_h, pad, ink_cy), encoding='utf-8')
            print(out.name, 'ok')

if __name__ == '__main__':
    main()
