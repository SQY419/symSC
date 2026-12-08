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
BOX_W, BOX_H = 24.32, 45.344
INK_CY = 25.155          # vertical centre of the ( ) ink in the source box
SRC = {'L': 'ascii_040', 'R': 'ascii_041'}

def build(src_name, k):
    src = (GLYPHS / (src_name + '.svg')).read_text()
    d = re.search(r'<path d="([^"]*)"', src).group(1)
    h = BOX_H * k
    ty = h / 2 - k * INK_CY
    return (
        '<svg xmlns="http://www.w3.org/2000/svg" width="%s" height="%s" '
        'viewBox="0 0 %s %s"><rect x="0" y="0" width="%s" height="%s" '
        'fill="#ffffff" fill-opacity="0"/><g transform="translate(0,%s) '
        'scale(1,%s)"><path d="%s" fill="#ff0000"/></g></svg>\n'
        % (BOX_W, h, BOX_W, h, BOX_W, h, round(ty, 5), k, d))

def main():
    for k in (2, 3):
        for side, src in SRC.items():
            out = GLYPHS / ('paren%s%d.svg' % (side, k))
            out.write_text(build(src, k))
            print(out.name, 'ok')

if __name__ == '__main__':
    main()
