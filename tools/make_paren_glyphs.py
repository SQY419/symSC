#!/usr/bin/env python3
"""Tall parentheses costumes: the ( and ) glyphs stretched vertically.

  parenL1_5 / parenR1_5   1.5x tall, same width
  parenL2   / parenR2     2x tall (reference)
  parenL2_5 / parenR2_5   2.5x tall, same width
  parenL3   / parenR3     3x tall (reference)

The 2x and 3x pairs are the reference shapes; the 1.5x / 2.5x pairs are derived
from them by scaling the glyph vertically about the ink origin.  The stroke
keeps its width (only y is scaled) and the ink stays centred in the costume
box, so the printer can stamp them at any size.

  python3 tools/make_paren_glyphs.py
"""
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
GLYPHS = HERE / 'assets' / 'glyphs'
PAD = 12.0
BOX_W, BOX_H = 24.32, 45.344
# new height -> reference costume height
TARGETS = {1.5: 2.0, 2.5: 3.0}
NAMES = {1.5: '1_5', 2.5: '2_5'}


def fmt(v):
    return ('%.6f' % v).rstrip('0').rstrip('.')


def build(side, k, ref_k):
    src = GLYPHS / ('paren%s%d.svg' % (side, int(ref_k)))
    text = src.read_text(encoding='utf-8')
    m = re.search(r'(<g\b.*</g>)</svg>', text, re.S)
    if not m:
        raise ValueError('glyph group not found in %s' % src)
    inner = m.group(1)
    scale = k / ref_k
    w = BOX_W + 2 * PAD
    h = BOX_H * k
    nh = h + 2 * PAD
    return (
        '<svg version="1.1" xmlns="http://www.w3.org/2000/svg" '
        'xmlns:xlink="http://www.w3.org/1999/xlink" width="%s" height="%s" '
        'viewBox="%s %s %s %s"><g transform="scale(1,%s)">%s</g></svg>'
        '<!--rotationCenter:%s:%s-->\n'
        % (fmt(w), fmt(nh), fmt(-PAD), fmt(-PAD), fmt(w), fmt(nh),
           repr(scale), inner, fmt(BOX_W / 2.0), fmt(h / 2.0)))


def main():
    for k, ref_k in TARGETS.items():
        for side in ('L', 'R'):
            out = GLYPHS / ('paren%s%s.svg' % (side, NAMES[k]))
            out.write_text(build(side, k, ref_k), encoding='utf-8')
            print(out.name, 'ok')


if __name__ == '__main__':
    main()
