#!/usr/bin/env python3
"""Relational symbol costumes used by the reSTeX renderer.

  le.svg  ≤     ge.svg  ≥     ne.svg  ≠

They reuse the source glyph boxes of <, = and > (96.64 x 138.688, rotation
centre 24.32:45.344) so print_text can place them in the same character cell.
"""
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
GLYPHS = HERE / 'assets' / 'glyphs'
HEAD = ('<svg xmlns="http://www.w3.org/2000/svg" width="96.64" '
        'height="138.688" viewBox="-24 -24 96.64 138.688">'
        '<rect x="-24" y="-24" width="96.64" height="138.688" '
        'fill="#ffffff" fill-opacity="0"/>')
TAIL = '</svg><!--rotationCenter:24.32:45.344-->\n'

LT = 'M36.7 65.02 12.82 48.86V44.84L36.7 28.68V33.76L17.42 46.72V46.98L36.7 59.94Z'
GT = 'M11.94 65.02V59.94L31.22 46.98V46.72L11.94 33.76V28.68L35.82 44.84V48.86Z'
EQ = 'M10.6 42.08V38.12H38.04V42.08ZM10.6 55.82V51.86H38.04V55.82Z'

# The < / > half is lifted 6 units so the underline sits below it in the cell.
LE = ('<g transform="translate(0,-6)"><path d="%s" fill="#ff0000"/></g>'
      '<path d="M12.82 62.8V66.8H36.7V62.8Z" fill="#ff0000"/>' % LT)
GE = ('<g transform="translate(0,-6)"><path d="%s" fill="#ff0000"/></g>'
      '<path d="M11.94 62.8V66.8H35.82V62.8Z" fill="#ff0000"/>' % GT)
NE = ('<path d="%s" fill="#ff0000"/>'
      '<path d="M33.9 30.2L38.1 31.7L14.6 63.1L10.4 61.6Z" fill="#ff0000"/>' % EQ)


def main():
    for name, body in (('le', LE), ('ge', GE), ('ne', NE)):
        out = GLYPHS / (name + '.svg')
        out.write_text(HEAD + body + TAIL, encoding='utf-8')
        print(out.name, 'ok')


if __name__ == '__main__':
    main()
