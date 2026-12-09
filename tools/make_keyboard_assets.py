#!/usr/bin/env python3
"""Generate the square keyboard + round trigger costumes.

    python3 tools/make_keyboard_assets.py

assets/keyboard.png : 600x472 (2x; Scratch displays 300x236), square corners
assets/button.svg   : 48x48 round trigger
"""
import os
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "assets"
FONT_CANDIDATES = [
    os.environ.get("SYMSC_FONT", ""),
    "/System/Library/Fonts/Supplemental/Arial Unicode.ttf",
    "/Library/Fonts/Arial Unicode.ttf",
    "/System/Library/Fonts/Hiragino Sans GB.ttc",
    "/System/Library/Fonts/PingFang.ttc",
    "/System/Library/Fonts/STHeiti Medium.ttc",
    "/system/fonts/NotoSansCJK-Regular.ttc",
    "/usr/share/fonts/opentype/noto/NotoSansCJK-Regular.ttc",
    "/usr/share/fonts/noto-cjk/NotoSansCJK-Regular.ttc",
    "/usr/share/fonts/truetype/noto/NotoSansCJK-Regular.ttc",
    "/usr/share/fonts/truetype/wqy/wqy-zenhei.ttc",
    "C:/Windows/Fonts/msyh.ttc",
    "C:/Windows/Fonts/simhei.ttf",
]
S = 2
W, H = 300, 236


def find_font():
    for cand in FONT_CANDIDATES:
        if cand and Path(cand).is_file():
            return Path(cand)
    return None


FONT = find_font()

KEYS = [
    [("7", "7"), ("8", "8"), ("9", "9"), ("÷", "/"), ("^", "^")],
    [("4", "4"), ("5", "5"), ("6", "6"), ("×", "*"), ("√", "sqrt(")],
    [("1", "1"), ("2", "2"), ("3", "3"), ("−", "-"), ("+", "+")],
    [("0", "0"), (".", "."), ("(", "("), (")", ")"), (",", ",")],
    [("←", "left"), ("→", "right"), ("DEL", "del"), ("RUN", "run"), ("x", "x")],
    [("y", "y"), ("π", "pi"), ("Σ", "sum("), ("∫", "integrate("), ("|x|", "abs(")],
]


def sc(v):
    return int(round(v * S))


def rr(d, box, fill=None, outline=None, width=1):
    # square corners on purpose
    d.rectangle([sc(box[0]), sc(box[1]), sc(box[2]), sc(box[3])], fill=fill, outline=outline, width=sc(width))


def text(d, xy, s, size, fill, anchor="la"):
    f = ImageFont.truetype(str(FONT), sc(size)) if FONT else ImageFont.load_default()
    d.text((sc(xy[0]), sc(xy[1])), s, font=f, fill=fill, anchor=anchor)


def main():
    OUT.mkdir(exist_ok=True)
    im = Image.new("RGBA", (W * S, H * S), (255, 255, 255, 255))
    d = ImageDraw.Draw(im)
    # panel
    rr(d, (0, 0, W - 1, H - 1), fill=(255, 255, 255, 255), outline=(45, 55, 72, 255), width=2)
    # header
    rr(d, (1, 1, W - 2, 26), fill=(237, 242, 247, 255))
    d.line([(sc(1), sc(27)), (sc(W - 2), sc(27))], fill=(160, 174, 192, 255), width=sc(1))
    text(d, (9, 5), "键盘", 11, (45, 55, 72, 255))
    d.line([(sc(281), sc(7)), (sc(291), sc(18))], fill=(160, 60, 60, 255), width=sc(1.4))
    d.line([(sc(291), sc(7)), (sc(281), sc(18))], fill=(160, 60, 60, 255), width=sc(1.4))
    # keys
    for r, row in enumerate(KEYS):
        for c, (label, action) in enumerate(row):
            x = 12 + c * 56
            y = 32 + r * 32
            special = action in ("left", "right", "del", "run")
            fn = action in ("sqrt(", "^", "sum(", "integrate(", "abs(", "pi")
            fill = (235, 246, 255, 255) if special else (255, 255, 255, 255)
            outline = (120, 160, 210, 255) if special else (160, 174, 192, 255)
            rr(d, (x, y, x + 52, y + 28), fill=fill, outline=outline, width=1)
            size = 15 if len(label) == 1 else (11 if len(label) == 2 else 9)
            col = (35, 100, 210, 255) if fn else (45, 55, 72, 255)
            text(d, (x + 26, y + 14), label, size, col, anchor="mm")
    im.save(OUT / "keyboard.png")

    svg = '''<svg xmlns="http://www.w3.org/2000/svg" width="48" height="48" viewBox="0 0 48 48">
<circle cx="24" cy="24" r="22" fill="#2F6FEB"/>
<g fill="#FFFFFF"><rect x="12" y="16" width="6" height="5"/><rect x="21" y="16" width="6" height="5"/><rect x="30" y="16" width="6" height="5"/>
<rect x="12" y="24" width="6" height="5"/><rect x="21" y="24" width="6" height="5"/><rect x="30" y="24" width="6" height="5"/>
<rect x="15" y="32" width="18" height="3"/></g></svg>'''
    (OUT / "button.svg").write_text(svg)
    print("wrote assets/keyboard.png and assets/button.svg")


if __name__ == "__main__":
    main()
