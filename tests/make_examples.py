#!/usr/bin/env python3
import subprocess, json, os, sys
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont
ROOT = Path(__file__).resolve().parent.parent
cases = [
  ('13-matrix-func3', 'transpose([[sin(x),cos(x),tan(x)],[ln(x),exp(x),abs(x)],[x,y,z]])'),
  ('01-matrix-3x3', 'transpose([[a,b,c],[d,e,f],[g,h,i]])'),
  ('11-matrix-frac', 'transpose([[1/2,1/3,1/4],[1/5,1/6,1/7]])'),
  ('07-rect-matrix', 'transpose([[a,b,c],[d,e,f]])'),
  ('03-factor', 'factor(x^2-1)'),
  ('05-det-3x3', 'det([[1,2,3],[4,5,6],[7,8,10]])'),
]
outdir = ROOT / 'examples'; outdir.mkdir(exist_ok=True)
env = dict(os.environ, NODE_PATH=str(ROOT / 'tests' / 'node_modules'))
for name, expr in cases:
    jsonpath = f'/tmp/{name}.json'
    r = subprocess.run(['node', 'tests/dump_term.js', 'symSC.sb3', expr, jsonpath], cwd=ROOT, env=env, capture_output=True, text=True, timeout=120)
    if r.returncode != 0:
        print('DUMP FAIL', name, r.stderr[-500:]); continue
    r = subprocess.run([sys.executable, 'tests/preview_term.py', jsonpath, str(outdir / (name + '.png'))], cwd=ROOT, capture_output=True, text=True)
    if r.returncode != 0:
        print('RENDER FAIL', name, r.stderr[-500:]); continue
    print('OK', name)
# contact sheet 2 columns
imgs = [Image.open(outdir / (n + '.png')) for n, _ in cases if (outdir / (n + '.png')).exists()]
if imgs:
    cols = 2; rows = (len(imgs) + 1) // 2
    W, H = 480, 360; pad = 10; cap = 24
    sheet = Image.new('RGB', (cols * (W + pad) + pad, rows * (H + cap + pad) + pad), '#dddddd')
    d = ImageDraw.Draw(sheet)
    try: font = ImageFont.truetype('/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf', 14)
    except: font = ImageFont.load_default()
    for i, (name, expr) in enumerate(cases):
        p = outdir / (name + '.png')
        if not p.exists(): continue
        r, c = divmod(i, cols)
        x = pad + c * (W + pad); y = pad + r * (H + cap + pad)
        sheet.paste(Image.open(p), (x, y + cap))
        d.text((x + 4, y + 4), name + '  ' + expr, font=font, fill='#222222')
    sheet.save(outdir / '00-contact-sheet.png')
    print('sheet saved')
