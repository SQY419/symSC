#!/usr/bin/env python3
"""Render the CAS terminal from a VM dump using the project's Source Code Pro
glyph SVGs (the same costumes the Scratch printer uses)."""
import json, math as mth, os, re, sys
from pathlib import Path
from PIL import Image, ImageDraw, ImageChops, ImageFont

ROOT = Path(__file__).resolve().parent.parent
GLYPHS = ROOT / 'assets' / 'glyphs'
W, H = 480, 360
SS = 4  # supersampling for glyph rasterization

_glyph_cache = {}
_path_cache = {}
_ttf_cache = {}

# Source Code Pro outline font, when the environment provides one: the same
# pipeline as the docs describe (headless VM -> stamps -> PIL redraw), just with
# the TTF instead of the costume SVGs.  Falls back to the SVGs.
FONT_PATH = Path(os.environ.get(
    'SCP_TTF',
    '/root/projects/prime/primetcc/rt/tools/source_code_pro/SourceCodePro.ttf'))

def ttf_font(size):
    if not FONT_PATH.exists():
        return None
    key = round(size, 1)
    if key not in _ttf_cache:
        _ttf_cache[key] = ImageFont.truetype(str(FONT_PATH), max(6, int(round(size * 0.42))))
    return _ttf_cache[key]

def parse_path(d):
    toks = re.findall(r'[MLQHVCZmlqhvcz]|-?\d*\.?\d+', d)
    i = 0; cmd = None; cur = (0,0); start = (0,0); pts = []; sub = []
    def num():
        nonlocal i
        v = float(toks[i]); i += 1; return v
    while i < len(toks):
        if re.match(r'[A-Za-z]', toks[i]):
            cmd = toks[i]; i += 1
            if cmd in 'Zz':
                if sub: sub.append(start); pts.append(sub); sub = []
                cur = start
            continue
        if cmd in 'Mm':
            x, y = num(), num()
            if cmd == 'm':
                x += cur[0]; y += cur[1]
            if sub: sub.append(start); pts.append(sub); sub = []
            cur = start = (x, y); sub = [cur]
            cmd = 'L' if cmd == 'M' else 'l'
        elif cmd in 'Ll':
            x, y = num(), num()
            if cmd == 'l': x += cur[0]; y += cur[1]
            cur = (x, y); sub.append(cur)
        elif cmd in 'Hh':
            x = num()
            if cmd == 'h': x += cur[0]
            cur = (x, cur[1]); sub.append(cur)
        elif cmd in 'Vv':
            y = num()
            if cmd == 'v': y += cur[1]
            cur = (cur[0], y); sub.append(cur)
        elif cmd in 'Cc':
            x1, y1 = num(), num(); x2, y2 = num(), num(); x, y = num(), num()
            p0 = cur
            if cmd == 'c':
                x1 += p0[0]; y1 += p0[1]; x2 += p0[0]; y2 += p0[1]; x += p0[0]; y += p0[1]
            for k in range(1, 13):
                t = k / 12
                xx = (1-t)**3*p0[0] + 3*(1-t)**2*t*x1 + 3*(1-t)*t*t*x2 + t**3*x
                yy = (1-t)**3*p0[1] + 3*(1-t)**2*t*y1 + 3*(1-t)*t*t*y2 + t**3*y
                sub.append((xx, yy))
            cur = (x, y)
        elif cmd in 'Qq':
            x1, y1, x, y = num(), num(), num(), num()
            p0 = cur
            if cmd == 'q':
                x1 += p0[0]; y1 += p0[1]; x += p0[0]; y += p0[1]
            for k in range(1, 13):
                t = k / 12
                xx = (1-t)**2*p0[0] + 2*(1-t)*t*x1 + t*t*x
                yy = (1-t)**2*p0[1] + 2*(1-t)*t*y1 + t*t*y
                sub.append((xx, yy))
            cur = (x, y)
        else:
            i += 1
    if sub: pts.append(sub)
    return pts

def glyph_img(ch, size, color):
    key = (ch, round(size, 2), color)
    if key in _glyph_cache: return _glyph_cache[key]
    code = ord(ch)
    p = GLYPHS / f'ascii_{code:03d}.svg'
    if not p.exists() or ch == ' ':
        _glyph_cache[key] = None; return None
    if p not in _path_cache:
        s = p.read_text()
        m = re.search(r'<path d="([^"]*)"', s)
        _path_cache[p] = parse_path(m.group(1)) if m else []
    # ASCII glyph SVGs carry a 2x canvas with 2x ink (extra raster resolution),
    # so a unit is half a stage pixel at a given text size.
    scale = (size / 200.0) * SS
    iw, ih = max(1, int(mth.ceil(48.64 * scale))), max(1, int(mth.ceil(90.688 * scale)))
    mask = Image.new('L', (iw, ih), 0)
    # even-odd fill: inner counters (the hole in "d", "o", ...) must stay empty
    for sub in _path_cache[p]:
        pts = [(x*scale, y*scale) for x, y in sub]
        if len(pts) >= 3:
            m2 = Image.new('L', (iw, ih), 0)
            ImageDraw.Draw(m2).polygon(pts, fill=255)
            mask = ImageChops.difference(mask, m2)
    img = Image.new('RGBA', (iw, ih), color + (0,))
    img.putalpha(mask)
    _glyph_cache[key] = (img, 24.32*size/100.0, 45.344*size/100.0)
    return _glyph_cache[key]

_bigop_cache = {}

def svg_stroke_img(name, gh, color):
    """Rasterise an SVG costume: stroked when fill="none", filled otherwise."""
    p = GLYPHS / (name + '.svg')
    src = p.read_text()
    m = re.search(r'viewBox="([-\d.]+)[,\s]+([-\d.]+)[,\s]+([-\d.]+)[,\s]+([-\d.]+)"', src)
    vx, vy, vw, vh = (float(g) for g in m.groups())
    m = re.search(r'translate\(([-\d.]+),([-\d.]+)\)', src)
    tx, ty = (float(m.group(1)), float(m.group(2))) if m else (0.0, 0.0)
    m = re.search(r'scale\(([-\d.]+)(?:\s*,\s*([-\d.]+))?\)', src)
    scx = float(m.group(1)) if m else 1.0
    scy = float(m.group(2)) if (m and m.group(2)) else scx
    m = re.search(r'stroke-width="([-\d.]+)"', src)
    sw = float(m.group(1)) if m else 1.0
    paths = re.findall(r'<path[^>]*d="([^"]*)"', src)
    scale = gh / vh
    iw, ih = max(1, int(round(vw*scale))), max(1, int(round(gh)))
    mask = Image.new('L', (iw, ih), 0); md = ImageDraw.Draw(mask)
    lw = max(1, int(round(sw*scale)))
    stroked = 'fill="none"' in src
    for d in paths:
        for sub in parse_path(d):
            pts = [(((x*scx)+tx-vx)*scale, ((y*scy)+ty-vy)*scale) for x, y in sub]
            if stroked:
                if len(pts) >= 2:
                    md.line(pts, fill=255, width=lw, joint='curve')
            elif len(pts) >= 3:
                m2 = Image.new('L', (iw, ih), 0)
                ImageDraw.Draw(m2).polygon(pts, fill=255)
                mask = ImageChops.difference(mask, m2)
    if not stroked:
        pass
    img = Image.new('RGBA', (iw, ih), color + (0,))
    img.putalpha(mask)
    return img

def glyph_stamp(name, cx, cy, gw, gh, color):
    """Stamp a costume (big operators) centred on (cx, cy) in stage coords."""
    if not (GLYPHS / (name + '.png')).exists():
        key = (name, round(gh), color)
        if key not in _bigop_cache:
            _bigop_cache[key] = svg_stroke_img(name, gh, color)
        img = _bigop_cache[key]
        if img is None:
            return
        ix = int(round(W/2 + cx - img.width/2)); iy = int(round(H/2 - cy - img.height/2))
        base.paste(img, (ix, iy), img)
        return
    p = GLYPHS / (name + '.png')
    if not p.exists():
        return
    key = (name, round(gw), round(gh), color)
    if key not in _bigop_cache:
        im = Image.open(p).convert('RGBA')
        im = im.resize((max(1, int(round(gw))), max(1, int(round(gh)))), Image.LANCZOS)
        tinted = Image.new('RGBA', im.size, color + (0,))
        tinted.putalpha(im.getchannel('A'))
        _bigop_cache[key] = tinted
    img = _bigop_cache[key]
    ix = int(round(W/2 + cx - img.width/2)); iy = int(round(H/2 - cy - img.height/2))
    base.paste(img, (ix, iy), img)

def draw_text(s, x, y, size, color):
    """Mimic printer.print_text: center at (x + size/10 + i*size/5, y-size*.16)."""
    cx = x + size/10.0
    cy = y - size*0.16
    if s == 'cdot':
        r = max(1, size*0.02)
        d.ellipse([W/2+cx-r, H/2-cy-r, W/2+cx+r, H/2-cy+r], fill=color)
        return
    if s in ('pi', 'infty'):
        # stroked symbol costume (48.32x69.344 box stamped at `size` percent)
        img = svg_stroke_img(s, 69.344*size/100.0, color)
        if img is not None:
            cx0 = x + size/10.0
            cy0 = y - size*0.16
            ix = int(round(W/2 + cx0 - img.width/2)); iy = int(round(H/2 - cy0 - img.height/2))
            base.paste(img, (ix, iy), img)
        return
    ttf = ttf_font(size)
    if ttf is not None:
        base_y = cy - size * 0.1176           # glyph box centre -> baseline
        for ch in s:
            if -252 <= cx <= 252 and ch != ' ':
                d.text((W/2+cx, H/2-base_y), ch, font=ttf, fill=color, anchor='ms')
            cx += size/5.0
        return
    for ch in s:
        if cx < -252 or cx > 252:
            cx += size/5.0
            continue
        g = glyph_img(ch, size, color)
        if g:
            img, gw, gh = g
            img2 = img.resize((max(1,int(round(gw))), max(1,int(round(gh)))), Image.LANCZOS)
            px = int(round(cx - gw/2)); py = int(round(cy - gh/2))
            # convert stage coords to image coords
            ix = int(round(W/2 + px)); iy = int(round(H/2 - py))
            # PIL paste needs top-left; the stage py is center, so top = iy - h/2
            base.paste(img2, (ix, iy - img2.height), img2)
        cx += size/5.0

def stage_xy(x, y):
    return W/2 + x, H/2 - y

def line(x1,y1,x2,y2,w,col):
    d.line([stage_xy(x1,y1), stage_xy(x2,y2)], fill=col, width=max(1,int(round(w))))

def fence(x,y,h,dep,dirn,kind,sz,col):
    top=H/2-(y+h); bot=H/2-(y-dep); mid=(top+bot)/2; px=W/2+x; pen=max(1,int(round(sz/110)))
    if kind=='|': d.line([(px,top),(px,bot)],fill=col,width=pen)
    elif kind in '[]':
        tick=sz*0.10; sx=W/2+(x+(tick if kind=='[' else -tick))
        d.line([(px,top),(px,bot)],fill=col,width=pen)
        d.line([(px,top),(sx,top)],fill=col,width=pen)
        d.line([(px,bot),(sx,bot)],fill=col,width=pen)
    elif kind in 'fr':
        tick=sz*0.10; sx=W/2+(x+(tick if kind=='r' else -tick))
        d.line([(px,top),(px,bot)],fill=col,width=pen)
        d.line([(px,top if kind=='r' else bot),(sx,top if kind=='r' else bot)],fill=col,width=pen)
    elif kind in '<>':
        w=sz*0.16
        d.line([(px,top),(W/2+x+dirn*w,mid)],fill=col,width=pen)
        d.line([(W/2+x+dirn*w,mid),(px,bot)],fill=col,width=pen)
    elif kind in '{}':
        w=sz*0.12; pts=[]
        for i in range(9):
            t=i/8; pts.append((W/2+x+dirn*w*mth.sin(mth.pi*t), top+(mid-top)*t))
        for i in range(9):
            t=i/8; pts.append((W/2+x+dirn*w*mth.sin(mth.pi*(1-t)), mid+(bot-mid)*t))
        d.line(pts,fill=col,width=pen)
    else:
        rx=sz*0.13; ry=(bot-top)/2; pts=[]
        for i in range(15):
            a=mth.radians(90-180*i/14); pts.append((W/2+x+dirn*rx*mth.cos(a), mid-ry*mth.sin(a)))
        d.line(pts,fill=col,width=pen)

def draw_cmds(cmds,ox,oy,color):
    i=0
    while i < len(cmds):
        k=cmds[i]
        if k=='Text':
            sz=float(cmds[i+1]); txt=cmds[i+3]; x=ox+float(cmds[i+4]); y=oy+float(cmds[i+5]); i+=9
            draw_text(txt,x-sz/10,y,sz,color)
        elif k=='FracLine':
            sz=float(cmds[i+1]); x=ox+float(cmds[i+3]); y=oy+float(cmds[i+4]); w=float(cmds[i+5]); i+=6
            line(x,y+sz*0.0875,x+w,y+sz*0.0875,sz/120,color)
        elif k=='RootSym':
            sz=float(cmds[i+1]); x=ox+float(cmds[i+3]); y=oy+float(cmds[i+4]); h=float(cmds[i+5]); dep=float(cmds[i+6]); w=float(cmds[i+7]); i+=8
            line(x+sz*.04,y+sz*.08,x+sz*.16,y-dep,sz/120,color); line(x+sz*.16,y-dep,x+sz*.30,y+h+1,sz/120,color); line(x+sz*.30,y+h+1,x+w,y+h+1,sz/120,color)
        elif k=='()':
            sz=float(cmds[i+1]); x=ox+float(cmds[i+3]); y=oy+float(cmds[i+4]); h=float(cmds[i+5]); w=float(cmds[i+6] or 0); dirn=float(cmds[i+7]); fk=cmds[i+8]; dep=float(cmds[i+9]); i+=10
            fence(x,y,h,dep,dirn,fk,sz,color)
        elif isinstance(k,str) and k.startswith('-over'):
            i+=9
        else: i+=1


LINE_COLOR = (0, 71, 255)      # restex pen strokes (#0047ff)

def draw_restex_cmds(cmds,color):
    i=0
    while i < len(cmds):
        k=cmds[i]
        if k=='RESTEX':
            i+=1
        elif k=='T':
            txt=cmds[i+1]; x=float(cmds[i+2]); base=float(cmds[i+3]); sz=float(cmds[i+4]); i+=6
            draw_text(txt,x,base+sz*0.25,sz,color)
        elif k=='L':
            x1=float(cmds[i+1]); y1=float(cmds[i+2]); x2=float(cmds[i+3]); y2=float(cmds[i+4]); w=float(cmds[i+5]); i+=6
            line(x1,y1,x2,y2,w,LINE_COLOR)
        elif k=='G':
            glyph_stamp(cmds[i+1], float(cmds[i+2]), float(cmds[i+3]), float(cmds[i+4]), float(cmds[i+5]), color)
            i+=8
        elif k=='F':
            fx=float(cmds[i+1]); by=float(cmds[i+2]); up=float(cmds[i+3]); dn=float(cmds[i+4]); dirn=float(cmds[i+5]); kind=cmds[i+6]; sz=float(cmds[i+7]); i+=8
            fence(fx,by,up,dn,dirn,kind,sz,LINE_COLOR)
        else:
            i+=1

data=json.load(open(sys.argv[1] if len(sys.argv)>1 else '/tmp/term.json'))
out=sys.argv[2] if len(sys.argv)>2 else str(ROOT/'terminal-preview.png')
base=Image.new('RGB',(W,H),'white'); d=ImageDraw.Draw(base)
raw=data['lines'] or []
# The terminal no longer writes a build/help banner; draw exactly what the VM
# recorded.  (Older versions prepended a fake banner here.)
lines=raw; styles=data['styles']; kinds=data['kinds']; heights=data['heights']; math=data['math']
y=165.0 + float(data.get('scroll') or 0)
ytop=[]
COL={0:(120,120,120),1:(17,17,17),2:(0,0,255),3:(204,34,34)}
for idx,h in enumerate(heights):
    ytop.append(y)
    if y-h <= 180 and y >= -180:
        if kinds[idx]==1:
            # RESTEX command streams already carry absolute y for every line
            # (the driver offsets each formula by its line top), so they are
            # drawn once after this loop; the legacy command format is per-line.
            cmds=data['cmds']
            if not (cmds and cmds[0]=='RESTEX'):
                baseline=y-h+45*0.62
                draw_cmds(cmds, -228, baseline, (31,79,209))
        else:
            tx = -228
            if styles[idx] == 2:
                tx = -len(lines[idx]) * 45 * 0.1
            draw_text(lines[idx],tx,y,45,COL.get(styles[idx],(120,120,120)))
    y-=h
# typeset formulas: the draw list holds every math line at its absolute y
if data.get('cmds') and data['cmds'][0]=='RESTEX':
    draw_restex_cmds(data['cmds'],(0,0,255))
# scrollbars under wide formulas (drawn by the printer with the pen)
for idx, hh in enumerate(heights):
    if kinds[idx] != 1:
        continue
    w = (data.get('width') or [0]*len(heights))[idx]
    if w <= 456:
        continue
    sx = (data.get('scrollx') or [0]*len(heights))[idx]
    bar_y = ytop[idx] - hh + 4
    tw = max(30.0, 456.0*456.0/w)
    tx = -228 + (sx/(w-456.0))*(456.0-tw)
    d.line([(W/2-228, H/2-bar_y), (W/2+228, H/2-bar_y)], fill=(200,200,200), width=2)
    d.line([(W/2+tx, H/2-bar_y), (W/2+tx+tw, H/2-bar_y)], fill=(106,106,106), width=2)

# mask the margins exactly like the app: two white bars over the overflow
d.rectangle([W/2-252, 0, W/2-228, H], fill=(255,255,255))
d.rectangle([W/2+231, 0, W/2+252, H], fill=(255,255,255))
base.save(out)
print('saved',out)
