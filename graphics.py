"""Matrix Cricket Bot - every picture the bot draws, in one file (Pillow).

Sections (search for the banner lines):
  1. LOT CARDS + BANNERS + GIFs      lot_card(...), banner(...), *_gif(...)        (auction)
  2. MATCH SUMMARY POSTER            summary_png(...)                              (tournament / team match)
  3. BATTING / BOWLING LINEUP        batting_png(rows), bowling_png(rows)          (/batting, /bowling)
  4. LEADERBOARD POSTERS             board_png(kind, ...)  purple | orange | mvp   (tournament)
  5. /teams BANNER                   teams_png(a=None, b=None)
  6. LIVE /score PICTURE             score_image_available(), live_score_png(data)
  7. SOLO ARENA PLAYER LIST          make_solo_arena_image(names)
  8. PLAYER OF THE MATCH PICTURE     make_potm_image(name, avatar_bytes)
  9. AUCTION PDF REPORTS             squad_pdf(...), unsold_pdf(...)   (needs reportlab)

Run  `python graphics.py`  to regenerate the banners, GIFs and intro video in ./media (video needs ffmpeg).
Not needed to run the bot itself. Replaces cards.py, match_summary_card.py, lineup_image.py, leaderboard_card.py,
make_media.py, teams_banner.py, score_image.py, score_card.py, solo_arena_image.py,
potm_image.py and reports.py.
"""
import io
import logging
import math
import os
import random
import re
import shutil
import subprocess
import tempfile
import unicodedata
from datetime import datetime, timedelta, timezone
from xml.sax.saxutils import escape
from functools import lru_cache

from PIL import Image, ImageChops, ImageDraw, ImageFilter, ImageFont

HERE = os.path.dirname(os.path.abspath(__file__))
ASSETS = os.path.join(HERE, "assets")   # templates + fonts shipped with the code (optional)
DATA_ASSETS = os.path.join(os.environ.get("DATA_DIR", "."), "assets")   # templates + fonts added with /addpng (kept on the data disk)


def _asset(name):
    """Full path of a template / font: assets/ first, then beside this file (old layout), else the assets/ path."""
    for d in (DATA_ASSETS, ASSETS, HERE):
        p = os.path.join(d, name)
        if os.path.exists(p):
            return p
    return os.path.join(ASSETS, name)


# ============================================================================================
# 1. LOT CARDS, BANNERS, GIFs (was cards.py)
# ============================================================================================
FONT_PATH = os.path.join(HERE, "media", "font.ttf")
C_GOLD, C_WHITE, RED = (255, 196, 46), (255, 255, 255), (214, 40, 57)
GREEN_TOP, GREEN_BOT = (10, 92, 54), (4, 32, 28)


def font(size):
    try:
        return ImageFont.truetype(FONT_PATH, size)
    except OSError:
        return ImageFont.load_default(size)


def gradient(w, h, top=GREEN_TOP, bottom=GREEN_BOT):
    img = Image.new("RGB", (w, h))
    d = ImageDraw.Draw(img)
    for y in range(h):
        t = y / (h - 1)
        d.line([(0, y), (w, y)], fill=tuple(int(top[i] + (bottom[i] - top[i]) * t) for i in range(3)))
    return img


def ball(img, cx, cy, r):
    s = r * 2
    layer = Image.new("RGBA", (s, s), (0, 0, 0, 0))
    d = ImageDraw.Draw(layer)
    d.ellipse((0, 0, s - 1, s - 1), fill=(190, 30, 38, 255))
    d.ellipse((s * 0.18, s * 0.12, s * 0.5, s * 0.4), fill=(225, 80, 85, 255))
    w = max(2, r // 10)
    d.arc((-s * 0.55, -s * 0.2, s * 0.35, s * 1.2), -62, 62, fill=(255, 255, 255, 255), width=w)
    d.arc((s * 0.65, -s * 0.2, s * 1.55, s * 1.2), 118, 242, fill=(255, 255, 255, 255), width=w)
    mask = Image.new("L", (s, s), 0)
    ImageDraw.Draw(mask).ellipse((0, 0, s - 1, s - 1), fill=255)
    layer.putalpha(ImageChops.multiply(layer.getchannel("A"), mask))
    img.paste(layer, (int(cx - r), int(cy - r)), layer)


def stumps(d, x, y, h, color=(240, 230, 200)):
    for i in range(3):
        d.rounded_rectangle((x + i * 14, y, x + i * 14 + 6, y + h), radius=3, fill=color)
    for i in range(2):
        d.rounded_rectangle((x + i * 14 + 5, y - 6, x + i * 14 + 15, y - 1), radius=2, fill=C_GOLD)


def fit_text(d, text, max_w, start, min_size=24):
    size = start
    while size > min_size and d.textlength(text, font=font(size)) > max_w:
        size -= 2
    return font(size)


def centered(d, text, y, w, fnt, fill=C_WHITE, shadow=True):
    x = (w - d.textlength(text, font=fnt)) / 2
    if shadow:
        d.text((x + 3, y + 3), text, font=fnt, fill=(0, 0, 0))
    d.text((x, y), text, font=fnt, fill=fill)


def frame_border(img, color=C_GOLD, pad=10, width=4):
    ImageDraw.Draw(img).rounded_rectangle(
        (pad, pad, img.width - pad, img.height - pad), radius=18, outline=color, width=width)


def to_png(img):
    buf = io.BytesIO()
    img.save(buf, "PNG", optimize=True)
    buf.seek(0)
    buf.name = "card.png"
    return buf


# ---------- live card for each lot (called by the bot) ----------
def lot_card(name, role, base, set_name, lot_no, total, username=""):
    w, h = 800, 450
    img = gradient(w, h)
    d = ImageDraw.Draw(img)
    stumps(d, 40, 330, 90)
    ball(img, 660, 150, 95)
    d.text((40, 34), f"{set_name.upper()}  -  LOT {lot_no}/{total}", font=font(26), fill=C_GOLD)
    nf = fit_text(d, name.upper(), 520, 64)
    d.text((43, 103), name.upper(), font=nf, fill=(0, 0, 0))
    d.text((40, 100), name.upper(), font=nf, fill=C_WHITE)
    pill = role.upper()
    pf = font(28)
    pw = int(d.textlength(pill, font=pf)) + 40
    d.rounded_rectangle((40, 195, 40 + pw, 245), radius=25, fill=RED)
    d.text((60, 202), pill, font=pf, fill=C_WHITE)
    if username:
        d.text((40 + pw + 20, 204), f"@{username}", font=fit_text(d, f"@{username}", 330, 30), fill=(200, 230, 210))
    d.text((40, 290), "BASE PRICE", font=font(24), fill=(190, 220, 200))
    d.text((235, 270), f"{base}", font=font(84), fill=C_GOLD)
    d.text((560, 380), "GOING ONCE...", font=font(26), fill=(190, 220, 200))
    frame_border(img)
    return to_png(img)


# ---------- static banners ----------
def banner(title, subtitle, path, accent=C_GOLD):
    w, h = 800, 450
    img = gradient(w, h)
    d = ImageDraw.Draw(img)
    stumps(d, 70, 300, 100)
    stumps(d, 690, 300, 100)
    ball(img, 400, 110, 70)
    tf = fit_text(d, title, 700, 70)
    centered(d, title, 205, w, tf, accent)
    centered(d, subtitle, 295, w, fit_text(d, subtitle, 640, 30), (200, 230, 210), shadow=False)
    frame_border(img)
    img.save(path, "PNG", optimize=True)


# ---------- animated GIFs ----------
def save_gif(frames, path, ms=70):
    frames[0].save(path, save_all=True, append_images=frames[1:], duration=ms,
                   loop=0, optimize=True, disposal=2)


def confetti_frames(n, w, h, seed):
    rnd = random.Random(seed)
    bits = [(rnd.random() * w, rnd.random() * h, rnd.choice([C_GOLD, RED, C_WHITE, (80, 200, 255)]),
             rnd.randint(4, 9), rnd.uniform(6, 14)) for _ in range(60)]
    return [[(x, (y + f * sp) % h, c, s) for x, y, c, s, sp in bits] for f in range(n)]


def sold_gif(path):
    w, h, n = 480, 270, 16
    conf = confetti_frames(n, w, h, 7)
    frames = []
    for f in range(n):
        img = gradient(w, h, (30, 20, 70), (8, 6, 24))
        d = ImageDraw.Draw(img)
        for x, y, c, s in conf[f]:
            d.rectangle((x, y, x + s, y + s * 0.6), fill=c)
        size = int(86 + 14 * math.sin(f / n * 2 * math.pi * 2))
        centered(d, "SOLD!", h / 2 - size / 1.5, w, font(size), C_GOLD if f % 4 < 2 else C_WHITE)
        centered(d, "GOING, GOING, GONE", h - 52, w, font(20), (200, 200, 230), shadow=False)
        frames.append(img)
    save_gif(frames, path, 70)


def unsold_gif(path):
    w, h, n = 480, 270, 12
    frames = []
    for f in range(n):
        img = gradient(w, h, (60, 64, 72), (22, 24, 30))
        d = ImageDraw.Draw(img)
        dx = int(8 * math.sin(f / n * 2 * math.pi * 3))
        ball(img, 240 + dx, 70, 34)
        tf = font(70)
        x = (w - d.textlength("UNSOLD", font=tf)) / 2 + dx
        d.text((x + 3, 130 + 3), "UNSOLD", font=tf, fill=(0, 0, 0))
        d.text((x, 130), "UNSOLD", font=tf, fill=(220, 90, 90))
        centered(d, "NO TAKERS THIS TIME", h - 48, w, font(20), (170, 175, 190), shadow=False)
        frames.append(img)
    save_gif(frames, path, 80)


def live_gif(path):
    w, h, n = 480, 270, 20
    frames = []
    for f in range(n):
        img = gradient(w, h)
        d = ImageDraw.Draw(img)
        stumps(d, 40, 160, 80)
        stumps(d, 400, 160, 80)
        bx = 90 + (300 * (f / (n - 1)))
        by = 190 - abs(math.sin(f / (n - 1) * math.pi * 2)) * 90
        ball(img, bx, by, 18)
        if f % 10 < 6:
            d.ellipse((40, 30, 66, 56), fill=RED)
        d.text((78, 26), "LIVE", font=font(34), fill=C_WHITE)
        centered(d, "MATRIX AUCTION", 70, w, font(46), C_GOLD)
        centered(d, "BIDS ARE OPEN", 215, w, font(26), (200, 230, 210), shadow=False)
        frames.append(img)
    save_gif(frames, path, 70)


def trophy_gif(path):
    w, h, n = 480, 270, 14
    rnd = random.Random(3)
    sparks = [(rnd.randint(30, w - 30), rnd.randint(20, h - 60), rnd.randint(0, n)) for _ in range(14)]
    frames = []
    for f in range(n):
        img = gradient(w, h, (60, 40, 10), (14, 10, 4))
        d = ImageDraw.Draw(img)
        cx = w // 2
        d.polygon([(cx - 55, 60), (cx + 55, 60), (cx + 40, 135), (cx - 40, 135)], fill=C_GOLD)
        d.arc((cx - 85, 70, cx - 40, 120), 90, 270, fill=C_GOLD, width=8)
        d.arc((cx + 40, 70, cx + 85, 120), 270, 90, fill=C_GOLD, width=8)
        d.rectangle((cx - 9, 135, cx + 9, 170), fill=C_GOLD)
        d.rounded_rectangle((cx - 45, 170, cx + 45, 190), radius=6, fill=(200, 140, 30))
        for x, y, off in sparks:
            r = 2 + int(5 * abs(math.sin((f + off) / n * math.pi)))
            d.line([(x - r, y), (x + r, y)], fill=C_WHITE, width=2)
            d.line([(x, y - r), (x, y + r)], fill=C_WHITE, width=2)
        centered(d, "AUCTION COMPLETE", 205, w, font(34), C_GOLD)
        frames.append(img)
    save_gif(frames, path, 90)


# ============================================================================================
# 2. MATCH SUMMARY POSTER (was match_summary_card.py)
# ============================================================================================
W, H = 1672, 941

WHITE = (240, 244, 255)
GOLD = (255, 222, 40)
LAV = (190, 150, 255)
PURPLE = (120, 60, 230)
BLUE = (60, 120, 255)

_FONT_DIRS = ("", "/usr/share/fonts/truetype/dejavu/", "/usr/share/fonts/truetype/liberation/",
              "/usr/share/fonts/truetype/google-fonts/ofl/roboto/", "/usr/share/fonts/opentype/noto/",
              "/Library/Fonts/", "C:/Windows/Fonts/")
_FONT_CACHE = {}


def available() -> bool:
    try:
        import PIL  # noqa: F401
        return True
    except Exception:
        return False


def _font(size: int, bold: bool = True, italic: bool = False):
    key = (size, bold, italic)
    if key in _FONT_CACHE:
        return _FONT_CACHE[key]
    if bold and italic:
        names = ["DejaVuSans-BoldOblique.ttf", "LiberationSans-BoldItalic.ttf", "arialbi.ttf"]
    elif bold:
        names = ["DejaVuSans-Bold.ttf", "LiberationSans-Bold.ttf", "arialbd.ttf", "Roboto-Bold.ttf"]
    elif italic:
        names = ["DejaVuSans-Oblique.ttf", "LiberationSans-Italic.ttf", "ariali.ttf"]
    else:
        names = ["DejaVuSans.ttf", "LiberationSans-Regular.ttf", "arial.ttf", "Roboto-Regular.ttf"]
    f = None
    for n in names:
        for d in _FONT_DIRS:
            try:
                f = ImageFont.truetype(d + n, size)
                break
            except Exception:
                continue
        if f:
            break
    if f is None:
        try:
            f = ImageFont.load_default(size)
        except TypeError:
            f = ImageFont.load_default()
    _FONT_CACHE[key] = f
    return f


def _clean(text, font) -> str:
    """Drop characters the font cannot draw (emoji, fancy symbols) so no empty boxes show up."""
    out = []
    for ch in str(text or ""):
        if ch.isspace():
            out.append(" ")
            continue
        try:
            if ord(ch) > 0xFFFF or font.getmask(ch).getbbox() is None:
                continue
        except Exception:
            continue
        out.append(ch)
    s = " ".join("".join(out).split())
    return s or "Player"


def _fit(d, text, size, maxw, bold=True, italic=False):
    f = _font(size, bold, italic)
    text = _clean(text, f)
    while d.textlength(text, font=f) > maxw and size > 14:
        size -= 2
        f = _font(size, bold, italic)
    if d.textlength(text, font=f) > maxw:  # still too long: cut and add dots
        while len(text) > 3 and d.textlength(text + "…", font=f) > maxw:
            text = text[:-1]
        text += "…"
    return text, f


def _background() -> Image.Image:
    for p in (os.environ.get("SUMMARY_BG"), os.path.join(HERE, "summary_bg.png")):
        if p and os.path.isfile(p):
            try:
                return Image.open(p).convert("RGB").resize((W, H), Image.LANCZOS)
            except Exception:
                pass
    img = Image.new("RGB", (W, H))
    d = ImageDraw.Draw(img)
    for y in range(H):  # deep navy -> violet
        t = y / H
        d.line([(0, y), (W, y)], fill=(int(4 + 14 * t), int(6 + 4 * t), int(30 + 40 * t)))
    img = img.convert("RGBA")
    glow = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    gd = ImageDraw.Draw(glow)
    for cx, cy, r, col in ((60, 290, 190, (80, 140, 255, 150)), (W - 60, 290, 190, (80, 140, 255, 150)),
                           (W // 2, -40, 520, (110, 60, 255, 110)), (200, H, 380, (90, 40, 220, 120)),
                           (W - 200, H, 380, (60, 90, 255, 110))):
        gd.ellipse([cx - r, cy - r, cx + r, cy + r], fill=col)
    img = Image.alpha_composite(img, glow.filter(ImageFilter.GaussianBlur(90)))
    rays = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    rd = ImageDraw.Draw(rays)
    for sx in (60, W - 60):  # stadium light beams
        for k in range(-3, 4):
            rd.polygon([(sx, 270), (sx + k * 55 - 12, H), (sx + k * 55 + 12, H)], fill=(140, 180, 255, 22))
    img = Image.alpha_composite(img, rays.filter(ImageFilter.GaussianBlur(6)))
    rnd = random.Random(7)  # tiny sparkles
    sp = ImageDraw.Draw(img)
    for _ in range(130):
        x, y, s = rnd.randrange(W), rnd.randrange(H), rnd.choice((1, 1, 2))
        sp.ellipse([x, y, x + s, y + s], fill=(190, 200, 255, rnd.randrange(60, 180)))
    return img.convert("RGB")


def _glow_text(img, xy, text, font, fill, glow=(120, 90, 255), anchor="la", radius=10):
    g = Image.new("RGBA", img.size, (0, 0, 0, 0))
    ImageDraw.Draw(g).text(xy, text, font=font, fill=glow + (255,), anchor=anchor)
    g = g.filter(ImageFilter.GaussianBlur(radius))
    img.alpha_composite(g)
    ImageDraw.Draw(img).text(xy, text, font=font, fill=fill, anchor=anchor)


def _gradient_text(img, xy, text, font, top=(255, 255, 255), bottom=(120, 140, 255), anchor="mm"):
    d0 = ImageDraw.Draw(img)
    bb = d0.textbbox(xy, text, font=font, anchor=anchor)
    w, h = bb[2] - bb[0], bb[3] - bb[1]
    mask = Image.new("L", img.size, 0)
    ImageDraw.Draw(mask).text(xy, text, font=font, fill=255, anchor=anchor)
    grad = Image.new("RGBA", img.size, (0, 0, 0, 0))
    gd = ImageDraw.Draw(grad)
    for y in range(bb[1], bb[3] + 1):
        t = (y - bb[1]) / max(1, h)
        gd.line([(bb[0], y), (bb[2], y)], fill=tuple(int(top[i] + (bottom[i] - top[i]) * t) for i in range(3)) + (255,))
    shadow = Image.new("RGBA", img.size, (0, 0, 0, 0))
    ImageDraw.Draw(shadow).text((xy[0] + 3, xy[1] + 4), text, font=font, fill=(10, 0, 60, 255), anchor=anchor)
    img.alpha_composite(shadow)
    img.paste(grad, (0, 0), mask)


def _panel(img, box, title, over_txt):
    """One team block: slanted title tab, overs pill, two columns."""
    x0, y0, x1, y1 = box
    lay = Image.new("RGBA", img.size, (0, 0, 0, 0))
    ld = ImageDraw.Draw(lay)
    ld.rounded_rectangle(box, 26, fill=(8, 6, 40, 215), outline=(135, 80, 255, 255), width=4)
    ld.rounded_rectangle([x0 + 8, y0 + 8, x1 - 8, y1 - 8], 20, outline=(70, 60, 200, 160), width=2)
    glow = lay.filter(ImageFilter.GaussianBlur(7))
    img.alpha_composite(glow)
    img.alpha_composite(lay)
    d = ImageDraw.Draw(img)
    # title tab (slanted)
    tab = Image.new("RGBA", img.size, (0, 0, 0, 0))
    td = ImageDraw.Draw(tab)
    th = 66
    tw = 560
    td.polygon([(x0 + 4, y0 + 4), (x0 + tw, y0 + 4), (x0 + tw + 40, y0 + th), (x0 + 4, y0 + th)], fill=(55, 30, 170, 255))
    td.line([(x0 + tw + 40, y0 + th), (x1 - 640, y0 + th)], fill=(150, 130, 255, 255), width=3)
    img.alpha_composite(tab)
    d = ImageDraw.Draw(img)
    txt, f = _fit(d, title.upper(), 50, tw - 50, True, True)
    d.text((x0 + 26, y0 + 36), txt, font=f, fill=WHITE, anchor="lm")
    # overs
    d.text((x1 - 330, y0 + 36), "OVERS :", font=_font(40, True, True), fill=(205, 200, 255), anchor="rm")
    pill = (x1 - 310, y0 + 8, x1 - 20, y0 + 64)
    d.rounded_rectangle(pill, 18, fill=(30, 12, 90), outline=(150, 100, 255), width=3)
    t, f = _fit(d, over_txt, 38, pill[2] - pill[0] - 20, True, True)
    d.text(((pill[0] + pill[2]) // 2, (pill[1] + pill[3]) // 2), t, font=f, fill=GOLD, anchor="mm")
    d.line([((x0 + x1) // 2, y0 + th + 8), ((x0 + x1) // 2, y1 - 10)], fill=(110, 80, 230), width=3)


def _rows(img, box, bat, bowl):
    x0, y0, x1, y1 = box
    d = ImageDraw.Draw(img)
    mid = (x0 + x1) // 2
    top = y0 + 80
    rh = 46
    for col, rows, left in ((0, bat, True), (1, bowl, False)):
        cx0 = x0 + 26 if col == 0 else mid + 26
        cx1 = mid - 26 if col == 0 else x1 - 26
        for i in range(3):
            y = top + i * rh
            d.rectangle([cx0 - 10, y, cx1 + 10, y + rh - 4], fill=(2, 2, 22, 170) if i % 2 == 0 else (12, 8, 52, 170))
            d.line([(cx0 - 10, y + rh - 2), (cx1 + 10, y + rh - 2)], fill=(60, 50, 150), width=1)
            if i >= len(rows):
                continue
            nm, a, b = rows[i]
            if left:
                val = f"{a} ({b})"
            else:
                val = f"{a} - {b}"
            vf = _font(36, True)
            vw = d.textlength(val, font=vf)
            t, f = _fit(d, nm, 36, (cx1 - cx0) - vw - 30, True)
            d.text((cx0, y + rh // 2 - 2), t, font=f, fill=WHITE, anchor="lm")
            d.text((cx1, y + rh // 2 - 2), val, font=vf, fill=WHITE, anchor="rm")


def _top_bat(bat):
    rows = [(n, r, b) for n, r, b in bat if b > 0 or r > 0]
    return sorted(rows, key=lambda x: (-x[1], x[2]))[:3]


def _top_bowl(bowl):
    rows = [(n, w, r) for n, w, r in bowl if w > 0]
    return sorted(rows, key=lambda x: (-x[1], x[2]))[:3]


def _overs(balls):
    return f"{balls // 6}.{balls % 6}"


def _summary_png_generated(tour_name: str, match_no, teams: list, result: str, motm: str) -> bytes:
    img = _background().convert("RGBA")
    d = ImageDraw.Draw(img)

    # ---- title block
    crown_y = 52
    for cx, cy, s in ((W // 2 - 380, crown_y, 1.0), (W - 150, 62, 0.9)):
        pts = [(-34, 22), (-34, -10), (-18, 8), (0, -22), (18, 8), (34, -10), (34, 22)]
        d.polygon([(cx + x * s * 1.1, cy + y * s * 1.1) for x, y in pts], fill=(236, 190, 70), outline=(255, 235, 150))
        d.rectangle([cx - 34 * s * 1.1, cy + 24 * s, cx + 34 * s * 1.1, cy + 34 * s], fill=(210, 160, 50))
    _gradient_text(img, (W // 2 + 10, 88), "MATRIX", _font(138, True, True), (255, 255, 255), (110, 130, 255))
    _gradient_text(img, (W // 2 + 10, 190), "CRICKET BOT", _font(98, True, True), (255, 255, 255), (130, 120, 255))
    d = ImageDraw.Draw(img)
    tn, tf = _fit(d, f"TOURNAMENT : {tour_name}".upper(), 34, 860, True, True)
    _glow_text(img, (W // 2, 250), tn, tf, (215, 170, 255), (140, 60, 255), "mm", 6)
    d = ImageDraw.Draw(img)
    d.line([(W // 2 - 400, 292), (W // 2 - 190, 292)], fill=(150, 90, 255), width=3)
    d.line([(W // 2 + 190, 292), (W // 2 + 400, 292)], fill=(150, 90, 255), width=3)
    d.text((W // 2, 292), f"MATCH NO : #{match_no}", font=_font(34, True, True), fill=WHITE, anchor="mm")

    # MCL badge (top right)
    d.text((W - 150, 156), "MCL", font=_font(88, True, True), fill=WHITE, anchor="mm")
    d.text((W - 150, 214), "MATRIX CHAMPIONS LEAGUE", font=_font(15, True, True), fill=GOLD, anchor="mm")

    # ---- team panels
    boxes = [(120, 318, W - 118, 540), (120, 554, W - 118, 776)]
    for box, tm in zip(boxes, teams[:2]):
        over_txt = f"{tm['score']}/{tm['wkts']} ({_overs(tm['balls'])})"
        _panel(img, box, tm["name"], over_txt)
        _rows(img, box, _top_bat(tm.get("bat", [])), _top_bowl(tm.get("bowl", [])))
    d = ImageDraw.Draw(img)

    # ---- result strip
    rt, rf = _fit(d, result, 46, 880, True, False)
    for sx, dirn in ((W // 2 - 470, -1), (W // 2 + 470, 1)):
        for k in range(4):
            x = sx + dirn * k * 30
            d.polygon([(x, 800), (x + 18, 800), (x + 6, 824), (x - 12, 824)], fill=(150, 70, 255))
    _glow_text(img, (W // 2, 812), rt, rf, GOLD, (255, 200, 0), "mm", 5)
    d = ImageDraw.Draw(img)

    # ---- MOTM bar
    bar = (330, 850, 1190, 926)
    lay = Image.new("RGBA", img.size, (0, 0, 0, 0))
    ImageDraw.Draw(lay).rounded_rectangle(bar, 22, fill=(8, 6, 40, 230), outline=(140, 90, 255, 255), width=4)
    img.alpha_composite(lay.filter(ImageFilter.GaussianBlur(5)))
    img.alpha_composite(lay)
    d = ImageDraw.Draw(img)
    d.text((bar[0] + 40, 888), "MOTM :", font=_font(54, True, True), fill=(225, 225, 245), anchor="lm")
    mw = d.textlength("MOTM :", font=_font(54, True, True))
    t, f = _fit(d, motm or "-", 56, bar[2] - bar[0] - mw - 100, True)
    d.text((bar[0] + 60 + mw, 888), t, font=f, fill=WHITE, anchor="lm")

    # corner brand tags
    d.text((150, 888), "MCL", font=_font(70, True, True), fill=(90, 150, 255), anchor="mm")
    d.rounded_rectangle([1230, 856, 1630, 920], 18, fill=(8, 6, 40, 230), outline=(140, 90, 255), width=3)
    d.text((1430, 888), "Matrix Cricket Bot", font=_font(30, True, True), fill=LAV, anchor="mm")

    out = io.BytesIO()
    img.convert("RGB").save(out, format="PNG", optimize=True)
    return out.getvalue()



# ---------------------------------------------------------------------------------------------
# Exact-look version: draws the live text on top of  summary_template.png  (your reference
# picture with its text removed). Falls back to the generated look when the template is missing.
# ---------------------------------------------------------------------------------------------
_FONTS = os.path.join(HERE, "fonts")


def _find_font(name):
    """The font file inside the fonts/ folder, or (when it was uploaded without a folder) next to this file."""
    for p in (os.path.join(DATA_ASSETS, name), os.path.join(ASSETS, name), os.path.join(_FONTS, name), os.path.join(HERE, name)):
        if os.path.isfile(p):
            return p
    return os.path.join(_FONTS, name)


def _sans(size, weight=700):
    key = ("sans", size, weight)
    if key in _FONT_CACHE:
        return _FONT_CACHE[key]
    try:
        f = ImageFont.truetype(_find_font("OpenSans.ttf"), size)
        f.set_variation_by_axes([weight, 100])
    except Exception:
        f = _font(size, True)
    _FONT_CACHE[key] = f
    return f


def _narrow(size):
    key = ("narrow", size)
    if key in _FONT_CACHE:
        return _FONT_CACHE[key]
    f = None
    for p in (_find_font("LiberationSansNarrow-BoldItalic.ttf"),
              "/usr/share/fonts/truetype/liberation/LiberationSansNarrow-BoldItalic.ttf"):
        try:
            f = ImageFont.truetype(p, size)
            break
        except Exception:
            continue
    if f is None:
        f = _font(size, True, True)
    _FONT_CACHE[key] = f
    return f


def _fit2(d, text, maker, size, maxw, min_size=16):
    f = maker(size)
    text = _clean(text, f)
    while d.textlength(text, font=f) > maxw and size > min_size:
        size -= 2
        f = maker(size)
    while len(text) > 3 and d.textlength(text, font=f) > maxw:
        text = text[:-1]
    return text, f


def _slanted(img, xy, text, font, fill, anchor="lm", shear=0.2, shadow=None, grad=None):
    """Draw text with an italic slant (shear), optional drop shadow and top->bottom gradient."""
    d0 = ImageDraw.Draw(img)
    bb = d0.textbbox((0, 0), text, font=font, anchor="lt")
    w, h = bb[2] + 30, bb[3] + 20
    lay = Image.new("L", (w, h), 0)
    ImageDraw.Draw(lay).text((10, 6), text, font=font, fill=255, anchor="lt")
    if shear:
        lay = lay.transform(lay.size, Image.AFFINE, (1, shear, -shear * h * 0.5, 0, 1, 0), Image.BICUBIC)
    tw, th = bb[2] - bb[0], bb[3] - bb[1]
    x, y = xy
    ax = {"l": 0, "m": 0.5, "r": 1}[anchor[0]]
    ay = {"t": 0, "m": 0.5, "b": 1}[anchor[1]]
    px, py = int(x - 10 - ax * tw), int(y - 6 - ay * th - bb[1] * 0)
    if shadow:
        sh = Image.new("RGBA", (w, h), shadow + (255,))
        a = lay.filter(ImageFilter.GaussianBlur(2.2))
        img.paste(sh, (px + 3, py + 4), a)
    if grad:
        g = Image.new("RGBA", (w, h))
        gd = ImageDraw.Draw(g)
        for yy in range(h):
            t = yy / max(1, h - 1)
            gd.line([(0, yy), (w, yy)], fill=tuple(int(grad[0][i] + (grad[1][i] - grad[0][i]) * t) for i in range(3)) + (255,))
        img.paste(g, (px, py), lay)
    else:
        img.paste(Image.new("RGBA", (w, h), tuple(fill) + (255,)), (px, py), lay)


def _summary_png_template(tour_name, match_no, teams, result, motm, label="TOUR NAME", sub=None) -> bytes:
    img = Image.open(_asset("summary_template.png")).convert("RGBA")
    if img.size != (W, H):
        img = img.resize((W, H), Image.LANCZOS)
    d = ImageDraw.Draw(img)
    CYAN = (38, 214, 255)

    # one line under the logo:  TOUR NAME : xxx  •  MATCH NO : #n     (dark text with a light edge, readable on the sky)
    NAVY, MID = (8, 24, 88), (20, 78, 205)
    line2 = f"MATCH NO : #{match_no}" if match_no is not None else (sub or "")
    parts = [(f"{label} : ", MID), (_clean(str(tour_name).upper(), _narrow(30)), NAVY)]
    if line2:
        parts += [("   \u2022   ", MID), (_clean(line2.upper(), _narrow(30)), NAVY)]
    size = 36
    while size > 20 and sum(d.textlength(t, font=_narrow(size)) for t, _ in parts) > 800:
        size -= 2
    tf = _narrow(size)
    x = 836 - sum(d.textlength(t, font=tf) for t, _ in parts) / 2
    for t, col in parts:
        d.text((x, 259), t, font=tf, fill=col, anchor="lm", stroke_width=3, stroke_fill=(235, 246, 255))
        x += d.textlength(t, font=tf)

    # per block geometry (measured on the new 1672x941 template):
    # team name x/y/maxw, overs-value centre, row y, name x, runs right edge, balls left, bowler name x, bowler value right edge
    geo = (
        dict(nx=215, ny=312, nw=430, px=1460, py=315, rows=(380, 426, 469), lx=190, rr=715, bl=730, rx=875, rv=1535),
        dict(nx=165, ny=563, nw=520, px=1460, py=566, rows=(625, 671, 715), lx=150, rr=715, bl=730, rx=875, rv=1535),
    )
    for tm, gm in zip(teams[:2], geo):
        nm, nf = _fit2(d, tm["name"].upper(), _narrow, 60, gm["nw"], 26)
        _slanted(img, (gm["nx"], gm["ny"]), nm, nf, WHITE, "lm", 0.0, (0, 10, 50),
                 grad=((255, 255, 255), (150, 190, 255)))
        ov = f"{tm['score']}-{tm['wkts']} ({_overs(tm['balls'])})"
        ot, of = _fit2(d, ov, lambda s: _sans(s, 800), 42, 205, 22)
        d.text((gm["px"], gm["py"]), ot, font=of, fill=WHITE, anchor="mm", stroke_width=1, stroke_fill=WHITE)
        bat, bowl = _top_bat(tm.get("bat", [])), _top_bowl(tm.get("bowl", []))
        vf = _sans(34, 800)
        for i in range(3):
            y = gm["rows"][i]
            if i < len(bat):
                n, r, b = bat[i]
                nt, nf2 = _fit2(d, n, lambda s: _sans(s, 800), 34, gm["rr"] - 70 - gm["lx"], 18)
                d.text((gm["lx"], y), nt, font=nf2, fill=WHITE, anchor="lm", stroke_width=1, stroke_fill=WHITE)
                d.text((gm["rr"], y), str(r), font=vf, fill=CYAN, anchor="rm", stroke_width=1, stroke_fill=CYAN)
                d.text((gm["bl"], y), f"({b})", font=vf, fill=WHITE, anchor="lm", stroke_width=1, stroke_fill=WHITE)
            if i < len(bowl):
                n, w_, r = bowl[i]
                val = f"{w_} - {r}"
                nt, nf2 = _fit2(d, n, lambda s: _sans(s, 800), 34, gm["rv"] - gm["rx"] - d.textlength(val, font=vf) - 30, 18)
                d.text((gm["rx"], y), nt, font=nf2, fill=WHITE, anchor="lm", stroke_width=1, stroke_fill=WHITE)
                d.text((gm["rv"], y), val, font=vf, fill=WHITE, anchor="rm", stroke_width=1, stroke_fill=WHITE)

    rt, rf = _fit2(d, result, lambda s: _sans(s, 800), 40, 600, 22)
    _slanted(img, (845, 786), rt, rf, WHITE, "mm", 0.2, (0, 0, 40))
    mt, mf = _fit2(d, motm or "-", lambda s: _sans(s, 800), 50, 450, 24)
    _slanted(img, (715, 871), mt, mf, WHITE, "lm", 0.2, (0, 0, 40))

    out = io.BytesIO()
    img.convert("RGB").save(out, format="PNG", optimize=True)
    return out.getvalue()


def summary_png(tour_name: str, match_no, teams: list, result: str, motm: str,
                label: str = "TOUR NAME", sub: str = None) -> bytes:
    """match_no None -> the second title line shows `sub` instead (used for plain Team matches)."""
    if os.path.isfile(_asset("summary_template.png")):
        try:
            return _summary_png_template(tour_name, match_no, teams, result, motm, label, sub)
        except Exception:
            import logging
            logging.getLogger("cricket").exception("template summary failed, using the generated look")
    return _summary_png_generated(tour_name, match_no if match_no is not None else "-", teams, result, motm)


# ============================================================================================
# 3. BATTING / BOWLING LINEUP PICTURES (was lineup_image.py)
# ============================================================================================
_HERE = os.path.dirname(os.path.abspath(__file__))
_LU_FONTS = [
    "Roboto-Bold.ttf", "Roboto-Medium.ttf",
    "/usr/share/fonts/truetype/google-fonts/ofl/roboto/Roboto[wdth,wght].ttf",
    "/usr/share/fonts/truetype/roboto/Roboto-Bold.ttf",
    "/usr/share/fonts/truetype/google-fonts/ofl/montserrat/Montserrat[wght].ttf",
    "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
    "/usr/share/fonts/dejavu/DejaVuSans-Bold.ttf",
    "arialbd.ttf", "Arial Bold.ttf", "DejaVuSans-Bold.ttf",
]

# Panel geometry on the 1672x941 templates: y of row 1 / row 11 centres, the name's left edge, the stat spot.
_GEO = {
    "bat": dict(y1=283, y11=750, name_x=1238, name_w=260, stat_cx=1553, wipe_name=(1228, 1520), wipe_stat=(1520, 1600)),
    "bowl": dict(y1=268, y11=732, name_x=1213, name_w=275, stat_cx=1557, wipe_name=(1203, 1500), wipe_stat=(1512, 1604)),
}
_ROW_HALF = 16  # rows are wiped / drawn within centre +- this many pixels (the glow lines between rows stay)
_ROW_BAND = {"bat": (1108, 1598, 1215, 1525), "bowl": (1098, 1612, 1198, 1499)}  # x0, x1 + clean columns to blend from  # whole row, number badge included (unused rows)


def _path(name):
    for d in (DATA_ASSETS, ASSETS, _HERE, os.path.dirname(_HERE), os.getcwd()):
        p = os.path.join(d, name)
        if os.path.exists(p):
            return p
    return None


@lru_cache(maxsize=64)
def _lu_font(size):
    for f in _LU_FONTS:
        p = f if os.path.isabs(f) else (_path(f) or f)
        try:
            ft = ImageFont.truetype(p, size)
            try:  # variable font (Roboto[wdth,wght]): bold weight, normal width, whatever the axis order is
                want = {b"weight": 700, b"width": 100}
                ft.set_variation_by_axes([want.get(a["name"].lower(), a["default"]) for a in ft.get_variation_axes()])
            except Exception:
                pass  # a plain static font: nothing to set
            return ft
        except Exception:
            continue
    return ImageFont.load_default()


def _lu_clean(name, fallback):
    out = []
    for ch in str(name):
        o = ord(ch)
        if o >= 0x2190 or unicodedata.category(ch) in ("Cc", "Cf", "Cs", "Co", "Cn") or 0xFE00 <= o <= 0xFE0F:
            continue  # emoji / symbols the font can't draw would show up as empty boxes
        out.append(ch)
    s = " ".join("".join(out).split())
    return s or fallback


def _wipe(im, x0, x1, y0, y1, sl=None, sr=None):
    """Erase a box by blending one pixel column into another, row by row (default: the columns just outside it)."""
    w, h = x1 - x0, y1 - y0
    sl = x0 - 3 if sl is None else sl
    sr = x1 + 2 if sr is None else sr
    left = im.crop((sl, y0, sl + 1, y1)).resize((w, h))
    right = im.crop((sr, y0, sr + 1, y1)).resize((w, h))
    ramp = Image.linear_gradient("L").rotate(90, expand=True).transpose(Image.FLIP_LEFT_RIGHT).resize((w, h))
    im.paste(Image.composite(right, left, ramp), (x0, y0))


def _lu_fit(draw, text, max_w, start, lo=22):
    size = start
    while size > lo:
        f = _lu_font(size)
        if f.getlength(text) <= max_w:
            return f, text
        size -= 1
    f = _lu_font(lo)
    while len(text) > 2 and f.getlength(text + "…") > max_w:
        text = text[:-1]
    return f, text.rstrip() + "…"


def _lu_text(im, xy, text, font, anchor="lm"):
    """White text with a soft dark shadow. The shadow is blurred on a small crop only (not the whole 1672x941 picture)."""
    x0, y0, x1, y1 = font.getbbox(text, anchor=anchor)
    pad = 8
    bx, by = int(xy[0] + x0) - pad, int(xy[1] + y0) - pad
    w, h = int(x1 - x0) + 2 * pad, int(y1 - y0) + 2 * pad
    m = Image.new("L", (w, h), 0)
    ImageDraw.Draw(m).text((xy[0] - bx + 2, xy[1] - by + 2), text, font=font, fill=210, anchor=anchor)
    m = m.filter(ImageFilter.GaussianBlur(1.6))
    im.paste(Image.new("RGB", (w, h), (0, 8, 30)), (bx, by), m)
    ImageDraw.Draw(im).text(xy, text, font=font, fill=(255, 255, 255), anchor=anchor)


_LU_ICONS = {}


def _icon(im, cx, cy, ok):
    """Green tick / red cross badge. Drawn once (4x, scaled down, with its glow) and then just pasted."""
    ic = _LU_ICONS.get(ok)
    if ic is None:
        S, R = 4, 19
        big = Image.new("RGBA", (R * 2 * S + 8 * S, R * 2 * S + 8 * S), (0, 0, 0, 0))
        d = ImageDraw.Draw(big)
        c = big.size[0] // 2
        top, bot = ((72, 214, 74), (20, 140, 40)) if ok else ((236, 52, 52), (150, 12, 18))
        for i in range(R * S, 0, -1):
            t = i / (R * S)
            col = tuple(int(bot[k] * t + top[k] * (1 - t)) for k in range(3)) + (255,)
            d.ellipse((c - i, c - i, c + i, c + i), fill=col)
        d.ellipse((c - R * S, c - R * S, c + R * S, c + R * S), outline=(255, 255, 255, 235), width=2 * S // 1)
        k = R * S
        if ok:
            d.line([(c - .42 * k, c + .02 * k), (c - .12 * k, c + .34 * k), (c + .48 * k, c - .32 * k)],
                   fill=(255, 255, 255, 255), width=int(.22 * k), joint="curve")
        else:
            d.line([(c - .33 * k, c - .33 * k), (c + .33 * k, c + .33 * k)], fill=(255, 255, 255, 255), width=int(.2 * k))
            d.line([(c - .33 * k, c + .33 * k), (c + .33 * k, c - .33 * k)], fill=(255, 255, 255, 255), width=int(.2 * k))
        small = big.resize((big.size[0] // S, big.size[1] // S), Image.LANCZOS)
        pad = 12
        tile = Image.new("RGBA", (small.size[0] + 2 * pad, small.size[1] + 2 * pad), (0, 0, 0, 0))
        tile.alpha_composite(small, (pad, pad))
        glow = tile.filter(ImageFilter.GaussianBlur(4))
        glow.alpha_composite(small, (pad, pad))
        ic = _LU_ICONS[ok] = (glow, pad)
    tile, pad = ic
    im.paste(tile, (cx - tile.size[0] // 2, cy - tile.size[1] // 2), tile)


_LU_TEMPLATES = {}   # template file -> decoded picture (read from disk once, copied for every render)
_LU_DONE = {}        # (kind, rows) -> finished JPEG bytes, so the same lineup is instant the second time


def _lu_template(p):
    key = (p, os.path.getmtime(p))
    if key not in _LU_TEMPLATES:
        _LU_TEMPLATES.clear()
        _LU_TEMPLATES[key] = Image.open(p).convert("RGB")
    return _LU_TEMPLATES[key].copy()


def _render(kind, rows, template):
    p = _path(template)
    if p is None:
        logging.getLogger("cricket").warning("lineup picture: %s not found next to bot.py", template)
        return None
    done_key = (kind, tuple(tuple(r) for r in rows[:11]), os.path.getmtime(p))
    if done_key in _LU_DONE:
        return _LU_DONE[done_key]
    g = _GEO[kind]
    im = _lu_template(p)
    d = ImageDraw.Draw(im)
    pitch = (g["y11"] - g["y1"]) / 10.0
    band = _ROW_BAND[kind]
    for i in range(11):
        cy = int(round(g["y1"] + pitch * i))
        y0, y1 = cy - _ROW_HALF, cy + _ROW_HALF
        if i >= len(rows):  # unused slot: badge, name, stat and the lines around them all gone
            _wipe(im, band[0], band[1], cy - 21, cy + 21, band[2], band[3])
            continue
        _wipe(im, g["wipe_name"][0], g["wipe_name"][1], y0, y1)
        _wipe(im, g["wipe_stat"][0], g["wipe_stat"][1], y0, y1)
    for i, row in enumerate(rows[:11]):
        cy = int(round(g["y1"] + pitch * i))
        name = _lu_clean(row[0], f"Player {i + 1}")
        f, name = _lu_fit(d, name, g["name_w"], 30)
        _lu_text(im, (g["name_x"], cy), name, f)
        if kind == "bat":
            _icon(im, g["stat_cx"], cy, ok=not row[1])
        else:
            st = f"{row[1]}/{row[2]}"
            f2, st = _lu_fit(d, st, 78, 29, lo=17)
            _lu_text(im, (g["stat_cx"], cy), st, f2, anchor="mm")
    out = io.BytesIO()
    im.save(out, "JPEG", quality=90)
    data = out.getvalue()
    if len(_LU_DONE) > 40:
        _LU_DONE.clear()
    _LU_DONE[done_key] = data
    return data


def batting_png(rows):
    """rows: [(name, is_out), ...] up to 11."""
    return _render("bat", rows, "batting_lineup.png")


def bowling_png(rows):
    """rows: [(name, wickets, runs_conceded), ...] up to 11."""
    return _render("bowl", rows, "bowling_lineup.png")


# ============================================================================================
# 4. LEADERBOARD POSTERS (was leaderboard_card.py)
# ============================================================================================
LB_WHITE = (255, 255, 255)
YELLOW = (255, 226, 40)
CYAN = (90, 228, 255)
LB_GOLD = ((255, 244, 130), (255, 168, 0))
LILAC = ((255, 255, 255), (196, 170, 255))
SILVER = ((255, 255, 255), (150, 165, 215))

# cy = vertical centre of each of the 10 rows (measured on the templates)
G = {
    "purple": dict(
        sub="Most wickets", dot=(200, 110, 255), cols=(567, 692, 817), big=950, bigfill=LILAC,
        tcx=340, tmax=520, tsize=74, ty=361, sy=410, nx=182, nmax=305,
        cy=[560, 650, 740, 828, 911, 994, 1076, 1159, 1239, 1316]),
    "orange": dict(
        sub="Most runs", dot=(40, 214, 255), cols=(545, 670, 793), big=930, bigfill=LB_GOLD,
        tcx=335, tmax=500, tsize=70, ty=343, sy=391, nx=168, nmax=305,
        cy=[548, 638, 728, 816, 904, 990, 1078, 1163, 1247, 1332]),
    "mvp": dict(
        nx=200, nmax=490, pts=855, ptsmax=240,
        cy=[522, 613, 703, 790, 880, 967, 1056, 1143, 1230, 1319]),
}


# ------------------------------------------------------------------ helpers ----
def _bold(size):
    try:
        return _sans(size, 800)
    except Exception:
        pass
    for f in ("/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
              "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"):
        if os.path.exists(f):
            return ImageFont.truetype(f, size)
    return ImageFont.load_default()


def _lb_fit(d, text, size, maxw, minsize=16):
    """Shrink font until text fits maxw; as a last resort cut it with an ellipsis."""
    text = str(text)
    while size > minsize and d.textlength(text, font=_bold(size)) > maxw:
        size -= 1
    f = _bold(size)
    if d.textlength(text, font=f) > maxw:
        t = text
        while len(t) > 1 and d.textlength(t + "\u2026", font=f) > maxw:
            t = t[:-1]
        text = t.rstrip() + "\u2026"
    return text, f


def _slant(img, x, y, text, size, fill=LB_WHITE, anchor="lm", k=0.2, grad=None, shadow=(10, 0, 50), bold=2):
    """Italic-style (sheared) heavy text with optional vertical gradient and drop shadow."""
    import numpy as np
    f = _bold(size)
    tw = ImageDraw.Draw(img).textlength(text, font=f)
    pad = 12
    H = int(size * 2.2)
    W = int(tw + 2 * pad + k * H + 8)
    mask = Image.new("L", (W, H), 0)
    ImageDraw.Draw(mask).text((pad, H // 2), text, font=f, fill=255, anchor="lm", stroke_width=bold)
    mask = mask.transform((W, H), Image.AFFINE, (1, k, -k * H / 2, 0, 1, 0), Image.BICUBIC)
    left = x - pad - (tw / 2 if anchor == "mm" else 0)
    top = y - H / 2
    pos = (int(round(left)), int(round(top)))
    if shadow:
        sh = Image.new("RGBA", (W, H), shadow + (0,))
        sh.putalpha(mask.point(lambda v: int(v * 0.85)))
        img.alpha_composite(sh, (pos[0] + 2, pos[1] + 3))
    if grad:
        t0, t1 = H / 2 - size * 0.42, H / 2 + size * 0.42
        ramp = np.clip((np.arange(H) - t0) / (t1 - t0), 0, 1)[:, None, None]
        c0, c1 = np.array(grad[0], float), np.array(grad[1], float)
        arr = (c0 + (c1 - c0) * ramp) * np.ones((1, W, 1))
        col = Image.fromarray(arr.astype("uint8"), "RGB").convert("RGBA")
    else:
        col = Image.new("RGBA", (W, H), tuple(fill) + (255,))
    col.putalpha(mask)
    img.alpha_composite(col, pos)


def _lb_text(d, xy, text, font, fill, anchor="lm", bold=1):
    d.text(xy, text, font=font, fill=fill, anchor=anchor, stroke_width=bold, stroke_fill=fill)


def _save(img):
    out = io.BytesIO()
    img.convert("RGB").save(out, format="PNG", optimize=True)
    return out.getvalue()


# ------------------------------------------------------------------ boards ----
def _cap_png(kind, tour_name, after_match, rows):
    g = G[kind]
    img = Image.open(_asset(f"board_{kind}.png")).convert("RGBA")
    d = ImageDraw.Draw(img)

    # tournament name in the black banner (silver, bold italic)
    tt, tf = _lb_fit(d, str(tour_name).upper(), g["tsize"], g["tmax"], 28)
    _slant(img, g["tcx"], g["ty"], tt, tf.size, anchor="mm", grad=SILVER)

    # "Most wickets  •  after match 10"
    d = ImageDraw.Draw(img)
    f = _bold(31)
    a, b = g["sub"], f"after match {after_match}"
    gap = 30
    wa, wb = d.textlength(a, font=f), d.textlength(b, font=f)
    x = g["tcx"] - (wa + wb + 2 * gap) / 2
    _slant(img, x, g["sy"], a, 31, LB_WHITE, "lm", 0.2, None, (0, 0, 30), 1)
    x += wa + gap
    d = ImageDraw.Draw(img)
    d.ellipse([x - 5, g["sy"] - 5, x + 5, g["sy"] + 5], fill=g["dot"])
    _slant(img, x + gap, g["sy"], b, 31, LB_WHITE, "lm", 0.2, None, (0, 0, 30), 1)

    vf = _bold(38)
    for i, r in enumerate(rows[:10]):
        cy = g["cy"][i]
        d = ImageDraw.Draw(img)
        nt, nf = _lb_fit(d, r["name"], 37, g["nmax"], 18)
        _lb_text(d, (g["nx"], cy - 17), nt, nf, LB_WHITE)
        tt2, tf2 = _lb_fit(d, r.get("team", ""), 25, g["nmax"], 14)
        _lb_text(d, (g["nx"], cy + 19), tt2, tf2, YELLOW)
        for cx, val in zip(g["cols"], r["v"][:3]):
            _lb_text(d, (cx, cy + 1), str(val), vf, LB_WHITE, "mm")
        big = str(r["v"][3])
        _slant(img, g["big"], cy + 1, big, 62 if len(big) < 4 else 50, anchor="mm", grad=g["bigfill"], shadow=(20, 0, 60))
    return _save(img)


def _mvp_png(rows):
    g = G["mvp"]
    img = Image.open(_asset("board_mvp.png")).convert("RGBA")
    for i, r in enumerate(rows[:10]):
        cy, v = g["cy"][i], r["v"]
        d = ImageDraw.Draw(img)
        nt, nf = _lb_fit(d, r["name"], 40, g["nmax"], 20)
        _lb_text(d, (g["nx"], cy - 17), nt, nf, LB_WHITE)
        # team (yellow)  +  runs / wickets / POM (cyan) on the second line
        team = r.get("team", "")
        stats = f"{v[0]} R  \u2022  {v[1]} W  \u2022  {v[2]} POM"
        sf = _bold(25)
        full = (team + "   |   " if team else "") + stats
        while sf.size > 14 and d.textlength(full, font=sf) > g["nmax"]:
            sf = _bold(sf.size - 1)
        x = g["nx"]
        if team:
            _lb_text(d, (x, cy + 19), team, sf, YELLOW)
            x += d.textlength(team + "   |   ", font=sf)
        _lb_text(d, (x, cy + 19), stats, sf, CYAN)
        pt = str(v[3])
        _slant(img, g["pts"], cy + 1, pt, 62 if len(pt) < 4 else 50, anchor="mm", grad=LB_GOLD, shadow=(20, 0, 60))
    return _save(img)


def board_png(kind: str, tour_name: str, after_match, rows: list) -> bytes:
    if kind == "mvp":
        return _mvp_png(rows)
    return _cap_png(kind, tour_name, after_match, rows)


# ============================================================================================
# 5. /teams BANNER (was teams_banner.py)
# ============================================================================================

_TB_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "assets")
_TB_BANNER = next((p for p in (os.path.join(_TB_DIR, "teams_banner.png"),
                           os.path.join(os.path.dirname(_TB_DIR), "teams_banner.png"),
                           os.path.join(os.path.dirname(_TB_DIR), "assets", "teams_banner.png"))
               if os.path.exists(p)), os.path.join(_TB_DIR, "teams_banner.png"))
_TB_ROOT = os.path.dirname(os.path.abspath(__file__))
_TB_FONTS = [os.path.join(d, f) for f in ("Poppins-Bold.ttf", "Poppins-Bold (1).ttf", "Poppins-Bold__1_.ttf", "Poppins-BoldItalic.ttf")
          for d in (DATA_ASSETS, _TB_ROOT, _TB_DIR, os.path.join(_TB_ROOT, "fonts"))]
_TB_FONTS += ["/usr/share/fonts/truetype/google-fonts/Poppins-Bold.ttf",
           "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"]

# Text area of each shield (x0, y0, x1, y1) in the 1672x941 banner, and the glow colour
# "wipe" = where the old lettering sits, "text" = where the new name goes
_TB_SHIELDS = {"A": {"wipe": (238, 526, 442, 756), "text": (232, 560, 468, 740), "glow": (70, 150, 255)},
            "B": {"wipe": (1240, 526, 1438, 756), "text": (1222, 560, 1452, 740), "glow": (170, 90, 255)}}


def _tb_font(size):
    from PIL import ImageFont
    for p in _TB_FONTS:
        if os.path.exists(p):
            try:
                return ImageFont.truetype(p, size)
            except OSError:
                pass
    return ImageFont.load_default()


def _tb_banner_bytes() -> bytes:
    with open(_asset("teams_banner.png"), "rb") as f:
        return f.read()


def _tb_wipe(img, box):
    """Remove the 'TEAM A' lettering inside `box` by inpainting the bright pixels."""
    import cv2
    import numpy as np
    from PIL import Image
    arr = np.array(img)
    x0, y0, x1, y1 = box
    roi = arr[y0:y1, x0:x1]
    lum = roi.astype(np.float32).mean(axis=2)
    mask = (lum > 105).astype(np.uint8) * 255             # bright lettering
    mask = cv2.dilate(mask, np.ones((7, 7), np.uint8), iterations=2)
    arr[y0:y1, x0:x1] = cv2.inpaint(roi, mask, 7, cv2.INPAINT_TELEA)
    return Image.fromarray(arr)


def _tb_fit(draw, text, w, h, max_lines=3):
    """Largest font size (and line split) that fits the w x h area."""
    words = text.split()
    splits = [[text]]
    if len(words) > 1:
        for i in range(1, len(words)):
            splits.append([" ".join(words[:i]), " ".join(words[i:])])
    if len(words) > 2 and max_lines > 2:
        for i in range(1, len(words) - 1):
            for j in range(i + 1, len(words)):
                splits.append([" ".join(words[:i]), " ".join(words[i:j]), " ".join(words[j:])])
    for size in range(120, 17, -3):
        f = _tb_font(size)
        lh = int(size * 1.15)
        fits = [ln for ln in splits
                if lh * len(ln) <= h and max(draw.textlength(x, font=f) for x in ln) <= w]
        if fits:  # prefer the most balanced split (shortest longest line)
            best = min(fits, key=lambda ln: max(draw.textlength(x, font=f) for x in ln))
            return size, best, f, lh
    f = _tb_font(18)
    return 18, [text[:14]], f, 22


def _tb_draw_name(img, text: str, box, glow):
    from PIL import Image, ImageDraw, ImageFilter
    x0, y0, x1, y1 = box
    w, h = x1 - x0, y1 - y0
    cx, cy = (x0 + x1) // 2, (y0 + y1) // 2
    probe = ImageDraw.Draw(img)
    size, lines, font, lh = _tb_fit(probe, text.upper(), w, h)
    layer = Image.new("RGBA", img.size, (0, 0, 0, 0))
    top = cy - lh * len(lines) // 2
    glow_l = Image.new("RGBA", img.size, (0, 0, 0, 0))
    d, g = ImageDraw.Draw(layer), ImageDraw.Draw(glow_l)
    for i, ln in enumerate(lines):
        tw = d.textlength(ln, font=font)
        pos = (cx - tw / 2, top + i * lh)
        g.text(pos, ln, font=font, fill=glow + (255,), stroke_width=6, stroke_fill=glow + (255,))
        d.text(pos, ln, font=font, fill=(236, 244, 255, 255), stroke_width=3, stroke_fill=(8, 14, 40, 255))
    glow_l = glow_l.filter(ImageFilter.GaussianBlur(10))
    out = Image.alpha_composite(img.convert("RGBA"), glow_l)
    out = Image.alpha_composite(out, layer)
    return out.convert("RGB")


@lru_cache(maxsize=64)
def _tb_render(a_name: str, b_name: str) -> bytes:
    from PIL import Image
    img = Image.open(_asset("teams_banner.png")).convert("RGB")
    for side, name in (("A", a_name), ("B", b_name)):
        sh = _TB_SHIELDS[side]
        img = _tb_wipe(img, sh["wipe"])
        img = _tb_draw_name(img, name, sh["text"], sh["glow"])
    buf = io.BytesIO()
    img.save(buf, "PNG", optimize=True)
    return buf.getvalue()


def teams_png(a_name: str = None, b_name: str = None) -> bytes:
    """Plain banner when no names are given, else the banner carrying the two team names."""
    if not a_name or not b_name:
        return _tb_banner_bytes()
    try:
        return _tb_render(a_name.strip(), b_name.strip())
    except Exception:  # cv2 / numpy missing or the drawing failed: still send the plain banner
        import logging
        logging.getLogger("cricket").exception("tournament teams banner failed, sending the plain one")
        return _tb_banner_bytes()


# ============================================================================================
# 6. LIVE /score PICTURE (was score_image.py; score_card.py was an unused older version)
# ============================================================================================

SI_WHITE = (255, 255, 255)
SI_CYAN = (53, 200, 255)
SI_SOFT = (190, 222, 255)
SI_NAVY = (8, 32, 105)  # dark text on the light tabs

_SI_FONT_FILES = [
    os.path.join(DATA_ASSETS, "Poppins-BoldItalic.ttf"),
    os.path.join(ASSETS, "Poppins-BoldItalic.ttf"),
    os.path.join(HERE, "fonts", "Poppins-BoldItalic.ttf"),
    os.path.join(HERE, "Poppins-BoldItalic.ttf"),
    "/usr/share/fonts/truetype/google-fonts/Poppins-BoldItalic.ttf",
    "/usr/share/fonts/truetype/dejavu/DejaVuSans-BoldOblique.ttf",
    "/usr/share/fonts/truetype/liberation/LiberationSans-BoldItalic.ttf",
    "C:/Windows/Fonts/arialbi.ttf",
    "/Library/Fonts/Arial Bold Italic.ttf",
]


def score_image_available() -> bool:
    return os.path.exists(_asset("score_template.png"))


@lru_cache(maxsize=64)
def _si_font(size: int):
    for p in _SI_FONT_FILES:
        if os.path.exists(p):
            try:
                return ImageFont.truetype(p, size)
            except Exception:
                continue
    return ImageFont.load_default()


def _si_sig(font, ch):
    """Pixel signature of one glyph (used to spot the empty-box glyph of missing characters)."""
    im = Image.new("L", (96, 96), 0)
    ImageDraw.Draw(im).text((8, 8), ch, font=font, fill=255)
    return im.tobytes() if im.getbbox() else None


@lru_cache(maxsize=256)
def _si_bad_sigs(font):
    return {_si_sig(font, c) for c in ("\uffff", "\ue000", "\U0010fffd", "\U000fffff")}


def _si_clean(text: str, font) -> str:
    """Drop characters the font cannot draw (emoji, fancy symbols) so no empty boxes show."""
    text = unicodedata.normalize("NFKC", str(text))
    bad = _si_bad_sigs(font)
    out = []
    for ch in text:
        if ch.isspace():
            out.append(" ")
            continue
        try:
            sg = _si_sig(font, ch)
        except Exception:
            continue
        if sg is not None and sg not in bad:
            out.append(ch)
    return " ".join("".join(out).split()) or "?"


def _si_fit(text: str, size: int, maxw: int, minsize: int = 14):
    while size > minsize:
        f = _si_font(size)
        if f.getlength(_si_clean(text, f)) <= maxw:
            return f
        size -= 2
    return _si_font(minsize)


# ---------------------------------------------------------------- painting helpers
def _si_wipe(img, box, src_x: int, src_r: int = None):
    """Hide old text: fill `box` with text-free strips copied from the design.
    One strip at x=src_x is stretched across the box; with src_r the fill blends from the
    strip at src_x (left) to the strip at src_r (right), so the patch has no visible edge."""
    x0, y0, x1, y1 = box
    w, h = x1 - x0, y1 - y0

    def strip(sx):
        c = img.crop((sx, y0, sx + 3, y1)).filter(ImageFilter.GaussianBlur(1.2))
        return c.resize((w, h), Image.BILINEAR)

    left = strip(src_x)
    if src_r is not None:
        mask = Image.linear_gradient("L").rotate(90).transpose(Image.FLIP_LEFT_RIGHT).resize((w, h))
        left = Image.composite(strip(src_r), left, mask)
    img.paste(left, (x0, y0))


def _si_text(img, xy, text, size, fill=SI_WHITE, anchor="mm", maxw=None, glow=None, shadow=True):
    d = ImageDraw.Draw(img)
    f = _si_fit(text, size, maxw) if maxw else _si_font(size)
    t = _si_clean(text, f)
    if glow:
        layer = Image.new("RGBA", img.size, (0, 0, 0, 0))
        ImageDraw.Draw(layer).text(xy, t, font=f, fill=glow + (255,), anchor=anchor)
        layer = layer.filter(ImageFilter.GaussianBlur(7))
        img.paste(layer, (0, 0), layer)
        d = ImageDraw.Draw(img)
    if shadow:
        d.text((xy[0] + 2, xy[1] + 3), t, font=f, fill=(2, 14, 50), anchor=anchor)  # drop shadow
    d.text(xy, t, font=f, fill=fill, anchor=anchor)


def _si_bar(img, box, frac, fill=(70, 170, 255), rest=(8, 24, 70)):
    """Progress bar: dark rounded track + bright rounded fill."""
    x0, y0, x1, y1 = box
    d = ImageDraw.Draw(img)
    r = (y1 - y0) // 2
    d.rounded_rectangle(box, r, fill=rest)
    frac = min(max(frac, 0.0), 1.0)
    if frac > 0:
        fx = x0 + max(int((x1 - x0) * frac), 2 * r)
        d.rounded_rectangle((x0, y0, fx, y1), r, fill=fill)
        d.rounded_rectangle((x0 + 3, y0 + 2, fx - 3, y0 + (y1 - y0) // 2), max(r - 3, 1),
                            fill=tuple(min(c + 55, 255) for c in fill))
    d.rounded_rectangle(box, r, outline=(120, 190, 255), width=2)


def _si_ist() -> tuple:
    now = datetime.now(timezone(timedelta(hours=5, minutes=30)))
    return now.strftime("%d %b %Y").upper(), now.strftime("%I:%M %p IST")


def _si_ov(balls: int) -> str:
    return f"{balls // 6}.{balls % 6}"


# ---------------------------------------------------------------- the picture
def live_score_png(d: dict) -> bytes:
    """
    d = {
      "bat_team", "bowl_team": str,
      "innings": 1|2, "overs": int, "balls": int, "score": int, "wkts": int,
      "target": int|None,
      "bowl_score": (runs, wkts) | None,         # the bowling side's 1st-innings total
      "batters": [(name, runs, balls, fours, sixes, on_strike), ...]  (max 2)
      "bowler": (name, balls_bowled, runs, wkts) | None,
      "win_bat": float|None,                      # batting side's win chance 0..1 (None in 1st inn)
      "proj": float, "wk_left": int, "final": bool,
    }
    """
    img = Image.open(_asset("score_template.png")).convert("RGB")
    inn, overs, balls = d["innings"], d["overs"], d["balls"]
    score, wkts, target = d["score"], d["wkts"], d.get("target")
    total_balls = overs * 6
    left = max(total_balls - balls, 0)
    crr = score * 6 / balls if balls else 0.0

    # ---- top right: status + date ----
    _si_wipe(img, (905, 88, 1345, 132), 1352)
    _si_wipe(img, (1440, 72, 1605, 142), 1612)
    status = "FINAL" if d.get("final") else f"LIVE - INN {inn}"
    _si_text(img, (995, 110), status, 30, anchor="mm", maxw=190)
    ImageDraw.Draw(img).line((1100, 92, 1100, 128), fill=(150, 205, 255), width=3)
    _si_text(img, (1228, 110), f"AFTER {_si_ov(balls)} OVERS", 27, anchor="mm", maxw=215)
    day, clock = _si_ist()
    _si_text(img, (1522, 92), day, 25, maxw=140)
    _si_text(img, (1522, 125), clock, 25, maxw=140)

    # ---- left: batting card ----
    _si_wipe(img, (170, 296, 634, 546), 168, 636)
    sub = f"CHASING {target}" if (inn == 2 and target) else "1ST INNINGS"
    _si_text(img, (405, 314), sub, 26, fill=SI_SOFT, maxw=300)
    _si_text(img, (405, 358), d["bat_team"].upper(), 44, maxw=440)
    _si_text(img, (405, 448), f"{score}/{wkts}", 120, glow=(60, 140, 255), maxw=440)
    _si_text(img, (405, 527), f"{_si_ov(balls)} / {overs} OVERS", 25, maxw=300)

    # ---- stats row ----
    cells = [(92, 258), (268, 444), (454, 620), (630, 800)]
    if inn == 2 and target:
        stats = [("REQ", str(max(target - score, 0))), ("BALLS LEFT", str(left)),
                 ("REQ RATE", f"{max(target - score, 0) * 6 / left:.2f}" if left else "-"),
                 ("CURR RATE", f"{crr:.2f}")]
    else:
        stats = [("PROJECTED", str(round(d.get("proj", 0)))), ("BALLS LEFT", str(left)),
                 ("WKTS LEFT", str(d.get("wk_left", 0))), ("CURR RATE", f"{crr:.2f}")]
    for (x0, x1), (lab, val) in zip(cells, stats):
        _si_wipe(img, (x0, 554, x1, 626), x0)
        cx = (x0 + x1) // 2
        _si_text(img, (cx, 568), lab, 21, fill=SI_SOFT, maxw=x1 - x0 - 10)
        _si_text(img, (cx, 604), val, 40, maxw=x1 - x0 - 10)

    # progress bars (runs vs target / projection, balls bowled)
    goal = target if (inn == 2 and target) else max(round(d.get("proj", 0)), score, 1)
    _si_wipe(img, (330, 636, 444, 662), 330)
    _si_text(img, (440, 648), f"{'' if inn == 2 else '~'}{score}/{goal}", 20, anchor="rm")
    _si_bar(img, (105, 666, 438, 692), score / goal if goal else 0)
    _si_wipe(img, (690, 636, 794, 662), 690)
    _si_text(img, (790, 648), f"{balls} / {total_balls}", 20, anchor="rm")
    _si_bar(img, (468, 666, 788, 692), balls / total_balls if total_balls else 0)

    # ---- bottom left: bowling side ----
    _si_wipe(img, (172, 758, 832, 856), 826)
    _si_text(img, (186, 790), d["bowl_team"].upper(), 38, anchor="lm", maxw=330)
    bs = d.get("bowl_score")
    if bs:
        _si_text(img, (186, 832), f"TARGET {target}" if target else "1ST INNINGS", 22, fill=SI_CYAN, anchor="lm")
        _si_text(img, (820, 806), f"{bs[0]}/{bs[1]}", 76, anchor="rm", maxw=290)
    else:
        _si_text(img, (186, 832), "BOWLING", 22, fill=SI_CYAN, anchor="lm")
        _si_text(img, (820, 806), "YET TO BAT", 44, anchor="rm", maxw=330)

    # ---- right: batting table ----
    _si_wipe(img, (858, 192, 1205, 230), 1215)
    _si_text(img, (862, 211), f"BATTING NOW - {d['bat_team'].upper()}", 24, fill=SI_NAVY, anchor="lm", maxw=335, shadow=False)
    cols = [1277, 1351, 1420, 1488, 1565]
    for row, (y, wy) in enumerate(((288, 255), (363, 336))):
        _si_wipe(img, (850, y - 38, 1612, y + 38), 846)
    ImageDraw.Draw(img).line((850, 327, 1610, 327), fill=(40, 110, 220), width=2)
    bats = d.get("batters") or []
    for i, ycen in enumerate((288, 363)):
        if i >= len(bats):
            continue
        name, runs, b, fo, si, strike = bats[i]
        _si_text(img, (858, ycen - 12), name.upper() + ("*" if strike else ""), 30, anchor="lm", maxw=380)
        _si_text(img, (858, ycen + 18), "ON STRIKE" if strike else "NON-STRIKER", 17, fill=SI_CYAN, anchor="lm")
        sr = runs / b * 100 if b else 0
        for cx, v, col in zip(cols, (runs, b, fo, si, f"{sr:.0f}"), (SI_WHITE,) * 4 + (SI_CYAN,)):
            _si_text(img, (cx, ycen), str(v), 40, fill=col, maxw=80)

    # ---- right: bowling table ----
    _si_wipe(img, (872, 436, 1195, 472), 1205)
    _si_text(img, (874, 454), f"BOWLING NOW - {d['bowl_team'].upper()}", 24, fill=SI_NAVY, anchor="lm", maxw=315, shadow=False)
    _si_wipe(img, (860, 484, 1604, 532), 856)
    bw = d.get("bowler")
    if bw:
        name, bb, runs, w = bw
        eco = runs / (bb / 6) if bb else 0.0
        _si_text(img, (872, 508), name.upper(), 30, anchor="lm", maxw=330)
        for cx, v in zip((1282, 1361, 1443, 1539), (_si_ov(bb), runs, w, f"{eco:.2f}")):
            _si_text(img, (cx, 508), str(v), 34, fill=(SI_WHITE if cx != 1539 else SI_CYAN), maxw=80)
    else:
        _si_text(img, (1230, 508), "WAITING FOR BOWLER", 36, fill=SI_CYAN, maxw=620)

    # ---- win prediction ----
    _si_wipe(img, (905, 622, 1220, 748), 902)
    _si_wipe(img, (1248, 622, 1542, 748), 1242, 1546)
    p = d.get("win_bat")
    if p is None:
        _si_text(img, (1060, 640), "PROJECTED SCORE", 21, fill=SI_SOFT, maxw=290)
        _si_text(img, (1060, 702), str(round(d.get("proj", 0))), 70, maxw=290)
        _si_text(img, (1400, 640), "RUN RATE", 21, fill=SI_SOFT, maxw=290)
        _si_text(img, (1400, 702), f"{crr:.2f}", 70, fill=SI_CYAN, maxw=290)
        pb = None
    else:
        pb_pct = round(p * 100)
        bo_pct = 100 - pb_pct
        _si_text(img, (1060, 640), f"{d['bowl_team'].upper()} - BOWLING", 21, fill=SI_SOFT, maxw=290)
        _si_text(img, (1060, 702), f"{bo_pct}%", 76, maxw=290)
        _si_text(img, (1400, 640), f"{d['bat_team'].upper()} - BATTING", 21, fill=SI_SOFT, maxw=290)
        _si_text(img, (1400, 702), f"{pb_pct}%", 76, fill=SI_CYAN, glow=(60, 140, 255), maxw=290)
        pb = bo_pct / 100
    _si_wipe(img, (898, 752, 1532, 806), 892)
    bx = (905, 760, 1525, 800)
    if pb is None:
        _si_bar(img, bx, 0)
    else:  # blue = batting side's chance, light = bowling side's chance (on the left)
        _si_bar(img, bx, 1.0, fill=(40, 120, 255))
        if pb > 0:
            r = (bx[3] - bx[1]) // 2
            wx = bx[0] + max(int((bx[2] - bx[0]) * pb), 2 * r)
            ImageDraw.Draw(img).rounded_rectangle((bx[0], bx[1], wx, bx[3]), r, fill=(225, 240, 255))
            ImageDraw.Draw(img).rounded_rectangle(bx, r, outline=(120, 190, 255), width=2)

    out = io.BytesIO()
    img.save(out, "PNG", optimize=True)
    return out.getvalue()


_SI_SAMPLE = {
    "bat_team": "Midnight Lords", "bowl_team": "Madrista", "innings": 2, "overs": 11, "balls": 24,
    "score": 76, "wkts": 4, "target": 114, "bowl_score": (113, 10),
    "batters": [("Rina", 5, 1, 0, 0, True), ("Cristiano Ronaldo", 4, 1, 1, 0, False)],
    "bowler": None, "win_bat": 0.97, "proj": 150, "wk_left": 5, "final": False,
}


# ============================================================================================
# 7. SOLO ARENA PLAYER LIST (was solo_arena_image.py)
# ============================================================================================
_SA_HERE = HERE
_SA_DIR = os.path.join(_SA_HERE, "assets")
_SA_SEARCH = [DATA_ASSETS, _SA_DIR, _SA_HERE, os.path.join(os.getcwd(), "assets"), os.getcwd()]


def _sa_path(name):
    """Find an asset in assets/ next to this file, or flat beside it, or in the working folder."""
    for d in _SA_SEARCH:
        p = os.path.join(d, name)
        if os.path.exists(p):
            return p
    return os.path.join(_SA_DIR, name)


_SA_NAVY = (12, 22, 105)

# (centre_x, centre_y, max_text_width) for every name slot, in template pixels (1672x941)
_SA_FULL = [(562, y, 450) for y in (490, 563, 637, 710, 783)] + \
        [(1232, y, 450) for y in (490, 563, 637, 710, 783)]
_SA_SMALL = [(905, y, 580) for y in (485, 560, 637, 715, 793)]


def _sa_font(size):
    f = ImageFont.truetype(_sa_path("Montserrat-Italic.ttf"), size)
    try:
        f.set_variation_by_axes([800])  # ExtraBold
    except Exception:
        pass
    return f


def _sa_clean(name):
    # the bundled font is Latin only: drop emoji / other scripts, keep letters, digits, punctuation
    name = unicodedata.normalize("NFKC", name or "")  # fancy bold/italic letters -> plain letters
    name = re.sub(r"[^\u0020-\u007E\u00A0-\u024F]", "", name or "").strip()
    return name or "Player"


def make_solo_arena_image(names):
    try:
        names = [_sa_clean(n) for n in names]
        big = len(names) > 5
        slots = _SA_FULL if big else _SA_SMALL
        img = Image.open(_sa_path("solo_arena_full.png" if big else "solo_arena_small.png")).convert("RGB")
        d = ImageDraw.Draw(img)
        for (cx, cy, maxw), name in zip(slots, names):
            size = 46
            f = _sa_font(size)
            while d.textlength(name, font=f) > maxw and size > 20:
                size -= 2
                f = _sa_font(size)
            if d.textlength(name, font=f) > maxw:  # still too long: cut and add ...
                while len(name) > 3 and d.textlength(name + "...", font=f) > maxw:
                    name = name[:-1]
                name += "..."
            d.text((cx, cy), name, font=f, fill=_SA_NAVY, anchor="mm")
        buf = io.BytesIO()
        img.save(buf, "PNG")
        buf.seek(0)
        buf.name = "solo_arena.png"
        return buf
    except Exception:
        logging.getLogger("cricket").exception("solo_arena_image failed (assets dir: %s)", _SA_DIR)
        return None


# ============================================================================================
# 9. PLAYER OF THE MATCH PICTURE (was potm_image.py)
# ============================================================================================
_pm_HERE = os.path.dirname(os.path.abspath(__file__))
_SEARCH = [DATA_ASSETS, os.path.join(_pm_HERE, "assets"), _pm_HERE, os.path.join(os.getcwd(), "assets"), os.getcwd()]

# the photo window of the template (it is slightly oval), in template pixels (1672x941)
_CX, _CY, _RX, _RY = 1256, 389, 272, 249
_CROWN_BOX = (1170, 95, 1385, 165)      # the crown overlaps the top of the window: keep its bright pixels
_PLATE = (1256, 712, 500, 46)           # name plate: centre x, centre y, max width, height
_NAVY = (12, 22, 105)


def _pm_path(name):
    for d in _SEARCH:
        p = os.path.join(d, name)
        if os.path.exists(p):
            return p
    return os.path.join(_SEARCH[0], name)


def _pm_font(size):
    f = ImageFont.truetype(_pm_path("Montserrat-Italic.ttf"), size)
    try:
        f.set_variation_by_axes([800])
    except Exception:
        pass
    return f


def _pm_clean(name):
    name = unicodedata.normalize("NFKC", name or "")
    name = re.sub(r"[^\u0020-\u007E\u00A0-\u024F]", "", name).strip()
    return name or "Player"


def _default_avatar(size):
    """A navy silhouette, used when the player has no (visible) profile photo."""
    im = Image.new("RGB", (size, size))
    d = ImageDraw.Draw(im)
    for y in range(size):                      # soft blue gradient
        t = y / size
        d.line([(0, y), (size, y)], fill=(int(20 + 30 * t), int(50 + 60 * t), int(140 + 60 * t)))
    d.ellipse([size * .33, size * .17, size * .67, size * .53], fill=(228, 238, 255))
    d.ellipse([size * .17, size * .58, size * .83, size * 1.15], fill=(228, 238, 255))
    return im


def _square(photo, w, h):
    """Cover-crop the photo to w x h."""
    photo = photo.convert("RGB")
    r = max(w / photo.width, h / photo.height)
    photo = photo.resize((max(w, round(photo.width * r)), max(h, round(photo.height * r))), Image.LANCZOS)
    x, y = (photo.width - w) // 2, (photo.height - h) // 3      # bias upwards: faces sit in the top
    return photo.crop((x, max(0, y), x + w, max(0, y) + h))


def make_potm_image(name, avatar_bytes=None):
    try:
        base = Image.open(_pm_path("potm_template.png")).convert("RGB")
        orig = base.copy()
        w, h = 2 * _RX, 2 * _RY
        try:
            photo = Image.open(io.BytesIO(avatar_bytes)) if avatar_bytes else None
            photo = _square(photo, w, h) if photo else _square(_default_avatar(max(w, h)), w, h)
        except Exception:
            photo = _square(_default_avatar(max(w, h)), w, h)
        # anti-aliased ellipse mask (drawn 4x larger, then shrunk)
        k = 4
        mask = Image.new("L", (w * k, h * k), 0)
        ImageDraw.Draw(mask).ellipse([0, 0, w * k - 1, h * k - 1], fill=255)
        mask = mask.resize((w, h), Image.LANCZOS).filter(ImageFilter.GaussianBlur(1.2))
        base.paste(photo, (_CX - _RX, _CY - _RY), mask)
        # put the crown back on top: its pixels are bright, the old photo behind it is dark
        x0, y0, x1, y1 = _CROWN_BOX
        crown_o = orig.crop(_CROWN_BOX)
        lum = crown_o.convert("L")
        keep = lum.point(lambda v: 255 if v > 95 else 0).filter(ImageFilter.GaussianBlur(0.8))
        base.paste(crown_o, (x0, y0), keep)
        # name plate
        d = ImageDraw.Draw(base)
        text = _pm_clean(name)
        cx, cy, maxw, ph = _PLATE
        size = 34
        f = _pm_font(size)
        while d.textlength(text, font=f) > maxw - 70 and size > 18:
            size -= 2
            f = _pm_font(size)
        if d.textlength(text, font=f) > maxw - 70:
            while len(text) > 3 and d.textlength(text + "...", font=f) > maxw - 70:
                text = text[:-1]
            text += "..."
        pw = int(min(maxw, d.textlength(text, font=f) + 90))
        pw = max(pw, 240)
        c = 16   # chamfered ends like the other plates
        pts = [(cx - pw // 2 + c, cy - ph // 2), (cx + pw // 2 - c, cy - ph // 2), (cx + pw // 2, cy),
               (cx + pw // 2 - c, cy + ph // 2), (cx - pw // 2 + c, cy + ph // 2), (cx - pw // 2, cy)]
        glow = Image.new("RGBA", base.size, (0, 0, 0, 0))
        ImageDraw.Draw(glow).polygon(pts, fill=(40, 110, 255, 200))
        glow = glow.filter(ImageFilter.GaussianBlur(7))
        base.paste(glow, (0, 0), glow)
        d = ImageDraw.Draw(base)
        d.polygon(pts, fill=(18, 56, 168))
        inner = [(cx - pw // 2 + c + 5, cy - ph // 2 + 5), (cx + pw // 2 - c - 5, cy - ph // 2 + 5),
                 (cx + pw // 2 - 7, cy), (cx + pw // 2 - c - 5, cy + ph // 2 - 5),
                 (cx - pw // 2 + c + 5, cy + ph // 2 - 5), (cx - pw // 2 + 7, cy)]
        d.polygon(inner, fill=(238, 246, 255))
        d.text((cx, cy + 1), text, font=f, fill=_NAVY, anchor="mm")
        buf = io.BytesIO()
        base.save(buf, "JPEG", quality=92, optimize=True)
        buf.seek(0)
        buf.name = "potm.jpg"
        return buf
    except Exception:
        logging.getLogger("cricket").exception("potm_image failed")
        return None


# ============================================================================================
# 10. AUCTION PDF REPORTS (was reports.py) - needs reportlab; _RL_OK is False without it
# ============================================================================================
_RL_OK = False
try:
    from reportlab.lib import colors
    from reportlab.lib.pagesizes import A4
    from reportlab.lib.styles import ParagraphStyle
    from reportlab.lib.units import mm
    from reportlab.pdfbase import pdfmetrics
    from reportlab.pdfbase.ttfonts import TTFont
    from reportlab.platypus import Paragraph, SimpleDocTemplate, Spacer, Table, TableStyle
    _RL_OK = True
except Exception:  # pragma: no cover
    pass

if _RL_OK:
    GREEN, DARK, _rp_GOLD = colors.Color(10 / 255, 92 / 255, 54 / 255), colors.Color(4 / 255, 32 / 255, 28 / 255), \
        colors.Color(255 / 255, 196 / 255, 46 / 255)
    ZEBRA = colors.Color(0.93, 0.97, 0.94)

    FONT = "Helvetica"
    _GLYPHS = None
    try:  # media/font.ttf (DejaVu) covers far more characters than the built-in fonts
        pdfmetrics.registerFont(TTFont("AucFont", os.path.join(HERE, "media", "font.ttf")))
        FONT = "AucFont"
        _GLYPHS = pdfmetrics.getFont("AucFont").face.charToGlyph
    except Exception:  # pragma: no cover
        pass


    def clean(text) -> str:
        """Escape for reportlab and drop characters the font cannot draw (e.g. emoji)."""
        text = original = str(text or "")
        if _GLYPHS is not None:
            text = "".join(c for c in text if ord(c) in _GLYPHS or c == " ")
        else:
            text = text.encode("latin-1", "ignore").decode("latin-1")
        text = text.strip()
        if not text and original.strip():
            text = "(unsupported characters)"
        return escape(text)


    def safe_name(text: str) -> str:
        return re.sub(r"[^A-Za-z0-9_-]+", "_", text).strip("_")[:40] or "team"


    def _styles():
        base = dict(fontName=FONT, leading=13)
        return {
            "title": ParagraphStyle("t", fontSize=20, leading=24, textColor=_rp_GOLD, **{k: v for k, v in base.items() if k != "leading"}),
            "sub": ParagraphStyle("s", fontSize=10, leading=14, textColor=colors.white, fontName=FONT),
            "cell": ParagraphStyle("c", fontSize=9.5, textColor=colors.black, **base),
            "head": ParagraphStyle("h", fontSize=9.5, textColor=colors.white, **base),
            "info": ParagraphStyle("i", fontSize=10, textColor=colors.black, fontName=FONT, leading=15),
        }


    def _footer(brand):
        def draw(canvas, doc):
            canvas.saveState()
            canvas.setFont(FONT, 8)
            canvas.setFillColor(colors.grey)
            canvas.drawString(15 * mm, 9 * mm, clean(brand))
            canvas.drawRightString(A4[0] - 15 * mm, 9 * mm, f"Page {doc.page}")
            canvas.restoreState()
        return draw


    def _build(brand, title, subtitle, info_lines, header, rows, widths, foot=None):
        st, buf = _styles(), io.BytesIO()
        doc = SimpleDocTemplate(buf, pagesize=A4, leftMargin=15 * mm, rightMargin=15 * mm,
                                topMargin=14 * mm, bottomMargin=16 * mm, title=title, author=brand)
        banner = Table([[Paragraph(clean(title), st["title"])], [Paragraph(clean(subtitle), st["sub"])]],
                       colWidths=[180 * mm])
        banner.setStyle(TableStyle([("BACKGROUND", (0, 0), (-1, -1), DARK),
                                    ("LINEBELOW", (0, -1), (-1, -1), 3, _rp_GOLD),
                                    ("LEFTPADDING", (0, 0), (-1, -1), 10), ("TOPPADDING", (0, 0), (0, 0), 10),
                                    ("BOTTOMPADDING", (0, -1), (-1, -1), 10)]))
        story = [banner, Spacer(1, 6 * mm)]
        for line in info_lines:
            story.append(Paragraph(line, st["info"]))
        story.append(Spacer(1, 5 * mm))

        data = [[Paragraph(clean(h), st["head"]) for h in header]]
        for r in rows:
            data.append([Paragraph(clean(c), st["cell"]) for c in r])
        if foot:
            data.append([Paragraph(f"<b>{clean(c)}</b>", st["cell"]) for c in foot])
        table = Table(data, colWidths=[w * mm for w in widths], repeatRows=1)
        style = [("BACKGROUND", (0, 0), (-1, 0), GREEN), ("VALIGN", (0, 0), (-1, -1), "MIDDLE"),
                 ("GRID", (0, 0), (-1, -1), 0.4, colors.Color(0.75, 0.8, 0.77)),
                 ("TOPPADDING", (0, 0), (-1, -1), 5), ("BOTTOMPADDING", (0, 0), (-1, -1), 5)]
        last = len(data) - (2 if foot else 1)
        for i in range(1, last + 1):
            if i % 2 == 0:
                style.append(("BACKGROUND", (0, i), (-1, i), ZEBRA))
        if foot:
            style += [("BACKGROUND", (0, -1), (-1, -1), colors.Color(1, 0.94, 0.75))]
        table.setStyle(TableStyle(style))
        story.append(table)
        foot_fn = _footer(brand)
        doc.build(story, onFirstPage=foot_fn, onLaterPages=foot_fn)
        return buf.getvalue()


    def _when():
        return datetime.now().strftime("%d %b %Y, %H:%M")


    def squad_pdf(brand, team_name, manager, vc, rows, budget, left, squad_size):
        """rows: [(player, username, role, base, price)] -> (pdf_bytes, filename)."""
        spent = budget - left
        info = [f"<b>Manager:</b> {clean(manager) or '-'}",
                f"<b>Vice-captain:</b> {clean(vc) or '-'}",
                f"<b>Players:</b> {len(rows)}/{squad_size} &nbsp;&nbsp; <b>Budget:</b> {budget} &nbsp;&nbsp; "
                f"<b>Spent:</b> {spent} &nbsp;&nbsp; <b>Left:</b> {left}"]
        body = [(i, n, f"@{u}" if u else "-", role or "-", base, price)
                for i, (n, u, role, base, price) in enumerate(rows, 1)]
        if not body:
            body = [("-", "No players bought", "", "", "", "")]
        foot = ("", "TOTAL", "", "", "", spent)
        data = _build(brand, f"{team_name} - Squad", f"{brand} · {_when()}", info,
                      ["#", "Player", "Username", "Role", "Base", "Sold for"], body,
                      [10, 62, 38, 28, 20, 22], foot)
        return data, f"{safe_name(team_name)}_squad.pdf"


    def unsold_pdf(brand, rows):
        """rows: [(player, username, set_name, base, status)] -> (pdf_bytes, filename)."""
        info = [f"<b>Players not sold:</b> {len(rows)}"]
        body = [(i, n, f"@{u}" if u else "-", s or "-", base, status)
                for i, (n, u, s, base, status) in enumerate(rows, 1)]
        if not body:
            body = [("-", "Everyone was sold!", "", "", "", "")]
        data = _build(brand, "Unsold Players", f"{brand} · {_when()}", info,
                      ["#", "Player", "Username", "Set", "Base", "Status"], body,
                      [10, 58, 36, 34, 18, 24])
        return data, "unsold_players.pdf"

# ============================================================================================
# 11. MEDIA GENERATOR (was make_media.py)
# ============================================================================================

def make_media():
    OUT = os.path.join(HERE, "media")
    os.makedirs(OUT, exist_ok=True)
    p = lambda n: os.path.join(OUT, n)
    banner("MATRIX AUCTION", "Matrix Auction Bot", p("welcome.png"))
    banner("PLAYER REGISTRATION", "Sign up - get picked - get sold", p("register.png"))
    banner("SETS ARE READY", "Registration closed - let's go", p("sets.png"))
    sold_gif(p("sold.gif"))
    unsold_gif(p("unsold.gif"))
    live_gif(p("live.gif"))
    trophy_gif(p("trophy.gif"))


    def _intro_video(path, fps=15):
        if not shutil.which("ffmpeg"):
            print("ffmpeg not found - skipping intro.mp4")
            return
        scenes = [("MATRIX AUCTION", "The bidding war begins"),
                  ("MANAGERS ASSEMBLE", "Build your dream squad"),
                  ("LET THE BIDDING BEGIN", "Budget wisely - every point counts")]
        w, h, per = 800, 450, fps * 2
        with tempfile.TemporaryDirectory() as tmp:
            n = 0
            for title, sub in scenes:
                for f in range(per):
                    img = gradient(w, h)
                    d = ImageDraw.Draw(img)
                    stumps(d, 70, 300, 100)
                    stumps(d, 690, 300, 100)
                    ball(img, int(120 + 560 * f / per), int(110 - 40 * math.sin(f / per * math.pi)), 55)
                    a = min(1, f / (fps * 0.5))  # fade-in
                    col = tuple(int(c * a + g * (1 - a)) for c, g in zip(C_GOLD, GREEN_TOP))
                    centered(d, title, 205, w, fit_text(d, title, 720, 64), col)
                    centered(d, sub, 295, w, font(28), (200, 230, 210), shadow=False)
                    frame_border(img)
                    img.save(os.path.join(tmp, f"f{n:04d}.png"))
                    n += 1
            subprocess.run(["ffmpeg", "-y", "-loglevel", "error", "-framerate", str(fps),
                            "-i", os.path.join(tmp, "f%04d.png"), "-c:v", "libx264",
                            "-pix_fmt", "yuv420p", "-movflags", "+faststart", path], check=True)
    _intro_video(p("intro.mp4"))
    print("done:", sorted(os.listdir(OUT)))


if __name__ == "__main__":
    make_media()
