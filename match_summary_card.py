"""Matrix Cricket Bot - tournament match summary picture (1672x941).

summary_png(tour_name, match_no, teams, result, motm) -> PNG bytes

teams = [ {"name": "Midnight Lords", "score": 111, "wkts": 7, "balls": 47,
           "bat":  [("UJJAL", 39, 16), ...],     # every batter: (name, runs, balls)
           "bowl": [("Phantom", 3, 17), ...]},   # every bowler: (name, wkts, runs)
          {...} ]

Only the top 3 batters and top 3 bowlers of each team are drawn.
Optional: put a 1672x941 picture named  summary_bg.png  next to this file (or set
SUMMARY_BG) and it is used as the background instead of the built-in one.
"""
import io
import os
import random

from PIL import Image, ImageDraw, ImageFilter, ImageFont

W, H = 1672, 941
HERE = os.path.dirname(os.path.abspath(__file__))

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
_TEMPLATE = os.path.join(HERE, "summary_template.png")
_FONTS = os.path.join(HERE, "fonts")


def _find_font(name):
    """The font file inside the fonts/ folder, or (when it was uploaded without a folder) next to this file."""
    for p in (os.path.join(_FONTS, name), os.path.join(HERE, name)):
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
    img = Image.open(_TEMPLATE).convert("RGBA")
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
    if os.path.isfile(_TEMPLATE):
        try:
            return _summary_png_template(tour_name, match_no, teams, result, motm, label, sub)
        except Exception:
            import logging
            logging.getLogger("cricket").exception("template summary failed, using the generated look")
    return _summary_png_generated(tour_name, match_no if match_no is not None else "-", teams, result, motm)


if __name__ == "__main__":
    demo = [
        {"name": "Midnight Lords", "score": 111, "wkts": 7, "balls": 47,
         "bat": [("U J J A L #Wb", 39, 16), ("Phantom of earth", 24, 10), ("Rina\"", 17, 5), ("x", 3, 3)],
         "bowl": [("Phantom of earth", 3, 17), ("Rawana Dhruv", 3, 20), ("Chirag chandak [Dc fan+tstvf]", 2, 12)]},
        {"name": "OnlyChadsX Vortex", "score": 101, "wkts": 10, "balls": 44,
         "bat": [("Shoun #theship", 19, 7), ("rd #StormBreaker", 18, 5), ("Death Zone MBBS", 18, 8)],
         "bowl": [("Shoun #theship", 4, 28), ("Katherine Cole", 1, 14), ("Ali", 1, 14)]},
    ]
    open("demo_summary.png", "wb").write(
        summary_png("MPL S1", 2, demo, "Midnight Lords won by 3 wickets", "Phantom of earth"))
    print("ok")
