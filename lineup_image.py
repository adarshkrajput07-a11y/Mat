"""Matrix Cricket Bot - Batting Lineup / Bowling Squad pictures for /batting and /bowling.

Needs two template pictures next to bot.py:
    batting_lineup.png   (the "Batting Lineup" banner)
    bowling_lineup.png   (the "Bowling Squad" banner)
The template's 11 placeholder rows are wiped and redrawn with the real players:
    batting_png(rows)  rows = [(name, out_bool), ...]      green tick = still to bat / batting, red cross = out
    bowling_png(rows)  rows = [(name, wickets, runs), ...]  shown as  wickets/runs  (e.g. 2/31)
Unused rows (a team with fewer than 11 players) are cleared completely.
Returns JPEG bytes, or None when the template / Pillow is missing (the bot then falls back to the text card).
"""
import io
import logging
import os
import unicodedata

try:
    from PIL import Image, ImageDraw, ImageFilter, ImageFont
except Exception:  # Pillow not installed
    Image = None

_HERE = os.path.dirname(os.path.abspath(__file__))
_FONTS = [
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
    for d in (_HERE, os.path.dirname(_HERE), os.getcwd()):
        p = os.path.join(d, name)
        if os.path.exists(p):
            return p
    return None


def _font(size):
    for f in _FONTS:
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


def _clean(name, fallback):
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


def _fit(draw, text, max_w, start, lo=22):
    size = start
    while size > lo:
        f = _font(size)
        if draw.textlength(text, font=f) <= max_w:
            return f, text
        size -= 1
    f = _font(lo)
    while len(text) > 2 and draw.textlength(text + "…", font=f) > max_w:
        text = text[:-1]
    return f, text.rstrip() + "…"


def _text(im, xy, text, font, anchor="lm"):
    sh = Image.new("RGBA", im.size, (0, 0, 0, 0))
    ImageDraw.Draw(sh).text((xy[0] + 2, xy[1] + 2), text, font=font, fill=(0, 8, 30, 210), anchor=anchor)
    im.alpha_composite(sh.filter(ImageFilter.GaussianBlur(1.6)))
    ImageDraw.Draw(im).text(xy, text, font=font, fill=(255, 255, 255, 255), anchor=anchor)


def _icon(im, cx, cy, ok):
    """Green tick / red cross badge, drawn 4x and scaled down so the edges are smooth."""
    S, R = 4, 19
    big = Image.new("RGBA", (R * 2 * S + 8 * S, R * 2 * S + 8 * S), (0, 0, 0, 0))
    d = ImageDraw.Draw(big)
    c = big.size[0] // 2
    top, bot = ((72, 214, 74), (20, 140, 40)) if ok else ((236, 52, 52), (150, 12, 18))
    for i in range(R * S, 0, -1):  # simple vertical-ish gradient disc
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
    glow = small.filter(ImageFilter.GaussianBlur(4))
    im.alpha_composite(glow, (cx - small.size[0] // 2, cy - small.size[1] // 2))
    im.alpha_composite(small, (cx - small.size[0] // 2, cy - small.size[1] // 2))


def _render(kind, rows, template):
    p = _path(template)
    if Image is None or p is None:
        logging.getLogger("cricket").warning("lineup picture: %s not found next to bot.py", template)
        return None
    g = _GEO[kind]
    im = Image.open(p).convert("RGBA")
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
    d = ImageDraw.Draw(im)
    for i, row in enumerate(rows[:11]):
        cy = int(round(g["y1"] + pitch * i))
        name = _clean(row[0], f"Player {i + 1}")
        f, name = _fit(d, name, g["name_w"], 30)
        _text(im, (g["name_x"], cy), name, f)
        if kind == "bat":
            _icon(im, g["stat_cx"], cy, ok=not row[1])
        else:
            st = f"{row[1]}/{row[2]}"
            f2, st = _fit(d, st, 78, 29, lo=17)
            _text(im, (g["stat_cx"], cy), st, f2, anchor="mm")
    out = io.BytesIO()
    im.convert("RGB").save(out, "JPEG", quality=92)
    return out.getvalue()


def batting_png(rows):
    """rows: [(name, is_out), ...] up to 11."""
    return _render("bat", rows, "batting_lineup.png")


def bowling_png(rows):
    """rows: [(name, wickets, runs_conceded), ...] up to 11."""
    return _render("bowl", rows, "bowling_lineup.png")
