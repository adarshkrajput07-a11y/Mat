"""Matrix Cricket Bot - live score picture for /score.

Draws the live match on top of `score_template.png` (the blue stadium design).
Only the changing numbers/names are repainted, the logo, crowns, laurels and frames stay.

    png_bytes = score_image.render(data)      # data: see _SAMPLE at the bottom

Files that must sit next to this module:
    score_template.png            (1672 x 941, the design)
    fonts/Poppins-BoldItalic.ttf  (any bold italic .ttf works; falls back to system fonts)
"""
import io
import os
import unicodedata
from datetime import datetime, timedelta, timezone
from functools import lru_cache

from PIL import Image, ImageDraw, ImageFilter, ImageFont

HERE = os.path.dirname(os.path.abspath(__file__))
TEMPLATE = os.path.join(HERE, "score_template.png")

WHITE = (255, 255, 255)
CYAN = (53, 200, 255)
SOFT = (190, 222, 255)
NAVY = (8, 32, 105)  # dark text on the light tabs

_FONT_FILES = [
    os.path.join(HERE, "fonts", "Poppins-BoldItalic.ttf"),
    os.path.join(HERE, "Poppins-BoldItalic.ttf"),
    "/usr/share/fonts/truetype/google-fonts/Poppins-BoldItalic.ttf",
    "/usr/share/fonts/truetype/dejavu/DejaVuSans-BoldOblique.ttf",
    "/usr/share/fonts/truetype/liberation/LiberationSans-BoldItalic.ttf",
    "C:/Windows/Fonts/arialbi.ttf",
    "/Library/Fonts/Arial Bold Italic.ttf",
]


def available() -> bool:
    return os.path.exists(TEMPLATE)


@lru_cache(maxsize=64)
def _font(size: int):
    for p in _FONT_FILES:
        if os.path.exists(p):
            try:
                return ImageFont.truetype(p, size)
            except Exception:
                continue
    return ImageFont.load_default()


def _sig(font, ch):
    """Pixel signature of one glyph (used to spot the empty-box glyph of missing characters)."""
    im = Image.new("L", (96, 96), 0)
    ImageDraw.Draw(im).text((8, 8), ch, font=font, fill=255)
    return im.tobytes() if im.getbbox() else None


@lru_cache(maxsize=256)
def _bad_sigs(font):
    return {_sig(font, c) for c in ("\uffff", "\ue000", "\U0010fffd", "\U000fffff")}


def _clean(text: str, font) -> str:
    """Drop characters the font cannot draw (emoji, fancy symbols) so no empty boxes show."""
    text = unicodedata.normalize("NFKC", str(text))
    bad = _bad_sigs(font)
    out = []
    for ch in text:
        if ch.isspace():
            out.append(" ")
            continue
        try:
            sg = _sig(font, ch)
        except Exception:
            continue
        if sg is not None and sg not in bad:
            out.append(ch)
    return " ".join("".join(out).split()) or "?"


def _fit(text: str, size: int, maxw: int, minsize: int = 14):
    while size > minsize:
        f = _font(size)
        if f.getlength(_clean(text, f)) <= maxw:
            return f
        size -= 2
    return _font(minsize)


# ---------------------------------------------------------------- painting helpers
def _wipe(img, box, src_x: int, src_r: int = None):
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


def _text(img, xy, text, size, fill=WHITE, anchor="mm", maxw=None, glow=None, shadow=True):
    d = ImageDraw.Draw(img)
    f = _fit(text, size, maxw) if maxw else _font(size)
    t = _clean(text, f)
    if glow:
        layer = Image.new("RGBA", img.size, (0, 0, 0, 0))
        ImageDraw.Draw(layer).text(xy, t, font=f, fill=glow + (255,), anchor=anchor)
        layer = layer.filter(ImageFilter.GaussianBlur(7))
        img.paste(layer, (0, 0), layer)
        d = ImageDraw.Draw(img)
    if shadow:
        d.text((xy[0] + 2, xy[1] + 3), t, font=f, fill=(2, 14, 50), anchor=anchor)  # drop shadow
    d.text(xy, t, font=f, fill=fill, anchor=anchor)


def _bar(img, box, frac, fill=(70, 170, 255), rest=(8, 24, 70)):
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


def _ist() -> tuple:
    now = datetime.now(timezone(timedelta(hours=5, minutes=30)))
    return now.strftime("%d %b %Y").upper(), now.strftime("%I:%M %p IST")


def _ov(balls: int) -> str:
    return f"{balls // 6}.{balls % 6}"


# ---------------------------------------------------------------- the picture
def render(d: dict) -> bytes:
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
    img = Image.open(TEMPLATE).convert("RGB")
    inn, overs, balls = d["innings"], d["overs"], d["balls"]
    score, wkts, target = d["score"], d["wkts"], d.get("target")
    total_balls = overs * 6
    left = max(total_balls - balls, 0)
    crr = score * 6 / balls if balls else 0.0

    # ---- top right: status + date ----
    _wipe(img, (905, 88, 1345, 132), 1352)
    _wipe(img, (1440, 72, 1605, 142), 1612)
    status = "FINAL" if d.get("final") else f"LIVE - INN {inn}"
    _text(img, (995, 110), status, 30, anchor="mm", maxw=190)
    ImageDraw.Draw(img).line((1100, 92, 1100, 128), fill=(150, 205, 255), width=3)
    _text(img, (1228, 110), f"AFTER {_ov(balls)} OVERS", 27, anchor="mm", maxw=215)
    day, clock = _ist()
    _text(img, (1522, 92), day, 25, maxw=140)
    _text(img, (1522, 125), clock, 25, maxw=140)

    # ---- left: batting card ----
    _wipe(img, (170, 296, 634, 546), 168, 636)
    sub = f"CHASING {target}" if (inn == 2 and target) else "1ST INNINGS"
    _text(img, (405, 314), sub, 26, fill=SOFT, maxw=300)
    _text(img, (405, 358), d["bat_team"].upper(), 44, maxw=440)
    _text(img, (405, 448), f"{score}/{wkts}", 120, glow=(60, 140, 255), maxw=440)
    _text(img, (405, 527), f"{_ov(balls)} / {overs} OVERS", 25, maxw=300)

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
        _wipe(img, (x0, 554, x1, 626), x0)
        cx = (x0 + x1) // 2
        _text(img, (cx, 568), lab, 21, fill=SOFT, maxw=x1 - x0 - 10)
        _text(img, (cx, 604), val, 40, maxw=x1 - x0 - 10)

    # progress bars (runs vs target / projection, balls bowled)
    goal = target if (inn == 2 and target) else max(round(d.get("proj", 0)), score, 1)
    _wipe(img, (330, 636, 444, 662), 330)
    _text(img, (440, 648), f"{'' if inn == 2 else '~'}{score}/{goal}", 20, anchor="rm")
    _bar(img, (105, 666, 438, 692), score / goal if goal else 0)
    _wipe(img, (690, 636, 794, 662), 690)
    _text(img, (790, 648), f"{balls} / {total_balls}", 20, anchor="rm")
    _bar(img, (468, 666, 788, 692), balls / total_balls if total_balls else 0)

    # ---- bottom left: bowling side ----
    _wipe(img, (172, 758, 832, 856), 826)
    _text(img, (186, 790), d["bowl_team"].upper(), 38, anchor="lm", maxw=330)
    bs = d.get("bowl_score")
    if bs:
        _text(img, (186, 832), f"TARGET {target}" if target else "1ST INNINGS", 22, fill=CYAN, anchor="lm")
        _text(img, (820, 806), f"{bs[0]}/{bs[1]}", 76, anchor="rm", maxw=290)
    else:
        _text(img, (186, 832), "BOWLING", 22, fill=CYAN, anchor="lm")
        _text(img, (820, 806), "YET TO BAT", 44, anchor="rm", maxw=330)

    # ---- right: batting table ----
    _wipe(img, (858, 192, 1205, 230), 1215)
    _text(img, (862, 211), f"BATTING NOW - {d['bat_team'].upper()}", 24, fill=NAVY, anchor="lm", maxw=335, shadow=False)
    cols = [1277, 1351, 1420, 1488, 1565]
    for row, (y, wy) in enumerate(((288, 255), (363, 336))):
        _wipe(img, (850, y - 38, 1612, y + 38), 846)
    ImageDraw.Draw(img).line((850, 327, 1610, 327), fill=(40, 110, 220), width=2)
    bats = d.get("batters") or []
    for i, ycen in enumerate((288, 363)):
        if i >= len(bats):
            continue
        name, runs, b, fo, si, strike = bats[i]
        _text(img, (858, ycen - 12), name.upper() + ("*" if strike else ""), 30, anchor="lm", maxw=380)
        _text(img, (858, ycen + 18), "ON STRIKE" if strike else "NON-STRIKER", 17, fill=CYAN, anchor="lm")
        sr = runs / b * 100 if b else 0
        for cx, v, col in zip(cols, (runs, b, fo, si, f"{sr:.0f}"), (WHITE,) * 4 + (CYAN,)):
            _text(img, (cx, ycen), str(v), 40, fill=col, maxw=80)

    # ---- right: bowling table ----
    _wipe(img, (872, 436, 1195, 472), 1205)
    _text(img, (874, 454), f"BOWLING NOW - {d['bowl_team'].upper()}", 24, fill=NAVY, anchor="lm", maxw=315, shadow=False)
    _wipe(img, (860, 484, 1604, 532), 856)
    bw = d.get("bowler")
    if bw:
        name, bb, runs, w = bw
        eco = runs / (bb / 6) if bb else 0.0
        _text(img, (872, 508), name.upper(), 30, anchor="lm", maxw=330)
        for cx, v in zip((1282, 1361, 1443, 1539), (_ov(bb), runs, w, f"{eco:.2f}")):
            _text(img, (cx, 508), str(v), 34, fill=(WHITE if cx != 1539 else CYAN), maxw=80)
    else:
        _text(img, (1230, 508), "WAITING FOR BOWLER", 36, fill=CYAN, maxw=620)

    # ---- win prediction ----
    _wipe(img, (905, 622, 1220, 748), 902)
    _wipe(img, (1248, 622, 1542, 748), 1242, 1546)
    p = d.get("win_bat")
    if p is None:
        _text(img, (1060, 640), "PROJECTED SCORE", 21, fill=SOFT, maxw=290)
        _text(img, (1060, 702), str(round(d.get("proj", 0))), 70, maxw=290)
        _text(img, (1400, 640), "RUN RATE", 21, fill=SOFT, maxw=290)
        _text(img, (1400, 702), f"{crr:.2f}", 70, fill=CYAN, maxw=290)
        pb = None
    else:
        pb_pct = round(p * 100)
        bo_pct = 100 - pb_pct
        _text(img, (1060, 640), f"{d['bowl_team'].upper()} - BOWLING", 21, fill=SOFT, maxw=290)
        _text(img, (1060, 702), f"{bo_pct}%", 76, maxw=290)
        _text(img, (1400, 640), f"{d['bat_team'].upper()} - BATTING", 21, fill=SOFT, maxw=290)
        _text(img, (1400, 702), f"{pb_pct}%", 76, fill=CYAN, glow=(60, 140, 255), maxw=290)
        pb = bo_pct / 100
    _wipe(img, (898, 752, 1532, 806), 892)
    bx = (905, 760, 1525, 800)
    if pb is None:
        _bar(img, bx, 0)
    else:  # blue = batting side's chance, light = bowling side's chance (on the left)
        _bar(img, bx, 1.0, fill=(40, 120, 255))
        if pb > 0:
            r = (bx[3] - bx[1]) // 2
            wx = bx[0] + max(int((bx[2] - bx[0]) * pb), 2 * r)
            ImageDraw.Draw(img).rounded_rectangle((bx[0], bx[1], wx, bx[3]), r, fill=(225, 240, 255))
            ImageDraw.Draw(img).rounded_rectangle(bx, r, outline=(120, 190, 255), width=2)

    out = io.BytesIO()
    img.save(out, "PNG", optimize=True)
    return out.getvalue()


_SAMPLE = {
    "bat_team": "Midnight Lords", "bowl_team": "Madrista", "innings": 2, "overs": 11, "balls": 24,
    "score": 76, "wkts": 4, "target": 114, "bowl_score": (113, 10),
    "batters": [("Rina", 5, 1, 0, 0, True), ("Cristiano Ronaldo", 4, 1, 1, 0, False)],
    "bowler": None, "win_bat": 0.97, "proj": 150, "wk_left": 5, "final": False,
}

if __name__ == "__main__":
    open("score_preview.png", "wb").write(render(_SAMPLE))
    print("wrote score_preview.png")
