"""Matrix Cricket Bot - live score picture (the 'Match Centre' card sent with /score).

The background is score_template.png (the Matrix Cricket Bot artwork with the team names,
scores, overs and target removed). This module writes the live numbers on top of it.
Keep score_template.png and Poppins-Bold.ttf in the same folder as this file.
"""
import io
import os

from PIL import Image, ImageDraw, ImageFilter, ImageFont

HERE = os.path.dirname(os.path.abspath(__file__))
TEMPLATE = os.path.join(HERE, "score_template.png")
FONT_FILES = [os.path.join(HERE, "Poppins-Bold.ttf"),
              "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
              "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
              "C:/Windows/Fonts/arialbd.ttf", "/Library/Fonts/Arial Bold.ttf"]

CX = {"A": 415, "B": 1265}          # centre of each team panel
NAME_Y, TAG_Y, SCORE_Y = 442, 500, 608
SILVER = ((252, 253, 255), (150, 160, 215))   # top -> bottom
GOLD = ((255, 214, 90), (232, 140, 12))
RED = ((255, 70, 60), (215, 10, 18))

_template = None


def available() -> bool:
    return os.path.exists(TEMPLATE)


def _font(size: int):
    for f in FONT_FILES:
        try:
            return ImageFont.truetype(f, size)
        except Exception:
            continue
    try:
        return ImageFont.load_default(size)
    except TypeError:
        return ImageFont.load_default()


def _fit(text, size, max_w):
    """Largest font (<= size) whose text is at most max_w wide."""
    while size > 18:
        f = _font(size)
        if f.getlength(text) <= max_w:
            return f
        size -= 2
    return _font(18)


def _text(img, xy, text, font, colors, anchor="mm", shadow=True, outline=(8, 10, 40)):
    """Gradient-filled text with a dark outline and a soft shadow."""
    W, H = img.size
    mask = Image.new("L", (W, H), 0)
    ImageDraw.Draw(mask).text(xy, text, font=font, fill=255, anchor=anchor)
    box = mask.getbbox()
    if not box:
        return
    x0, y0, x1, y1 = box
    if shadow:
        sh = mask.filter(ImageFilter.GaussianBlur(7)).point(lambda v: int(v * 0.75))
        img.paste(Image.new("RGB", (W, H), (0, 0, 20)), (0, 8), sh)
    if outline:
        ol = mask.filter(ImageFilter.MaxFilter(5))
        img.paste(Image.new("RGB", (W, H), outline), (0, 0), ol)
    grad = Image.new("RGB", (W, H))
    gd = ImageDraw.Draw(grad)
    top, bot = colors
    h = max(1, y1 - y0)
    for y in range(y0, y1 + 1):
        t = (y - y0) / h
        gd.line([(0, y), (W, y)], fill=tuple(int(top[i] + (bot[i] - top[i]) * t) for i in range(3)))
    img.paste(grad, (0, 0), mask)


def _rule(img, x0, x1, y):
    """A thin gold line that fades out at the ends (like the one in the artwork)."""
    d = ImageDraw.Draw(img, "RGBA")
    n = max(1, x1 - x0)
    for x in range(x0, x1):
        t = (x - x0) / n
        a = int(255 * min(1, 4 * t, 4 * (1 - t)))
        d.line([(x, y), (x, y + 1)], fill=(236, 170, 40, a))


def _tag(img, side, label):
    cx = CX[side]
    if not label:
        _rule(img, cx - 235, cx + 235, TAG_Y)
        return
    f = _font(34)
    w = int(f.getlength(label))
    _text(img, (cx, TAG_Y), label, f, GOLD, shadow=False, outline=(40, 20, 0))
    _rule(img, cx - w // 2 - 190, cx - w // 2 - 24, TAG_Y)
    _rule(img, cx + w // 2 + 24, cx + w // 2 + 190, TAG_Y)


def score_png(names, scores, tags, balls, overs, target=None) -> bytes:
    """names/scores/tags are dicts keyed "A"/"B".
    scores[side] = (runs, wickets) or None when that side has not batted yet.
    tags[side]   = "BATTING" / "YET TO BAT" / "WINNER" / None.
    balls = balls bowled in the innings in progress, overs = overs a side.  target = int or None."""
    global _template
    if _template is None:
        _template = Image.open(TEMPLATE).convert("RGB")
    img = _template.copy()
    for side in "AB":
        name = str(names.get(side, f"TEAM {side}")).upper()
        _text(img, (CX[side], NAME_Y), name, _fit(name, 68, 450), SILVER)
        _tag(img, side, tags.get(side))
        sc = scores.get(side)
        txt = f"{sc[0]}/{sc[1]}" if sc else "0/0"
        _text(img, (CX[side], SCORE_Y), txt, _fit(txt, 150, 440), SILVER if sc else ((170, 178, 215), (95, 105, 160)))
    f = _font(76)
    _text(img, (548, 794), f"{balls // 6}.{balls % 6} / {overs}", f, GOLD, anchor="lm", outline=(40, 20, 0))
    _text(img, (1182, 794), str(target) if target else "—", f, RED, anchor="lm", outline=(40, 0, 0))
    out = io.BytesIO()
    img.save(out, format="PNG", optimize=True)
    return out.getvalue()
