"""Matrix Cricket Bot - end-of-tournament award posters (Purple Cap, Orange Cap, MVP).

make_award_png() writes the tournament name on the strip / ribbon and the winner's name on the
plate of one of three poster templates and returns the finished picture as PNG bytes.

The templates sit next to this file:
    award_purple_cap.png   award_orange_cap.png   award_mvp.png
(their "TOURNAMENT NAME" placeholder is already removed, the name plate is empty).

Text is drawn by the bot's own mixed-font helpers (bot._draw_mixed / bot._mixed_width), so any
name works: fancy letters, symbols, Hindi / Arabic / CJK, emoji. The text is made as big and bold
as the strip or plate allows: the font size is reduced step by step until it fits.
"""
import io
import os

from PIL import Image, ImageFilter, ImageOps

HERE = os.path.dirname(os.path.abspath(__file__))

# cx, cy = centre of the text, w / h = the biggest width / capital height that still sits inside
# the strip or plate, angle = tilt in degrees (counter-clockwise).
SPECS = {
    "purple": {
        "file": "award_purple_cap.png",
        "tour": dict(cx=526, cy=498, w=620, h=48, angle=0.0, fill=(12, 0, 22)),
        "name": dict(cx=522, cy=1331, w=620, h=70, angle=0.0,
                     fill=((255, 255, 255), (222, 196, 255)), stroke=((150, 40, 210), 3),
                     glow=((190, 70, 255), 10)),
    },
    "orange": {
        "file": "award_orange_cap.png",
        "tour": dict(cx=527, cy=372, w=600, h=48, angle=3.9, fill=(18, 8, 0)),
        "name": dict(cx=524, cy=1376, w=640, h=54, angle=0.0,
                     fill=((255, 255, 255), (255, 226, 190)), stroke=((205, 90, 0), 3),
                     glow=((255, 130, 20), 10)),
    },
    "mvp": {
        "file": "award_mvp.png",
        "tour": dict(cx=541, cy=281, w=610, h=52, angle=0.0, fill=(18, 10, 0)),
        "name": dict(cx=520, cy=1349, w=600, h=62, angle=0.0,
                     fill=((255, 240, 170), (240, 170, 40)), stroke=((70, 38, 0), 3),
                     glow=((255, 190, 40), 9)),
    },
}

CAP_RATIO = 0.74   # capital height / font size of the bold fonts the bot uses
SHEAR = 0.20       # slant of the letters (a faux italic, like the poster lettering)
MIN_SIZE = 14


def _text_mask(text, size, draw_mixed, mixed_width):
    """White-on-black mask of `text`, slanted, cropped to the letters themselves."""
    width = int(mixed_width(text, size, True)) + size * 2
    height = int(size * 2.4)
    mask = Image.new("L", (width, height), 0)
    draw_mixed(mask, (size, int(size * 0.9)), text, size, True, 255, "l")
    bbox = mask.getbbox()
    if not bbox:
        raise ValueError("nothing could be drawn")
    mask = mask.crop(bbox)
    w, h = mask.size
    slant = int(h * SHEAR) + 2
    # italic: the top of every letter moves to the right
    mask = mask.transform((w + slant, h), Image.AFFINE, (1, SHEAR, -SHEAR * h, 0, 1, 0), Image.BICUBIC)
    return mask.crop(mask.getbbox() or (0, 0, w + slant, h))


def _fit_mask(text, max_w, max_h, draw_mixed, mixed_width):
    """The biggest mask of `text` that fits max_w x max_h (a too long text is cut with an ellipsis)."""
    text = " ".join(str(text).split()).upper() or "-"
    size = max(MIN_SIZE, int(max_h / CAP_RATIO))
    while True:
        mask = _text_mask(text, size, draw_mixed, mixed_width)
        if (mask.width <= max_w and mask.height <= max_h * 1.45) or size <= MIN_SIZE:
            break
        size -= 2
    while mask.width > max_w and len(text) > 4:  # still too wide at the smallest size
        text = text[:-2].rstrip() + "…"
        mask = _text_mask(text, size, draw_mixed, mixed_width)
    return mask


def _gradient(size, top, bottom):
    grad = Image.linear_gradient("L").resize(size)
    return ImageOps.colorize(grad, black=top, white=bottom)


def _put(base, mask, cx, cy, fill, stroke=None, glow=None, angle=0.0, shadow=True):
    pad = 24
    mask = ImageOps.expand(mask, pad, 0)
    if angle:
        mask = mask.rotate(angle, resample=Image.BICUBIC, expand=True)
    w, h = mask.size
    pos = (int(cx - w / 2), int(cy - h / 2))
    if glow:  # soft coloured halo
        (color, radius) = glow
        halo = mask.filter(ImageFilter.MaxFilter(5)).filter(ImageFilter.GaussianBlur(radius))
        halo = halo.point(lambda v: int(v * 0.85))
        base.paste(Image.new("RGB", (w, h), color), pos, halo)
    if shadow:  # drop shadow (not for the dark lettering on the bright strips)
        soft = mask.filter(ImageFilter.GaussianBlur(3)).point(lambda v: int(v * 0.8))
        base.paste(Image.new("RGB", (w, h), (0, 0, 0)), (pos[0] + 3, pos[1] + 5), soft)
    if stroke:
        (color, width) = stroke
        outline = mask.filter(ImageFilter.MaxFilter(width * 2 + 1))
        base.paste(Image.new("RGB", (w, h), color), pos, outline)
    if isinstance(fill[0], tuple):  # (top colour, bottom colour)
        paint = _gradient((w, h), fill[0], fill[1])
    else:
        paint = Image.new("RGB", (w, h), fill)
    base.paste(paint, pos, mask)


def make_award_png(kind, tournament, player, draw_mixed, mixed_width, jpeg=True):
    """kind: 'purple' | 'orange' | 'mvp'. Returns the finished poster as bytes: a JPEG by default (about 5x smaller,
    so Telegram uploads it fast and does not time out), or a PNG with jpeg=False."""
    spec = SPECS[kind]
    base = Image.open(os.path.join(HERE, spec["file"])).convert("RGB")
    t = spec["tour"]
    _put(base, _fit_mask(tournament, t["w"], t["h"], draw_mixed, mixed_width),
         t["cx"], t["cy"], t["fill"], angle=t["angle"], shadow=False)
    n = spec["name"]
    _put(base, _fit_mask(player, n["w"], n["h"], draw_mixed, mixed_width),
         n["cx"], n["cy"], n["fill"], stroke=n["stroke"], glow=n["glow"], angle=n["angle"])
    out = io.BytesIO()
    if jpeg:
        base.save(out, "JPEG", quality=92, optimize=True, subsampling=0)
    else:
        base.save(out, "PNG", optimize=True)
    return out.getvalue()
