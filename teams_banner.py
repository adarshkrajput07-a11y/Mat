"""Matrix Cricket Bot - /teams banner.

teams_png()                 -> the banner exactly as designed (normal team match)
teams_png("MI", "CSK")      -> the same banner, "TEAM A" / "TEAM B" replaced by the real team names
                               (tournament match)
Results are cached, so a tournament pair is only drawn once.
"""
import io
import os
from functools import lru_cache

# cv2 / numpy / Pillow are only imported when a tournament banner is drawn, so the plain banner of a
# normal team match never depends on them.

_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "assets")
BANNER = next((p for p in (os.path.join(_DIR, "teams_banner.png"),
                           os.path.join(os.path.dirname(_DIR), "teams_banner.png"),
                           os.path.join(os.path.dirname(_DIR), "assets", "teams_banner.png"))
               if os.path.exists(p)), os.path.join(_DIR, "teams_banner.png"))
_ROOT = os.path.dirname(os.path.abspath(__file__))
_FONTS = [os.path.join(d, f) for f in ("Poppins-Bold.ttf", "Poppins-Bold (1).ttf", "Poppins-Bold__1_.ttf", "Poppins-BoldItalic.ttf")
          for d in (_ROOT, _DIR, os.path.join(_ROOT, "fonts"))]
_FONTS += ["/usr/share/fonts/truetype/google-fonts/Poppins-Bold.ttf",
           "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"]

# Text area of each shield (x0, y0, x1, y1) in the 1672x941 banner, and the glow colour
# "wipe" = where the old lettering sits, "text" = where the new name goes
_SHIELDS = {"A": {"wipe": (238, 526, 442, 756), "text": (232, 560, 468, 740), "glow": (70, 150, 255)},
            "B": {"wipe": (1240, 526, 1438, 756), "text": (1222, 560, 1452, 740), "glow": (170, 90, 255)}}


def _font(size):
    from PIL import ImageFont
    for p in _FONTS:
        if os.path.exists(p):
            try:
                return ImageFont.truetype(p, size)
            except OSError:
                pass
    return ImageFont.load_default()


def banner_bytes() -> bytes:
    with open(BANNER, "rb") as f:
        return f.read()


def _wipe(img, box):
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


def _fit(draw, text, w, h, max_lines=3):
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
        f = _font(size)
        lh = int(size * 1.15)
        fits = [ln for ln in splits
                if lh * len(ln) <= h and max(draw.textlength(x, font=f) for x in ln) <= w]
        if fits:  # prefer the most balanced split (shortest longest line)
            best = min(fits, key=lambda ln: max(draw.textlength(x, font=f) for x in ln))
            return size, best, f, lh
    f = _font(18)
    return 18, [text[:14]], f, 22


def _draw_name(img, text: str, box, glow):
    from PIL import Image, ImageDraw, ImageFilter
    x0, y0, x1, y1 = box
    w, h = x1 - x0, y1 - y0
    cx, cy = (x0 + x1) // 2, (y0 + y1) // 2
    probe = ImageDraw.Draw(img)
    size, lines, font, lh = _fit(probe, text.upper(), w, h)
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
def _render(a_name: str, b_name: str) -> bytes:
    from PIL import Image
    img = Image.open(BANNER).convert("RGB")
    for side, name in (("A", a_name), ("B", b_name)):
        sh = _SHIELDS[side]
        img = _wipe(img, sh["wipe"])
        img = _draw_name(img, name, sh["text"], sh["glow"])
    buf = io.BytesIO()
    img.save(buf, "PNG", optimize=True)
    return buf.getvalue()


def teams_png(a_name: str = None, b_name: str = None) -> bytes:
    """Plain banner when no names are given, else the banner carrying the two team names."""
    if not a_name or not b_name:
        return banner_bytes()
    try:
        return _render(a_name.strip(), b_name.strip())
    except Exception:  # cv2 / numpy missing or the drawing failed: still send the plain banner
        import logging
        logging.getLogger("cricket").exception("tournament teams banner failed, sending the plain one")
        return banner_bytes()
