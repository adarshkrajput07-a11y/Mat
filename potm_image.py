"""Player of the Match image for Matrix Cricket Bot.

    from potm_image import make_potm_image
    buf = make_potm_image("MS DHONI", avatar_bytes_or_None)   # BytesIO (JPEG) or None on failure

The player's Telegram profile photo goes in the ring, their name in the plate under it.
Needs potm_template.png (in assets/ or beside this file), Montserrat-Italic.ttf and Pillow.
"""
import io
import logging
import os
import re
import unicodedata

from PIL import Image, ImageChops, ImageDraw, ImageFilter, ImageFont

_HERE = os.path.dirname(os.path.abspath(__file__))
_SEARCH = [os.path.join(_HERE, "assets"), _HERE, os.path.join(os.getcwd(), "assets"), os.getcwd()]

# the photo window of the template (it is slightly oval), in template pixels (1672x941)
_CX, _CY, _RX, _RY = 1256, 389, 272, 249
_CROWN_BOX = (1170, 95, 1385, 165)      # the crown overlaps the top of the window: keep its bright pixels
_PLATE = (1256, 712, 500, 46)           # name plate: centre x, centre y, max width, height
_NAVY = (12, 22, 105)


def _path(name):
    for d in _SEARCH:
        p = os.path.join(d, name)
        if os.path.exists(p):
            return p
    return os.path.join(_SEARCH[0], name)


def _font(size):
    f = ImageFont.truetype(_path("Montserrat-Italic.ttf"), size)
    try:
        f.set_variation_by_axes([800])
    except Exception:
        pass
    return f


def _clean(name):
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
        base = Image.open(_path("potm_template.png")).convert("RGB")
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
        text = _clean(name)
        cx, cy, maxw, ph = _PLATE
        size = 34
        f = _font(size)
        while d.textlength(text, font=f) > maxw - 70 and size > 18:
            size -= 2
            f = _font(size)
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
