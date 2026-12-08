"""Solo Arena player-list image for Matrix Cricket Bot.

    from solo_arena_image import make_solo_arena_image
    buf = make_solo_arena_image(["Ronaldo7", "Thala_Fan", ...])   # BytesIO (PNG) or None on failure

Uses assets/solo_arena_full.png (10 slots, used for MORE than 5 players) and
assets/solo_arena_small.png (5 slots, used for 5 or fewer). Needs only Pillow.
"""
import io
import logging
import os
import re
import unicodedata

from PIL import Image, ImageDraw, ImageFont

_HERE = os.path.dirname(os.path.abspath(__file__))
_DIR = os.path.join(_HERE, "assets")
_SEARCH = [_DIR, _HERE, os.path.join(os.getcwd(), "assets"), os.getcwd()]


def _path(name):
    """Find an asset in assets/ next to this file, or flat beside it, or in the working folder."""
    for d in _SEARCH:
        p = os.path.join(d, name)
        if os.path.exists(p):
            return p
    return os.path.join(_DIR, name)


_NAVY = (12, 22, 105)

# (centre_x, centre_y, max_text_width) for every name slot, in template pixels (1672x941)
_FULL = [(562, y, 450) for y in (490, 563, 637, 710, 783)] + \
        [(1232, y, 450) for y in (490, 563, 637, 710, 783)]
_SMALL = [(905, y, 580) for y in (485, 560, 637, 715, 793)]


def _font(size):
    f = ImageFont.truetype(_path("Montserrat-Italic.ttf"), size)
    try:
        f.set_variation_by_axes([800])  # ExtraBold
    except Exception:
        pass
    return f


def _clean(name):
    # the bundled font is Latin only: drop emoji / other scripts, keep letters, digits, punctuation
    name = unicodedata.normalize("NFKC", name or "")  # fancy bold/italic letters -> plain letters
    name = re.sub(r"[^\u0020-\u007E\u00A0-\u024F]", "", name or "").strip()
    return name or "Player"


def make_solo_arena_image(names):
    try:
        names = [_clean(n) for n in names]
        big = len(names) > 5
        slots = _FULL if big else _SMALL
        img = Image.open(_path("solo_arena_full.png" if big else "solo_arena_small.png")).convert("RGB")
        d = ImageDraw.Draw(img)
        for (cx, cy, maxw), name in zip(slots, names):
            size = 46
            f = _font(size)
            while d.textlength(name, font=f) > maxw and size > 20:
                size -= 2
                f = _font(size)
            if d.textlength(name, font=f) > maxw:  # still too long: cut and add ...
                while len(name) > 3 and d.textlength(name + "...", font=f) > maxw:
                    name = name[:-1]
                name += "..."
            d.text((cx, cy), name, font=f, fill=_NAVY, anchor="mm")
        buf = io.BytesIO()
        img.save(buf, "PNG")
        buf.seek(0)
        buf.name = "solo_arena.png"
        return buf
    except Exception:
        logging.getLogger("cricket").exception("solo_arena_image failed (assets dir: %s)", _DIR)
        return None
