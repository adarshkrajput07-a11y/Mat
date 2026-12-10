"""Matrix Cricket Bot - tournament leaderboard posters: Purple Cap, Orange Cap, MVP Board.

board_png(kind, tour_name, after_match, rows) -> PNG bytes        kind: "purple" | "orange" | "mvp"
rows: up to 10 dicts  {"name": str, "team": str, "v": [a, b, c, d]}   (all values already formatted as text)
   purple: v = [M, BEST "4/4", ECON "4.00", WKTS]
   orange: v = [M, HS, SR, RUNS]
   mvp   : v = [RUNS, WKTS, POM, PTS]      (tour_name / after_match are not shown on the MVP board)
Needs board_purple.png (1046x1503), board_orange.png (1024x1536), board_mvp.png (1024x1536) next to this file.
Self-contained: uses the project's _sans font from match_summary_card if it can be imported, else a bold system font.
"""
import io
import os

from PIL import Image, ImageDraw, ImageFont

HERE = os.path.dirname(os.path.abspath(__file__))
WHITE = (255, 255, 255)
YELLOW = (255, 226, 40)
CYAN = (90, 228, 255)
GOLD = ((255, 244, 130), (255, 168, 0))
LILAC = ((255, 255, 255), (196, 170, 255))
SILVER = ((255, 255, 255), (150, 165, 215))

# cy = vertical centre of each of the 10 rows (measured on the templates)
G = {
    "purple": dict(
        sub="Most wickets", dot=(200, 110, 255), cols=(567, 692, 817), big=950, bigfill=LILAC,
        tcx=340, tmax=520, tsize=74, ty=361, sy=410, nx=182, nmax=305,
        cy=[560, 650, 740, 828, 911, 994, 1076, 1159, 1239, 1316]),
    "orange": dict(
        sub="Most runs", dot=(40, 214, 255), cols=(545, 670, 793), big=930, bigfill=GOLD,
        tcx=335, tmax=500, tsize=70, ty=343, sy=391, nx=168, nmax=305,
        cy=[548, 638, 728, 816, 904, 990, 1078, 1163, 1247, 1332]),
    "mvp": dict(
        nx=200, nmax=490, pts=855, ptsmax=240,
        cy=[522, 613, 703, 790, 880, 967, 1056, 1143, 1230, 1319]),
}


# ------------------------------------------------------------------ helpers ----
def _bold(size):
    try:
        from match_summary_card import _sans
        return _sans(size, 800)
    except Exception:
        pass
    for f in ("/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
              "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"):
        if os.path.exists(f):
            return ImageFont.truetype(f, size)
    return ImageFont.load_default()


def _fit(d, text, size, maxw, minsize=16):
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


def _slant(img, x, y, text, size, fill=WHITE, anchor="lm", k=0.2, grad=None, shadow=(10, 0, 50), bold=2):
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


def _text(d, xy, text, font, fill, anchor="lm", bold=1):
    d.text(xy, text, font=font, fill=fill, anchor=anchor, stroke_width=bold, stroke_fill=fill)


def _save(img):
    out = io.BytesIO()
    img.convert("RGB").save(out, format="PNG", optimize=True)
    return out.getvalue()


# ------------------------------------------------------------------ boards ----
def _cap_png(kind, tour_name, after_match, rows):
    g = G[kind]
    img = Image.open(os.path.join(HERE, f"board_{kind}.png")).convert("RGBA")
    d = ImageDraw.Draw(img)

    # tournament name in the black banner (silver, bold italic)
    tt, tf = _fit(d, str(tour_name).upper(), g["tsize"], g["tmax"], 28)
    _slant(img, g["tcx"], g["ty"], tt, tf.size, anchor="mm", grad=SILVER)

    # "Most wickets  •  after match 10"
    d = ImageDraw.Draw(img)
    f = _bold(31)
    a, b = g["sub"], f"after match {after_match}"
    gap = 30
    wa, wb = d.textlength(a, font=f), d.textlength(b, font=f)
    x = g["tcx"] - (wa + wb + 2 * gap) / 2
    _slant(img, x, g["sy"], a, 31, WHITE, "lm", 0.2, None, (0, 0, 30), 1)
    x += wa + gap
    d = ImageDraw.Draw(img)
    d.ellipse([x - 5, g["sy"] - 5, x + 5, g["sy"] + 5], fill=g["dot"])
    _slant(img, x + gap, g["sy"], b, 31, WHITE, "lm", 0.2, None, (0, 0, 30), 1)

    vf = _bold(38)
    for i, r in enumerate(rows[:10]):
        cy = g["cy"][i]
        d = ImageDraw.Draw(img)
        nt, nf = _fit(d, r["name"], 37, g["nmax"], 18)
        _text(d, (g["nx"], cy - 17), nt, nf, WHITE)
        tt2, tf2 = _fit(d, r.get("team", ""), 25, g["nmax"], 14)
        _text(d, (g["nx"], cy + 19), tt2, tf2, YELLOW)
        for cx, val in zip(g["cols"], r["v"][:3]):
            _text(d, (cx, cy + 1), str(val), vf, WHITE, "mm")
        big = str(r["v"][3])
        _slant(img, g["big"], cy + 1, big, 62 if len(big) < 4 else 50, anchor="mm", grad=g["bigfill"], shadow=(20, 0, 60))
    return _save(img)


def _mvp_png(rows):
    g = G["mvp"]
    img = Image.open(os.path.join(HERE, "board_mvp.png")).convert("RGBA")
    for i, r in enumerate(rows[:10]):
        cy, v = g["cy"][i], r["v"]
        d = ImageDraw.Draw(img)
        nt, nf = _fit(d, r["name"], 40, g["nmax"], 20)
        _text(d, (g["nx"], cy - 17), nt, nf, WHITE)
        # team (yellow)  +  runs / wickets / POM (cyan) on the second line
        team = r.get("team", "")
        stats = f"{v[0]} R  \u2022  {v[1]} W  \u2022  {v[2]} POM"
        sf = _bold(25)
        full = (team + "   |   " if team else "") + stats
        while sf.size > 14 and d.textlength(full, font=sf) > g["nmax"]:
            sf = _bold(sf.size - 1)
        x = g["nx"]
        if team:
            _text(d, (x, cy + 19), team, sf, YELLOW)
            x += d.textlength(team + "   |   ", font=sf)
        _text(d, (x, cy + 19), stats, sf, CYAN)
        pt = str(v[3])
        _slant(img, g["pts"], cy + 1, pt, 62 if len(pt) < 4 else 50, anchor="mm", grad=GOLD, shadow=(20, 0, 60))
    return _save(img)


def board_png(kind: str, tour_name: str, after_match, rows: list) -> bytes:
    if kind == "mvp":
        return _mvp_png(rows)
    return _cap_png(kind, tour_name, after_match, rows)


if __name__ == "__main__":
    P = [("Peter Parker", "panchayat"), ("ihearvoicesinmyhead", "Onlychads X"), ("Shoun #theship", "OnlyChadsX VORTEX"),
         ("Rawana Dhruv", "Midnight Lords"), ("Phantom of earth", "Midnight Lords"), ("Tk", "Onlychads X"),
         ("Chirag chandak [Dc fan+tsfvf]", "Midnight Lords"), ("U J J A L #Wb", "Midnight Lords"),
         ("Yash Jivani", "Onlychads X"), ("Meowth (Aeonian)", "panchayat")]
    pv = [["1", "4/4", "4.00", "4"], ["1", "4/7", "5.25", "4"], ["1", "4/28", "14.00", "4"], ["1", "3/20", "10.00", "3"],
          ["1", "3/17", "12.75", "3"], ["1", "3/28", "14.00", "3"], ["1", "2/12", "12.00", "2"], ["1", "2/14", "14.00", "2"],
          ["1", "2/16", "16.00", "2"], ["1", "2/16", "16.00", "2"]]
    for kind in ("purple", "orange", "mvp"):
        rows = [{"name": n, "team": t, "v": (pv[i] if kind == "purple" else ["1", "39", "243.8", "139"] if kind == "orange"
                                             else ["31", "4", "0", str(131 - i * 9)])} for i, (n, t) in enumerate(P)]
        open(f"demo_{kind}.png", "wb").write(board_png(kind, "MPL S1", 10, rows))
    print("ok")
