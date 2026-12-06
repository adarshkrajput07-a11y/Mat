"""Matrix Cricket Bot - tournament leaderboard posters (1046x1503): Purple Cap, Orange Cap, Best Players.

board_png(kind, tour_name, after_match, rows) -> PNG bytes     kind: "purple" | "orange" | "mvp"
rows: up to 10 dicts  {"name": str, "team": str, "v": [a, b, c, d]}   (all values already formatted as text)
   purple: v = [M, BEST "4/4", ECON "4.00", WKTS]     orange: v = [M, HS, SR, RUNS]     mvp: v = [RUNS, WKTS, POM, PTS]
Needs board_purple.png / board_orange.png / board_mvp.png (the templates) next to this file.
"""
import io
import os

from PIL import Image, ImageDraw

from match_summary_card import _fit2, _sans, _slanted

HERE = os.path.dirname(os.path.abspath(__file__))
WHITE = (240, 244, 255)
YELLOW = (255, 232, 40)
CYAN = (40, 226, 245)
GOLD = ((255, 240, 110), (255, 170, 0))
LILAC = ((255, 255, 255), (190, 170, 255))

G = {
    "purple": dict(
        sub="Most wickets", dot=(200, 110, 255), team=YELLOW, cols=(577, 691, 821), big=972, bigfill=LILAC,
        tx=108, ty=357, tmax=470, tsize=100, sx=332, sy=428,
        nx=189, nmax=352,
        ny=[573, 658, 743, 827, 910, 992, 1074, 1148, 1225, 1308],
        ty_=[610, 692, 778, 861, 943, 1025, 1102, 1180, 1258, 1342],
        vy=[591, 675, 760, 844, 927, 1008, 1088, 1164, 1241, 1325]),
    "orange": dict(
        sub="Most runs", dot=(40, 214, 255), team=YELLOW, cols=(556, 671, 801), big=946, bigfill=GOLD,
        tx=115, ty=333, tmax=440, tsize=100, sx=314, sy=397,
        nx=168, nmax=312,
        ny=[551, 641, 730, 817, 906, 992, 1078, 1160, 1240, 1323],
        ty_=[585, 677, 764, 851, 941, 1027, 1110, 1190, 1272, 1354],
        vy=[568, 659, 747, 834, 923, 1009, 1094, 1175, 1255, 1338]),
    "mvp": dict(
        sub="Most valuable players", dot=WHITE, team=CYAN, cols=(563, 685, 808), big=950, bigfill=GOLD,
        tx=100, ty=296, tmax=400, tsize=76, sx=337, sy=348,
        nx=168, nmax=318,
        ny=[494, 587, 681, 774, 866, 957, 1047, 1137, 1220, 1307],
        ty_=[532, 624, 717, 811, 901, 991, 1082, 1172, 1254, 1337],
        vy=[511, 605, 699, 792, 883, 974, 1065, 1153, 1236, 1320]),
}


def board_png(kind: str, tour_name: str, after_match, rows: list) -> bytes:
    g = G[kind]
    img = Image.open(os.path.join(HERE, f"board_{kind}.png")).convert("RGBA")
    d = ImageDraw.Draw(img)

    # big tournament name (silver, italic)
    tt, tf = _fit2(d, str(tour_name).upper(), lambda s: _sans(s, 800), g["tsize"], g["tmax"], 28)
    _slanted(img, (g["tx"], g["ty"]), tt, tf, WHITE, "lm", 0.2, (10, 0, 50), grad=((255, 255, 255), (150, 165, 215)))
    d = ImageDraw.Draw(img)

    # "Most wickets  •  after match 10"
    f = _sans(33, 700)
    a, b = g["sub"], f"after match {after_match}"
    gap = 34
    tot = d.textlength(a, font=f) + d.textlength(b, font=f) + 2 * gap
    x = g["sx"] - tot / 2
    _slanted(img, (x, g["sy"]), a, f, WHITE, "lm", 0.2, (0, 0, 30))
    x += d.textlength(a, font=f) + gap
    d = ImageDraw.Draw(img)
    d.ellipse([x - 5, g["sy"] - 5, x + 5, g["sy"] + 5], fill=g["dot"])
    _slanted(img, (x + gap, g["sy"]), b, f, WHITE, "lm", 0.2, (0, 0, 30))

    vf = _sans(37, 700)
    for i, r in enumerate(rows[:10]):
        d = ImageDraw.Draw(img)
        nt, nf = _fit2(d, r["name"], lambda s: _sans(s, 700), 38, g["nmax"], 18)
        d.text((g["nx"], g["ny"][i]), nt, font=nf, fill=WHITE, anchor="lm")
        tt2, tf2 = _fit2(d, r.get("team", ""), lambda s: _sans(s, 700), 25, g["nmax"], 14)
        d.text((g["nx"], g["ty_"][i]), tt2, font=tf2, fill=g["team"], anchor="lm")
        for cx, val in zip(g["cols"], r["v"][:3]):
            d.text((cx, g["vy"][i]), str(val), font=vf, fill=WHITE, anchor="mm")
        big = str(r["v"][3])
        bf = _sans(60 if len(big) < 4 else 50, 800)
        _slanted(img, (g["big"], g["vy"][i]), big, bf, WHITE, "mm", 0.2, (20, 0, 60), grad=g["bigfill"])

    out = io.BytesIO()
    img.convert("RGB").save(out, format="PNG", optimize=True)
    return out.getvalue()


if __name__ == "__main__":
    P = [("Peter Parker", "panchayat"), ("ihearvoicesinmyhead", "Onlychads X"), ("Shoun #theship", "OnlyChadsX VORTEX"),
         ("Rawana Dhruv", "Midnight Lords"), ("Phantom of earth", "Midnight Lords"), ("Tk", "Onlychads X"),
         ("Chirag chandak [Dc fan+tsfvf]", "Midnight Lords"), ("U J J A L #Wb", "Midnight Lords"),
         ("Yash Jivani", "Onlychads X"), ("Meowth (Aeonian)", "panchayat")]
    pv = [["1", "4/4", "4.00", "4"], ["1", "4/7", "5.25", "4"], ["1", "4/28", "14.00", "4"], ["1", "3/20", "10.00", "3"],
          ["1", "3/17", "12.75", "3"], ["1", "3/28", "14.00", "3"], ["1", "2/12", "12.00", "2"], ["1", "2/14", "14.00", "2"],
          ["1", "2/16", "16.00", "2"], ["1", "2/16", "16.00", "2"]]
    for kind in ("purple", "orange", "mvp"):
        rows = [{"name": n, "team": t, "v": (pv[i] if kind == "purple" else ["1", "39", "243.8", "39"] if kind == "orange"
                                             else ["31", "4", "0", "131"])} for i, (n, t) in enumerate(P)]
        open(f"demo_{kind}.png", "wb").write(board_png(kind, "MPL S1", 10, rows))
    print("ok")
