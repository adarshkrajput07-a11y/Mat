"""Matrix Cricket Bot - Telegram Mini App + disk backup (this file also holds what used to be persist.py:
restore_if_missing / signature / build_zip / BACKUP_NAME - see the last section).

Matrix Cricket Bot - Telegram Mini App (live matches, tournament, clubs, squads, player profiles).

Serves one HTTPS page (index.html) plus a small JSON API from the same process as the bot.
Pure standard library: no extra packages.

Set in your .env:
    MINIAPP_URL=https://your-public-https-address      # required - where Telegram opens the app
    PORT=8080                                          # the port your host gives you (Render/Railway set it)
    MINIAPP_SHORTNAME=app                              # optional - the short name you gave in BotFather /newapp
"""
import hashlib
import hmac
import html
import inspect
import io
import json
import logging
import mimetypes
import os
import re
import sqlite3
import tempfile
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
from datetime import datetime, timedelta, timezone

from telegram import InlineKeyboardButton, InlineKeyboardMarkup, Update, WebAppInfo
from telegram.constants import ParseMode
from telegram.ext import CallbackQueryHandler, CommandHandler, ContextTypes
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

log = logging.getLogger("cricket.miniapp")
HERE = os.path.dirname(os.path.abspath(__file__))
CFG = {"token": "", "url": "", "port": 8080, "short": "", "dev": False, "T": None, "B": None, "C": None, "username": ""}
_LOGOS = {}  # (tour, team) -> (bytes, content type)


# ------------------------------------------------------------------ Telegram login check
def verify_init_data(init_data, token, max_age=86400):
    """Checks the signed data Telegram gives the page. -> the user dict, or None if it is fake/old."""
    try:
        pairs = dict(urllib.parse.parse_qsl(init_data, keep_blank_values=True))
        got = pairs.pop("hash", "")
        check = "\n".join(f"{k}={v}" for k, v in sorted(pairs.items()))
        secret = hmac.new(b"WebAppData", token.encode(), hashlib.sha256).digest()
        want = hmac.new(secret, check.encode(), hashlib.sha256).hexdigest()
        if not got or not hmac.compare_digest(got, want):
            return None
        if time.time() - int(pairs.get("auth_date", "0")) > max_age:
            return None
        return json.loads(pairs.get("user", "{}"))
    except Exception:
        return None


# ------------------------------------------------------------------ data for the page
def _row(t, r, pos, qn, stage):
    tm = t["teams"][r["tid"]]
    return {"pos": pos, "tid": r["tid"], "name": tm["name"], "code": tm["code"], "p": r["p"], "w": r["w"],
            "l": r["l"], "t": r["t"], "pts": r["pts"], "nrr": round(r["nrr"], 3),
            "form": CFG["T"]._form(t, r["tid"], stage), "q": pos <= qn}


def _tables(t):
    T, out = CFG["T"], []
    for gname, tids in t.get("groups", {}).items():
        qn = T._qual_count(t, len(tids))
        out.append({"name": f"Group {gname}", "key": gname, "stage": "group",
                    "rows": [_row(t, r, i, qn, "group") for i, r in enumerate(T.ranked(t, tids, "group"), 1)]})
    sup = t.get("super")
    if sup and sup.get("teams"):
        tids = sup["teams"]
        out.append({"name": f"Super {len(tids)}", "key": "SUPER", "stage": "super",
                    "rows": [_row(t, r, i, 4, "super") for i, r in enumerate(T.ranked(t, tids, "super"), 1)]})
    return out


def _caps(t):
    T = CFG["T"]
    tot = list(T.player_totals(t).values())
    orange = sorted((a for a in tot if a["runs"] > 0), key=lambda a: (-a["runs"], a["balls"]))[:10]
    purple = sorted((a for a in tot if a["wkts"] > 0), key=lambda a: (-a["wkts"], a["rc"], a["bb"]))[:10]
    code = lambda a: t["teams"][a["tid"]]["code"]
    return {
        "orange": [{"name": a["name"], "code": code(a), "runs": a["runs"], "inn": a["inn"], "hs": a["hs"],
                    "sr": round(a["runs"] * 100 / a["balls"], 1) if a["balls"] else 0} for a in orange],
        "purple": [{"name": a["name"], "code": code(a), "wkts": a["wkts"], "ov": f"{a['bb'] // 6}.{a['bb'] % 6}",
                    "eco": round(a["rc"] * 6 / a["bb"], 2) if a["bb"] else 0, "best": f"{a['bw']}/{a['br']}"}
                   for a in purple]}


def tour_payload(t, uid=None):
    T = CFG["T"]
    teams, mine = [], None
    tot = {(a["tid"], a["name"]): a for a in T.player_totals(t).values()}
    for tid, tm in t["teams"].items():
        if uid and any(p["uid"] == uid for p in tm["players"]):
            mine = tid
        group = next((g for g, ids in t.get("groups", {}).items() if tid in ids), "")
        teams.append({"id": tid, "name": tm["name"], "code": tm["code"], "group": group,
                      "out": bool(tm.get("out")), "logo": bool(tm.get("logo", "").startswith("photo:")),
                      "players": [{"uid": p["uid"], "name": p["name"], "cap": p["uid"] == tm.get("cap"),
                                   "vc": p["uid"] == tm.get("vc"),
                                   "r": tot.get((tid, p["name"]), {}).get("runs", 0),
                                   "w": tot.get((tid, p["name"]), {}).get("wkts", 0)} for p in tm["players"]]})
    matches = []
    for m in t["matches"]:
        res = m.get("res") if m["status"] == "done" else None
        a, b = t["teams"][m["a"]], t["teams"][m["b"]]
        matches.append({"no": m["no"], "stage": m.get("stage", "group"), "title": T.mtitle(m).title(),
                        "a": {"id": m["a"], "name": a["name"], "code": a["code"]},
                        "b": {"id": m["b"], "name": b["name"], "code": b["code"]},
                        "status": m["status"], "ts": m.get("ts"),
                        "when": T.fmt_ts(m["ts"], t["rules"]["tz"]) if m.get("ts") else "",
                        "venue": T._vtitle(t, m["venue"]) if m.get("venue") else "",
                        "result": res["text"] if res else "", "winner": res["winner"] if res else None})
    r = t["rules"]
    return {"id": t["id"], "name": t["name"], "phase": t.get("phase", "group"), "tz": r["tz"], "now": time.time(),
            "rules": {"overs": r["overs"], "playing": r["playing"], "impact": bool(r.get("impact")),
                      "rebat": bool(r.get("rebat"))},
            "tables": _tables(t), "teams": teams, "matches": matches, "caps": _caps(t), "mine": mine}


def match_card_payload(t, no):
    """Full scorecard of one finished tournament match (None if it isn't finished / doesn't exist)."""
    T = CFG["T"]
    m = next((x for x in t["matches"] if x["no"] == no), None)
    if not m or m["status"] != "done" or not m.get("res"):
        return None
    res, card = m["res"], m.get("card")
    ov = lambda b: f"{b // 6}.{b % 6}"
    sides = []
    for key, opp in (("a", "b"), ("b", "a")):
        tm = t["teams"][m[key]]
        r = res.get(key) or {}
        bat, dnb, bowl = [], [], []
        if card:
            for p in card[key]:
                if p["bat"]:
                    bat.append({"uid": p["uid"], "name": p["name"], "r": p["runs"], "b": p["balls"], "f": p["fours"],
                                "s": p["sixes"], "sr": round(p["runs"] * 100 / p["balls"], 1) if p["balls"] else 0})
                else:
                    dnb.append(p["name"])
            for p in card[opp]:  # the other team bowled at this innings
                if p["bb"]:
                    bowl.append({"uid": p["uid"], "name": p["name"], "ov": ov(p["bb"]), "r": p["rc"], "w": p["wkts"],
                                 "eco": round(p["rc"] * 6 / p["bb"], 2)})
            bowl.sort(key=lambda x: (-x["w"], x["r"]))
        sides.append({"id": m[key], "name": tm["name"], "code": tm["code"], "score": r.get("score", 0),
                      "wkts": r.get("wkts", 0), "ov": ov(r.get("balls", 0)), "bat": bat, "dnb": dnb, "bowl": bowl})
    return {"no": m["no"], "title": T.mtitle(m).title(), "stage": m.get("stage", "group"),
            "venue": T._vtitle(t, m["venue"]) if m.get("venue") else "",
            "when": T.fmt_ts(m["ts"], t["rules"]["tz"]) if m.get("ts") else "",
            "result": res.get("text", ""), "winner": res.get("winner"), "walkover": bool(res.get("walkover")),
            "potm": (card or {}).get("potm_name", ""), "potm_uid": (card or {}).get("potm"),
            "detail": bool(card), "teams": sides}


def _safe(fn, *a):
    for _ in range(3):  # the bot may be editing the data at that instant
        try:
            return fn(*a)
        except RuntimeError:
            time.sleep(0.05)
    return fn(*a)


def tour_list():
    T = CFG["T"]
    return [{"id": t["id"], "name": t["name"], "phase": t.get("phase", "group"), "teams": len(t["teams"]),
             "done": sum(1 for m in t["matches"] if m["status"] == "done"), "total": len(t["matches"])}
            for t in T.DB["items"].values()]


# ------------------------------------------------------------------ team logos (kept server-side: the token never leaves)
def _logo(tour_id, team_id):
    key = (tour_id, team_id)
    if key in _LOGOS:
        return _LOGOS[key]
    t = CFG["T"].DB["items"].get(str(tour_id))
    tm = t and t["teams"].get(team_id)
    val = tm.get("logo", "") if tm else ""
    if not val.startswith("photo:"):
        return None
    fid = val.split(":", 1)[1]
    base = f"https://api.telegram.org/bot{CFG['token']}"
    with urllib.request.urlopen(f"{base}/getFile?file_id={urllib.parse.quote(fid)}", timeout=10) as r:
        path = json.load(r)["result"]["file_path"]
    with urllib.request.urlopen(f"https://api.telegram.org/file/bot{CFG['token']}/{path}", timeout=15) as r:
        data = r.read()
    if len(_LOGOS) > 300:
        _LOGOS.clear()
    _LOGOS[key] = (data, mimetypes.guess_type(path)[0] or "image/jpeg")
    return _LOGOS[key]


# ------------------------------------------------------------------ clubs (club_mode.py)
def clubs_payload(user):
    """Everything the Clubs tab needs: the table, every club with its squad, the fixtures and the fees."""
    C = CFG.get("C")
    data = getattr(C, "DB", None) if C else None
    if not data or not data.get("clubs"):
        return {"on": False}
    uid = (user or {}).get("id")
    ranked = C.ranked()
    fees = {k: C.fee(k) for k in ("own", "join", "change", "max")}
    clubs = []
    for i, c in enumerate(ranked, 1):
        mem = sorted(c["members"].items(), key=lambda kv: (-kv[1]["r"], -kv[1]["w"], kv[1]["n"]))
        clubs.append({
            "id": c["id"], "name": C.plain(c["name"]), "code": c["code"], "rank": i,
            "owner": {"uid": c["owner"], "name": c["owner_name"]} if c["owner"] else None,
            "n": len(mem), "max": fees["max"],
            "p": c["p"], "w": c["w"], "l": c["l"], "t": c["t"], "pts": c["pts"], "runs": c["runs"], "wkts": c["wkts"],
            "logo": (c.get("logo") or "").startswith("photo:"),
            "me": uid is not None and str(uid) in c["members"],
            "mine_owner": uid is not None and c["owner"] == uid,
            "members": [{"uid": int(u), "name": m["n"], "r": m["r"], "w": m["w"], "owner": str(c["owner"]) == u}
                        for u, m in mem]})
    ref = lambda cid: {"id": cid, "code": C.cname(cid), "name": (lambda x: C.plain(x["name"]) if x else "?")(C.by_id(cid))}
    matches = []
    for m in sorted(data["matches"], key=lambda m: m["no"]):
        if not C.by_id(m["a"]) or not C.by_id(m["b"]):
            continue
        res = m.get("res") if m["status"] == "done" else None
        sc = {res["a"]["club"]: res["a"], res["b"]["club"]: res["b"]} if res else {}
        score = lambda cid: f"{sc[cid]['score']}/{sc[cid]['wkts']}" if cid in sc else ""
        matches.append({"no": m["no"], "a": ref(m["a"]), "b": ref(m["b"]), "status": m["status"], "ts": m.get("ts"),
                        "when": C.fmt_ts(m["ts"]) if m.get("ts") else "",
                        "venue": C.vtitle(m["venue"]) if m.get("venue") else "",
                        "result": res["text"] if res else "", "winner": res["winner"] if res else None,
                        "sa": score(m["a"]), "sb": score(m["b"])})
    cl, bats, bowl = C.month_leaders()
    month = {"label": C._month_label(data["season"]["month"]), "ends": C._next_month_ts(),
             "clubs": [{"id": cid, "code": C._ccode(cid), "pts": x["pts"], "p": x["p"], "w": x["w"]}
                       for cid, x in cl[:3]],
             "bat": [{"uid": int(u), "name": e["n"], "code": C._ccode(e["c"]), "v": e["r"]} for u, e in bats[:3]],
             "bowl": [{"uid": int(u), "name": e["n"], "code": C._ccode(e["c"]), "v": e["w"]} for u, e in bowl[:3]]}
    awards = [{"label": C._month_label(a["month"]), "club": a["club"], "batter": a["batter"], "bowler": a["bowler"],
               "paid": a["paid"]} for a in reversed(data.get("awards", [])[-3:])]
    return {"on": True, "now": time.time(), "fees": fees, "prizes": dict(data.get("prizes") or {}), "month": month,
            "awards": awards, "rule": {"win": C.PTS_WIN, "tie": C.PTS_TIE},
            "rules": dict(data.get("rules") or {}),
            "clubs": clubs, "matches": matches}


def _club_logo(cid):
    c = CFG["C"].DB["clubs"].get(cid)
    val = (c or {}).get("logo") or ""
    if not val.startswith("photo:"):
        return None
    fid = val.split(":", 1)[1]
    key = ("club", cid, fid)  # the file id is part of the key, so a new logo shows up at once
    if key in _LOGOS:
        return _LOGOS[key]
    base = f"https://api.telegram.org/bot{CFG['token']}"
    with urllib.request.urlopen(f"{base}/getFile?file_id={urllib.parse.quote(fid)}", timeout=10) as r:
        path = json.load(r)["result"]["file_path"]
    with urllib.request.urlopen(f"https://api.telegram.org/file/bot{CFG['token']}/{path}", timeout=15) as r:
        data = r.read()
    if len(_LOGOS) > 300:
        _LOGOS.clear()
    _LOGOS[key] = (data, mimetypes.guess_type(path)[0] or "image/jpeg")
    return _LOGOS[key]


def bold_text(text: str) -> str:
    """Telegram buttons can't be formatted, so 'bold' is done with the Unicode bold letters (A-Z, a-z, 0-9)."""
    out = []
    for ch in text:
        if "A" <= ch <= "Z":
            out.append(chr(0x1D5D4 + ord(ch) - 65))
        elif "a" <= ch <= "z":
            out.append(chr(0x1D5EE + ord(ch) - 97))
        elif "0" <= ch <= "9":
            out.append(chr(0x1D7EC + ord(ch) - 48))
        else:
            out.append(ch)
    return "".join(out)


def open_button(**kw):
    """The 'open the mini app' button (pass url=... or web_app=...). Label and colour come from
    MINIAPP_BUTTON_TEXT and MINIAPP_BUTTON_STYLE (success = green, primary = blue, danger = red, none = plain).
    Colours need a recent Telegram app; older ones just show the plain button."""
    from telegram import InlineKeyboardButton
    label = os.getenv("MINIAPP_BUTTON_TEXT", "").strip() or "🏏 Open Matrix Cricket"
    if os.getenv("MINIAPP_BUTTON_BOLD", "1").strip().lower() not in ("0", "false", "no"):
        label = bold_text(label)
    style = os.getenv("MINIAPP_BUTTON_STYLE", "success").strip().lower()
    if style not in ("success", "primary", "danger"):
        return InlineKeyboardButton(label, **kw)
    try:
        return InlineKeyboardButton(label, style=style, **kw)  # python-telegram-bot 22.7+
    except TypeError:
        return InlineKeyboardButton(label, api_kwargs={"style": style}, **kw)


def app_link(username, param=""):
    """Link that opens the mini app directly (never just the bot's DM).
    With MINIAPP_SHORTNAME (BotFather /newapp) it is https://t.me/<bot>/<short>?startapp=...
    Without it, it is the bot's MAIN mini app link https://t.me/<bot>?startapp=...
    (set it in BotFather: /mybots -> your bot -> Bot Settings -> Configure Mini App)."""
    if CFG["short"]:
        return f"https://t.me/{username}/{CFG['short']}" + (f"?startapp={param}" if param else "")
    return f"https://t.me/{username}?startapp={param or 'home'}"


# ------------------------------------------------------------------ live games, player profiles, leaderboards
def live_markup(username, chat_id):
    """Inline button for the live scoreboard. Telegram only allows web-app buttons in private chats,
    so groups get a direct link to the mini app (needs MINIAPP_SHORTNAME from BotFather /newapp)."""
    if not (CFG["url"] and CFG["short"] and username):
        return None
    from telegram import InlineKeyboardButton, InlineKeyboardMarkup
    link = app_link(username, f"live{abs(chat_id)}")
    return InlineKeyboardMarkup([[InlineKeyboardButton("📲 See live scoring", url=link)]])


def live_payload():
    """Every match being played in the bot right now (team, solo, 1v1, tournament)."""
    B, out = CFG["B"], []
    for cid, g in list(B.tgames.items()):
        try:
            play = g.state in B.PLAY_STATES
            if not play and not g.players:
                continue
            inn = {}
            for t in "AB":
                r = B._team_innings(g, t) if play else None
                inn[t] = {"s": r[0], "w": r[1], "b": r[2]} if r else None
            st, bw = g.players.get(g.striker), g.players.get(g.bowler)
            teams = {t: [{"n": g.players[u].name, "r": g.players[u].runs, "b": g.players[u].balls,
                          "bat": bool(g.players[u].batted), "out": u in g.out, "st": u == g.striker,
                          "ns": u == g.non_striker, "bw": u == g.bowler, "w": g.players[u].wickets,
                          "rc": g.players[u].runs_conceded, "bb": g.players[u].balls_bowled}
                         for u in g.teams[t] if u in g.players] for t in "AB"}
            out.append({"id": cid, "kind": "team", "teams": teams, "log": list(reversed(getattr(g, "log", [])))[:80], "status": "live" if play else "setup", "title": g.chat_title or "Team match",
                        "overs": g.overs, "innings": g.innings, "bat": g.bat, "inn": inn, "target": g.target,
                        "n": {t: len(g.teams[t]) for t in "AB"},
                        "striker": {"n": st.name, "r": st.runs, "b": st.balls} if st and play else None,
                        "bowler": {"n": bw.name, "w": bw.wickets, "r": bw.runs_conceded} if bw and play else None,
                        "tour": list(g.tour) if g.tour else None})
        except Exception:
            log.exception("live team payload")
    for cid, g in list(B.games.items()):
        try:
            if g.state not in B.SOLO_LIVE:
                continue
            ps = sorted(g.players.values(), key=lambda p: -p.runs)
            bat = g.players.get(g.order[g.bat_idx]) if g.bat_idx < len(g.order) else None
            out.append({"id": cid, "kind": "solo", "status": "live", "duel": bool(g.duel), "title": g.chat_title or "Solo match",
                        "bat": bat.name if bat else "",
                        "rows": [{"n": p.name, "r": p.runs, "b": p.balls, "w": p.wickets} for p in ps],
                        "log": list(reversed(getattr(g, "log", [])))[:80],
                        "count": len(ps), "runs": sum(p.runs for p in ps)})
        except Exception:
            log.exception("live solo payload")
    return out


# ------------------------------------------------------------------ live auction
def auction_markup(chat_id):
    """'Watch live' button under the lot message in the auction group (opens the mini app)."""
    if not (CFG["url"] and CFG["username"]):
        return None
    from telegram import InlineKeyboardButton, InlineKeyboardMarkup
    link = app_link(CFG["username"], f"auction{abs(chat_id)}")
    return InlineKeyboardMarkup([[InlineKeyboardButton("📺 Watch live auction", url=link)]])


def _person(name, username):
    return name or (f"@{username}" if username else "")


def auction_payload(chat=None):
    """Every auction that is set up or running (or the one for `chat`), with the lot on the block,
    the leading bid, the countdown, every team's purse / squad and the latest activity."""
    A = CFG["B"].auction_mode
    out = []
    if not A:
        return out
    for cid, a in list(A.AUCTIONS.items()):
        if chat and abs(cid) != abs(chat):
            continue
        if not chat and a.status == "finished" and not a.teams:
            continue
        cur = a.current
        lead = a.teams.get(a.bidder) if a.bidder else None
        left = None
        if cur and a.status == "running" and a.bid_timer:
            left = max(0, int(a.bid_timer - (time.time() - a.bid_at))) if a.bid_at else a.bid_timer
        sets = a.sets or []
        s = sets[a.set_idx] if sets and a.set_idx < len(sets) else None
        teams = []
        for t in a.teams.values():
            teams.append({
                "name": t.name, "code": t.code, "captain": _person(t.manager_name, t.manager_username),
                "vc": _person(t.vc_name, t.vc_username), "purse": t.budget, "spent": a.budget - t.budget,
                "squad": len(t.squad), "size": a.squad_size, "lead": bool(lead is t),
                "players": [{"n": p.get("name", ""), "role": A.norm_role(p), "price": price} for p, price in t.squad]})
        out.append({
            "id": cid, "title": a.title, "status": a.status, "now": time.time(),
            "cur": ({"name": cur["name"], "username": cur.get("username", ""), "uid": cur.get("uid"),
                     "role": A.ROLE_PLAIN.get(A.norm_role(cur), "Player"), "base": cur["base"],
                     "note": cur.get("note", "")} if cur else None),
            "bid": a.bid, "by": a.bidder_by,
            "leader": {"name": lead.name, "code": lead.code} if lead else None,
            "left": left, "timer": a.bid_timer,
            "set": ({"name": s["name"], "lot": s["total"] - len(s["queue"]), "total": s["total"]} if s else None),
            "counts": {"teams": len(a.teams), "players": len(a.players), "unsold": len(a.unsold),
                       "sold": sum(len(t.squad) for t in a.teams.values())},
            "teams": teams, "feed": list(reversed(a.feed))[:30]})
    return out


def _profile(r, rows):
    if not r or not r.get("matches"):
        return None
    B = CFG["B"]
    lvl, cur = r["xp"] // 1000 + 1, r["xp"] % 1000
    tier = next(t for lim, t in B.TIERS if lvl < lim)
    bat_s, bowl_s = r["runs"], r["wkts"] * 8
    if min(bat_s, bowl_s) and max(bat_s, bowl_s) / min(bat_s, bowl_s) < 2:
        role = "All Rounder"
    else:
        role = "Batter" if bat_s >= bowl_s else "Bowler"
    rk = lambda k: 1 + sum(1 for x in rows if x.get(k, 0) > r.get(k, 0)) if r.get(k) else None
    return {"name": r.get("name") or "Player", "lvl": lvl, "xp": cur, "tier": tier, "role": role, "gems": r["gems"],
            "bat": {"runs": r["runs"], "inn": r["innings"], "avg": round(r["runs"] / r["innings"], 1) if r["innings"] else 0,
                    "sr": round(r["runs"] / r["balls"] * 100, 1) if r["balls"] else 0, "hs": r["hs"],
                    "f4": r["fours"], "f6": r["sixes"], "f50": r["fifties"], "f100": r["hundreds"], "duck": r["ducks"]},
            "bowl": {"wkts": r["wkts"], "eco": round(r["conceded"] * 6 / r["bowl_balls"], 1) if r["bowl_balls"] else 0,
                     "best": f"{r['best_w']}/{r['best_r']}", "ht": r["hattricks"]},
            "car": {"m": r["matches"], "w": r["wins"], "wr": round(r["wins"] / r["matches"] * 100),
                    "orange": r["orange"], "purple": r["purple"], "potm": r["potm"]},
            "form": list(r.get("form") or ""),
            "rank": {"runs": rk("runs"), "wkts": rk("wkts"), "of": len(rows)}}


def me_payload(user):
    B = CFG["B"]
    uid = user.get("id")
    name = " ".join(x for x in (user.get("first_name"), user.get("last_name")) if x) or user.get("username") or "Player"
    try:
        rows = B.STORE.all_stats()
        r = B.STORE.get_stats(uid) if uid else None
    except Exception:
        log.exception("stats read")
        rows, r = [], None
    return {"uid": uid, "name": name, "first": user.get("first_name") or name, "stats": _profile(r, rows)}


def player_payload(uid):
    B = CFG["B"]
    rows = B.STORE.all_stats()
    p = _profile(B.STORE.get_stats(uid), rows)
    return {"uid": uid, "stats": p}


def leaders_payload():
    rows = CFG["B"].STORE.all_stats()

    def top(k):
        return [{"uid": r.get("uid"), "name": r.get("name") or "Player", "v": r[k]}
                for r in sorted((x for x in rows if x.get(k)), key=lambda x: -x[k])[:10]]
    return {"players": len(rows), "runs": top("runs"), "wkts": top("wkts"), "sixes": top("sixes"), "hs": top("hs")}


def _avatar(uid):
    key = ("u", uid)
    if key in _LOGOS:
        return _LOGOS[key]
    base = f"https://api.telegram.org/bot{CFG['token']}"
    with urllib.request.urlopen(f"{base}/getUserProfilePhotos?user_id={uid}&limit=1", timeout=10) as r:
        ph = json.load(r)["result"]["photos"]
    if not ph:
        _LOGOS[key] = None
        return None
    fid = ph[0][0]["file_id"]  # the smallest size is plenty for an avatar
    with urllib.request.urlopen(f"{base}/getFile?file_id={urllib.parse.quote(fid)}", timeout=10) as r:
        path = json.load(r)["result"]["file_path"]
    with urllib.request.urlopen(f"https://api.telegram.org/file/bot{CFG['token']}/{path}", timeout=15) as r:
        data = r.read()
    _LOGOS[key] = (data, "image/jpeg")
    return _LOGOS[key]


# ------------------------------------------------------------------ HTTP server
class Handler(BaseHTTPRequestHandler):
    server_version = "MatrixMini/1.0"

    def log_message(self, *a):  # keep the bot log quiet
        pass

    def _send(self, code, body, ctype="application/json", cache="no-store"):
        if isinstance(body, (dict, list)):
            body = json.dumps(body, ensure_ascii=False).encode()
        elif isinstance(body, str):
            body = body.encode()
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Cache-Control", cache)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        try:
            self._route()
        except Exception:
            log.exception("mini app request failed")
            try:
                self._send(500, {"error": "server error"})
            except Exception:
                pass

    def _user(self):
        if CFG["dev"]:
            return {"id": 0}
        return verify_init_data(self.headers.get("X-Init-Data", ""), CFG["token"])

    def _route(self):
        path = urllib.parse.urlparse(self.path).path.rstrip("/") or "/"
        if path in ("/", "/index.html"):
            with open(os.path.join(HERE, "index.html"), "rb") as f:
                page = f.read()
            self._send(200, page, "text/html; charset=utf-8", "no-cache")
        elif path == "/healthz":
            self._send(200, {"ok": True})
        elif path.startswith("/logo/"):
            try:
                _, _, tid, team = path.split("/", 3)
                got = _logo(int(tid), team)
            except Exception:
                got = None
            if got:
                self._send(200, got[0], got[1], "public, max-age=3600")
            else:
                self._send(404, {"error": "no logo"})
        elif path == "/bg":  # your own cricket background: put bg.jpg (or .png/.webp) next to miniapp.py
            for n in ("bg.jpg", "bg.jpeg", "bg.png", "bg.webp"):
                fp = os.path.join(HERE, n)
                if os.path.isfile(fp):
                    with open(fp, "rb") as f:
                        self._send(200, f.read(), mimetypes.guess_type(fp)[0] or "image/jpeg", "public, max-age=600")
                    break
            else:
                self._send(404, {"error": "no background"})
        elif path.startswith("/clublogo/"):
            try:
                got = _club_logo(path.rsplit("/", 1)[-1])
            except Exception:
                got = None
            if got:
                self._send(200, got[0], got[1], "public, max-age=600")
            else:
                self._send(404, {"error": "no logo"})
        elif path.startswith("/avatar/"):
            try:
                got = _avatar(int(path.rsplit("/", 1)[-1]))
            except Exception:
                got = None
            if got:
                self._send(200, got[0], got[1], "public, max-age=3600")
            else:
                self._send(404, {"error": "no avatar"})
        elif _lk_route(self, path):
            pass
        elif path.startswith("/api/"):
            user = self._user()
            if user is None:
                self._send(401, {"error": "Open this from Telegram."})
            elif path == "/api/me":
                self._send(200, _safe(me_payload, user))
            elif path == "/api/auction":
                q = urllib.parse.parse_qs(urllib.parse.urlparse(self.path).query)
                try:
                    chat = int((q.get("chat") or ["0"])[0]) or None
                except ValueError:
                    chat = None
                self._send(200, _safe(auction_payload, chat))
            elif path == "/api/live":
                self._send(200, _safe(live_payload))
            elif path == "/api/leaders":
                self._send(200, _safe(leaders_payload))
            elif path.startswith("/api/player/"):
                try:
                    self._send(200, _safe(player_payload, int(path.rsplit("/", 1)[-1])))
                except ValueError:
                    self._send(404, {"error": "not found"})
            elif path == "/api/clubs":
                self._send(200, _safe(clubs_payload, user))
            elif path == "/api/tours":
                self._send(200, _safe(tour_list))
            elif path.startswith("/api/tour/") and "/match/" in path:
                try:
                    _, _, _, tid, _, no = path.split("/")
                    t = CFG["T"].DB["items"].get(tid)
                    got = _safe(match_card_payload, t, int(no)) if t else None
                except ValueError:
                    got = None
                if got:
                    self._send(200, got)
                else:
                    self._send(404, {"error": "Scorecard not available."})
            elif path.startswith("/api/tour/"):
                t = CFG["T"].DB["items"].get(path.rsplit("/", 1)[-1])
                if not t:
                    self._send(404, {"error": "Tournament not found."})
                else:
                    self._send(200, _safe(tour_payload, t, user.get("id")))
            else:
                self._send(404, {"error": "not found"})
        else:
            self._send(404, {"error": "not found"})


def _serve():
    srv = ThreadingHTTPServer(("0.0.0.0", CFG["port"]), Handler)
    log.info("Mini app server on port %s", CFG["port"])
    srv.serve_forever()


# ------------------------------------------------------------------ bot side
def _public_url() -> str:
    """MINIAPP_URL, or - when it is not set - the domain Railway generated for this service."""
    url = os.getenv("MINIAPP_URL", "").strip().rstrip("/")
    rail = os.getenv("RAILWAY_PUBLIC_DOMAIN", "").strip()
    if not url and rail:
        return "https://" + rail
    if url and rail and rail not in url:
        print(f"[miniapp] WARNING: MINIAPP_URL ({url}) is not this service's Railway domain ({rail}). "
              f"If the app shows Railway's 'Not Found' page, fix MINIAPP_URL.", flush=True)
    return url


def register(app, bot_module):
    """Call once from main(): adds /app, the menu button and starts the web server."""
    import tournament_mode
    from telegram.ext import CommandHandler
    try:  # clubs are optional: the Clubs tab simply shows "not available" without club_mode.py
        import club_mode
        CFG["C"] = club_mode
    except Exception as e:
        log.warning("Clubs not available in the mini app: %s", e)
    CFG.update(token=bot_module.TOKEN, T=tournament_mode, B=bot_module,
               url=_public_url(),
               port=int(os.getenv("PORT") or os.getenv("MINIAPP_PORT") or 8080),
               short=os.getenv("MINIAPP_SHORTNAME", "").strip(),
               dev=os.getenv("MINIAPP_DEV") == "1")
    if not CFG["url"]:
        log.warning("MINIAPP_URL is not set - the mini app is disabled.")
        return
    app.add_handler(CommandHandler(["linkgoogle", "linkstumps"], link_cmd), group=7)
    app.add_handler(CommandHandler("addclip", addclip_cmd), group=7)
    app.add_handler(CommandHandler(["stumpslist", "stumpsremove"], _lk_stumps_cmd), group=7)
    app.add_handler(CommandHandler(["unlinkgoogle", "unlinkstumps"], unlink_cmd), group=7)
    if not CFG["url"].startswith("https://"):
        log.warning("MINIAPP_URL must start with https:// - Telegram refuses anything else.")
        return
    print(f"[miniapp] serving on 0.0.0.0:{CFG['port']} - Telegram opens {CFG['url']}  (test: {CFG['url']}/healthz)", flush=True)
    threading.Thread(target=_serve, daemon=True, name="miniapp").start()
    app.add_handler(CommandHandler("app", app_cmd))
    app.add_handler(CommandHandler("start", _start_app), group=-1)  # runs before the normal /start
    app.job_queue.run_once(_set_menu_button, 3)


async def _set_menu_button(ctx):
    from telegram import MenuButtonWebApp, WebAppInfo
    try:
        CFG["username"] = (await ctx.bot.get_me()).username or ""
    except Exception:
        pass
    try:
        await ctx.bot.set_chat_menu_button(menu_button=MenuButtonWebApp("🏏 Matrix Cricket", WebAppInfo(url=CFG["url"])))
    except Exception as e:
        log.warning("Could not set the menu button: %s", e)


async def _start_app(update, ctx):
    """t.me/<bot>?start=app (from the group /app button): reply with the button that opens the app."""
    from telegram import InlineKeyboardButton, InlineKeyboardMarkup, WebAppInfo
    from telegram.ext import ApplicationHandlerStop
    if update.effective_chat.type != "private" or ctx.args != ["app"]:
        return  # normal /start handling carries on
    btn = open_button(web_app=WebAppInfo(url=CFG["url"]))
    await update.message.reply_text("📱 Live matches, tournament, clubs, squads and your stats — tap below.",
                                    reply_markup=InlineKeyboardMarkup([[btn]]))
    raise ApplicationHandlerStop


async def app_cmd(update, ctx):
    from telegram import InlineKeyboardButton, InlineKeyboardMarkup, WebAppInfo
    chat, T = update.effective_chat, CFG["T"]
    if chat.type == "private":
        btn = open_button(web_app=WebAppInfo(url=CFG["url"]))
        await update.message.reply_text("📱 Live matches, tournament, clubs, squads and your stats — tap below.",
                                        reply_markup=InlineKeyboardMarkup([[btn]]))
        return
    me = await ctx.bot.get_me()  # Telegram only allows web-app buttons in DMs; groups get a link
    tid = next((t["id"] for t in T.DB["items"].values() if t.get("home") == chat.id), "")
    has_main = getattr(me, "has_main_web_app", None)  # BotFather "Configure Mini App" is on
    if has_main is None:
        has_main = (getattr(me, "api_kwargs", None) or {}).get("has_main_web_app")
    direct = os.getenv("MINIAPP_DIRECT", "1").strip().lower() not in ("0", "false", "no")  # MINIAPP_DIRECT=0: DM route
    if direct and (CFG["short"] or has_main):  # opens the mini app itself, from the address saved in BotFather
        link = app_link(me.username, f"tour{tid}" if tid else "")
    else:  # no BotFather mini app set up (or MINIAPP_DIRECT=0): DM the bot, it answers with the open button
        link = f"https://t.me/{me.username}?start=app"
    await update.message.reply_text("📱 Open the Tournament App:", reply_markup=InlineKeyboardMarkup(
        [[open_button(url=link)]]))


# ============================================================================================
# DISK BACKUP (was persist.py) - keeps stats, media and settings alive across restarts on hosts that wipe the disk.
# ONE backup zip is pinned in the owner's private chat (owner must /start the bot in DM). On startup, if stats.db is
# missing, the zip is downloaded from the pinned message and unpacked; while running, bot.py refreshes it when changed.
# ============================================================================================

BACKUP_NAME = "matrix_data_backup.zip"
API = "https://api.telegram.org"
MAX_BYTES = 49 * 1024 * 1024  # Telegram bots can upload up to 50 MB


def _api(token, method, params=None, timeout=30):
    data = urllib.parse.urlencode(params or {}).encode()
    req = urllib.request.Request(f"{API}/bot{token}/{method}", data=data)
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.load(r)


def safe_extract(blob: bytes, data_dir: str):
    root = os.path.realpath(data_dir)
    with zipfile.ZipFile(io.BytesIO(blob)) as z:
        for name in z.namelist():
            target = os.path.realpath(os.path.join(root, name))
            if os.path.isabs(name) or not (target == root or target.startswith(root + os.sep)):
                raise ValueError(f"unsafe path in backup: {name}")
        z.extractall(root)


def restore_if_missing(token, chat_id, data_dir, marker="stats.db") -> bool:
    """Run BEFORE the database is opened. Returns False only if a restore was needed
    but failed for a temporary reason (then backups stay off so a good backup is never
    overwritten by an empty one)."""
    if not chat_id or os.path.exists(os.path.join(data_dir, marker)):
        return True
    for attempt in range(3):
        try:
            chat = _api(token, "getChat", {"chat_id": chat_id})["result"]
            doc = (chat.get("pinned_message") or {}).get("document") or {}
            if doc.get("file_name") != BACKUP_NAME:
                print("[persist] No backup found - starting fresh.")
                return True
            info = _api(token, "getFile", {"file_id": doc["file_id"]})["result"]
            with urllib.request.urlopen(f"{API}/file/bot{token}/{info['file_path']}", timeout=120) as r:
                blob = r.read()
            safe_extract(blob, data_dir)
            print("[persist] Restored stats, media and settings from the pinned backup.")
            return True
        except urllib.error.HTTPError as e:
            if e.code in (400, 403, 404):  # chat unreachable: owner never started the bot
                print("[persist] Backup chat not reachable (send /start to the bot in DM). Starting fresh.")
                return True
            print(f"[persist] Restore attempt {attempt + 1} failed: {e}")
        except Exception as e:
            print(f"[persist] Restore attempt {attempt + 1} failed: {e}")
        time.sleep(3)
    print("[persist] Restore failed - automatic backups are OFF this run to protect the old backup.")
    return False


def _tracked(data_dir, files):
    out = [os.path.join(data_dir, n) for n in files]
    media = os.path.join(data_dir, "auction_media")
    if os.path.isdir(media):
        for base, _dirs, names in os.walk(media):
            out += [os.path.join(base, n) for n in names]
    return [p for p in out if os.path.isfile(p)]


def signature(data_dir, db, files):
    """Cheap fingerprint: changes whenever stats or any tracked file changes."""
    parts = []
    for p in _tracked(data_dir, files):
        st = os.stat(p)
        parts.append((p, st.st_mtime_ns, st.st_size))
    return (db.total_changes, tuple(parts))


def build_zip(data_dir, db, files):
    """Zip stats.db (consistent copy) + media/settings files. Returns a path or None."""
    tmpdir = tempfile.mkdtemp()
    snap = os.path.join(tmpdir, "stats.db")
    dst = sqlite3.connect(snap)
    db.backup(dst)
    dst.close()
    for with_media in (True, False):
        path = os.path.join(tmpdir, BACKUP_NAME)
        with zipfile.ZipFile(path, "w", zipfile.ZIP_DEFLATED) as z:
            z.write(snap, "stats.db")
            for p in _tracked(data_dir, files):
                rel = os.path.relpath(p, data_dir)
                if rel.startswith("auction_media") and not with_media:
                    continue
                z.write(p, rel)
        if os.path.getsize(path) <= MAX_BYTES:
            return path
    return None


# ============================================================================================
# COLOURED BUTTONS (was styled_buttons.py)
# Coloured inline buttons (Bot API 9.4+) with optional premium-emoji icons.
# 
# Btn(...) works exactly like telegram.InlineKeyboardButton, but adds a colour
# automatically:  blue = primary, green = success, red = danger.
# Needs python-telegram-bot >= 22.7. On an older version it silently falls back
# to plain grey buttons, so the bot never breaks.
# 
# Premium emoji icons are OFF by default. They only work for bots that bought
# extra usernames on Fragment. To turn them on:
#   1. put ids in button_icons.json, e.g. {"solo": "5368324170671202286"}
#      (the key is any word from the button label, case-insensitive)
#   2. set the environment variable BUTTON_ICONS=1
# ============================================================================================

try:
    _STYLE_OK = "style" in inspect.signature(InlineKeyboardButton.__init__).parameters
except Exception:
    _STYLE_OK = False

_DANGER_TXT = re.compile(r"❌|\b(cancel|reject|decline|leave|remove|delete|stop|close|exit)\b", re.I)
_DANGER_DATA = re.compile(r"(^|:)(cancel|no|leave|mc|rm|del|remove|reject|decline)(:|$)", re.I)
_SUCCESS_TXT = re.compile(
    r"✅|\b(accept|confirm|send|vote|yes|start|register|registration|join|auction|tournament|"
    r"again|deliver|save|add|bid|sold|open|play|done|ok)\b", re.I)

_ICONS = {}
_ENABLED = os.environ.get("BUTTON_ICONS") != "0"  # on by default; BUTTON_ICONS=0 turns it off
_PATH = os.environ.get("BUTTON_ICONS_PATH") or os.path.join(
    os.path.dirname(os.path.abspath(__file__)), "button_icons.json")


def _load():
    global _ICONS
    try:
        with open(_PATH) as f:
            _ICONS = {k.lower(): str(v).strip() for k, v in json.load(f).items()
                      if str(v).strip().isdigit()}
    except Exception:
        _ICONS = {}


def set_icon(key: str, emoji_id: str):
    """Save a premium emoji id for every button whose label contains `key` (used by /seticon)."""
    try:
        with open(_PATH) as f:
            data = json.load(f)
    except Exception:
        data = {}
    data[key.lower().strip()] = str(emoji_id)
    with open(_PATH, "w") as f:
        json.dump(data, f, indent=2, ensure_ascii=False)
    _load()


if _ENABLED:
    _load()


def auto_style(text: str, data: str = "") -> str:
    data = data or ""
    if _DANGER_TXT.search(text) or _DANGER_DATA.search(data):
        return "danger"
    if _SUCCESS_TXT.search(text):
        return "success"
    return "primary"


def _icon_for(text: str):
    low = text.lower()
    for key, cid in _ICONS.items():
        if key in low:
            return cid
    return None


_BOLD = {}
for _i in range(26):
    _BOLD[ord("A") + _i] = chr(0x1D5D4 + _i)   # 𝗔-𝗭
    _BOLD[ord("a") + _i] = chr(0x1D5EE + _i)   # 𝗮-𝘇
for _i in range(10):
    _BOLD[ord("0") + _i] = chr(0x1D7EC + _i)   # 𝟬-𝟵


def bold(text: str) -> str:
    """Bold sans-serif look (Telegram buttons cannot use real bold, so we use Unicode letters)."""
    return text.translate(_BOLD)


def Btn(text, *args, style=None, **kw):
    if _STYLE_OK:
        icon = _icon_for(text) if _ICONS else None
        if icon:
            kw["icon_custom_emoji_id"] = icon
            text = re.sub(r"^[^\w]+", "", text).strip() or text
        kw["style"] = style or auto_style(text, kw.get("callback_data") or "")
    return InlineKeyboardButton(bold(text), *args, **kw)

# ============================================================================================
# DATABASE / STORAGE (was store.py)
# Storage for the Matrix Cricket Bot.
# 
# Set MONGO_URI in .env and EVERYTHING (player stats, users, groups, @usernames, /addfile media,
# Play Zone / channel links, auction sudo list, tournament settings, saved squads) lives in MongoDB,
# so it survives restarts, redeploys and server moves.
# 
# Leave MONGO_URI empty and the bot keeps working exactly as before (stats.db + .json files in
# DATA_DIR), so you can still test locally without a database.
# 
# bot.py and auction_mode.py only talk to the small API below, never to a database directly:
#     get_stats_many(uids) / get_stats(uid) / update_matches(updates)
#     add_user / add_chat / add_uname / user_ids / chat_ids / unames / remove_chat
#     load_json(name, default) / save_json(name, data)
# ============================================================================================
# --- tiny .env loader (this module can be imported before bot.py has read .env) ---


def _load_env(path=".env"):
    if os.path.exists(path):
        for line in open(path, encoding="utf-8"):
            line = line.strip()
            if line and not line.startswith("#") and "=" in line:
                k, v = line.split("=", 1)
                os.environ.setdefault(k.strip(), v.strip().strip('"').strip("'"))


_load_env()

MONGO_URI = (os.environ.get("MONGO_URI") or os.environ.get("MONGODB_URI") or "").strip()
MONGO_DB = (os.environ.get("MONGO_DB") or "matrix_cricket_bot").strip()
USE_MONGO = bool(MONGO_URI)

# numeric stat columns (everything except uid / name / form)
STAT_FIELDS = ("runs", "balls", "innings", "hs", "fours", "sixes", "fifties", "hundreds", "ducks",
               "wkts", "bowl_balls", "conceded", "best_w", "best_r", "hattricks", "matches", "wins",
               "orange", "purple", "potm", "xp", "gems")
# counters that are ADDED to after every match (hs / best_w / best_r are set separately)
INC_FIELDS = ("runs", "balls", "innings", "fours", "sixes", "fifties", "hundreds", "ducks", "wkts",
              "bowl_balls", "conceded", "hattricks", "matches", "wins", "orange", "purple", "potm",
              "xp", "gems")
# json "documents" the bot keeps; each is one file (name + ".json") in sqlite mode, one doc in Mongo
KV_NAMES = ("media", "playzone", "auction_media_config", "auction_sudo", "auction_tournament",
            "auction_squads")
EMPTY_JSON = ({}, [], None)


def _blank(uid, name=""):
    row = {f: 0 for f in STAT_FIELDS}
    row.update(uid=uid, name=name, form="")
    return row


class SqliteStore:
    """The original storage: stats.db + json files inside DATA_DIR."""
    kind = "sqlite"

    def __init__(self, data_dir):
        self.data_dir = data_dir
        os.makedirs(data_dir, exist_ok=True)
        self.db = sqlite3.connect(os.path.join(data_dir, "stats.db"))
        self.db.row_factory = sqlite3.Row
        self.db.execute("""CREATE TABLE IF NOT EXISTS stats (
            uid INTEGER PRIMARY KEY, name TEXT,
            runs INT DEFAULT 0, balls INT DEFAULT 0, innings INT DEFAULT 0, hs INT DEFAULT 0,
            fours INT DEFAULT 0, sixes INT DEFAULT 0, fifties INT DEFAULT 0,
            hundreds INT DEFAULT 0, ducks INT DEFAULT 0,
            wkts INT DEFAULT 0, bowl_balls INT DEFAULT 0, conceded INT DEFAULT 0,
            best_w INT DEFAULT 0, best_r INT DEFAULT 0, hattricks INT DEFAULT 0,
            matches INT DEFAULT 0, wins INT DEFAULT 0, orange INT DEFAULT 0,
            purple INT DEFAULT 0, potm INT DEFAULT 0, xp INT DEFAULT 0,
            gems INT DEFAULT 0, form TEXT DEFAULT '')""")
        self.db.execute("CREATE TABLE IF NOT EXISTS users (uid INTEGER PRIMARY KEY, name TEXT)")
        self.db.execute("CREATE TABLE IF NOT EXISTS chats (chat_id INTEGER PRIMARY KEY, title TEXT)")
        self.db.execute("CREATE TABLE IF NOT EXISTS unames (uname TEXT PRIMARY KEY, uid INTEGER, name TEXT)")
        self.db.commit()

    def commit(self):
        self.db.commit()

    # ---- stats ----
    def get_stats(self, uid):
        r = self.db.execute("SELECT * FROM stats WHERE uid=?", (uid,)).fetchone()
        return dict(r) if r else None

    def get_stats_many(self, uids):
        return {u: s for u in uids if (s := self.get_stats(u))}

    def all_stats(self):
        """Every player who has played at least one match (for /botstats)."""
        return [dict(r) for r in self.db.execute("SELECT * FROM stats WHERE matches > 0")]

    def update_matches(self, updates):
        """updates: [{uid, name, inc: {field: n}, hs, best_w, best_r, form}]"""
        for u in updates:
            self.db.execute("INSERT OR IGNORE INTO stats (uid, name) VALUES (?, ?)", (u["uid"], u["name"]))
            sets = ", ".join(f"{k}={k}+?" for k in u["inc"])
            self.db.execute(
                f"UPDATE stats SET name=?, {sets}, hs=MAX(hs, ?), best_w=?, best_r=?, form=? WHERE uid=?",
                (u["name"], *u["inc"].values(), u["hs"], u["best_w"], u["best_r"], u["form"], u["uid"]))
        self.db.commit()

    # ---- users / groups / usernames (for /broadcast and /add @username) ----
    def add_user(self, uid, name):
        self.db.execute("INSERT OR REPLACE INTO users (uid, name) VALUES (?, ?)", (uid, name))
        self.db.commit()

    def add_chat(self, chat_id, title):
        self.db.execute("INSERT OR REPLACE INTO chats (chat_id, title) VALUES (?, ?)", (chat_id, title))
        self.db.commit()

    def add_uname(self, uname, uid, name):
        self.db.execute("INSERT OR REPLACE INTO unames VALUES (?, ?, ?)", (uname, uid, name))
        self.db.commit()

    def user_ids(self):
        return [r["uid"] for r in self.db.execute("SELECT uid FROM users")]

    def chat_ids(self):
        return [r["chat_id"] for r in self.db.execute("SELECT chat_id FROM chats")]

    def unames(self):
        return {r["uname"]: (r["uid"], r["name"]) for r in self.db.execute("SELECT * FROM unames")}

    def remove_chat(self, cid):
        self.db.execute("DELETE FROM users WHERE uid=?", (cid,))
        self.db.execute("DELETE FROM chats WHERE chat_id=?", (cid,))
        self.db.commit()

    # ---- json documents ----
    def _path(self, name):
        return os.path.join(self.data_dir, name + ".json")

    def load_json(self, name, default=None):
        try:
            with open(self._path(name), encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            return {} if default is None else default

    def save_json(self, name, data):
        """Write JSON atomically so a Railway restart cannot leave a half-written file."""
        target = self._path(name)
        fd, temporary = tempfile.mkstemp(prefix=f".{name}.", suffix=".tmp", dir=self.data_dir)
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as f:
                json.dump(data, f, indent=1, ensure_ascii=False)
                f.flush()
                os.fsync(f.fileno())
            os.replace(temporary, target)
            # Persist the directory entry where supported; failure here must not undo
            # the successfully replaced file.
            try:
                dir_fd = os.open(self.data_dir, getattr(os, "O_DIRECTORY", 0) | os.O_RDONLY)
                try:
                    os.fsync(dir_fd)
                finally:
                    os.close(dir_fd)
            except (AttributeError, OSError):
                pass
        finally:
            try:
                if os.path.exists(temporary):
                    os.remove(temporary)
            except OSError:
                pass

    # ---- the pinned-Telegram-zip backup (persist.py) only exists in this mode ----
    def migrated(self):
        return True


class MongoStore:
    """Everything in MongoDB (one database, a few small collections)."""
    kind = "mongo"
    db = None  # (no sqlite handle in this mode)

    def __init__(self, uri, db_name):
        try:
            from pymongo import MongoClient
        except ImportError:
            raise SystemExit("MONGO_URI is set but pymongo is missing. Run: pip install \"pymongo[srv]\"")
        try:
            self.client = MongoClient(uri, serverSelectionTimeoutMS=10000, socketTimeoutMS=20000,
                                      connectTimeoutMS=10000, retryWrites=True)
            self.client.admin.command("ping")  # fail fast instead of quietly losing data
        except Exception as e:
            raise SystemExit(f"Could not connect to MongoDB: {e}\n"
                             "Check MONGO_URI, the database user's password, and that your host's "
                             "IP is allowed in Atlas -> Network Access (0.0.0.0/0 for any host).")
        self.m = self.client[db_name]
        self.stats = self.m["stats"]
        self.users = self.m["users"]
        self.chats = self.m["chats"]
        self.unames_c = self.m["unames"]
        self.kv = self.m["kv"]
        self.meta = self.m["meta"]
        print(f"[store] Connected to MongoDB database '{db_name}'.")

    def commit(self):
        pass

    # ---- stats ----
    @staticmethod
    def _row(doc):
        row = _blank(doc["_id"], doc.get("name", ""))
        for f in STAT_FIELDS:
            row[f] = int(doc.get(f, 0) or 0)
        row["form"] = doc.get("form", "") or ""
        return row

    def get_stats(self, uid):
        d = self.stats.find_one({"_id": uid})
        return self._row(d) if d else None

    def get_stats_many(self, uids):
        uids = list(uids)
        if not uids:
            return {}
        return {d["_id"]: self._row(d) for d in self.stats.find({"_id": {"$in": uids}})}

    def all_stats(self):
        """Every player who has played at least one match (for /botstats)."""
        return [self._row(d) for d in self.stats.find({"matches": {"$gt": 0}})]

    def update_matches(self, updates):
        from pymongo import UpdateOne
        ops = [UpdateOne({"_id": u["uid"]},
                         {"$set": {"name": u["name"], "best_w": u["best_w"], "best_r": u["best_r"],
                                   "form": u["form"]},
                          "$inc": dict(u["inc"]), "$max": {"hs": u["hs"]}}, upsert=True)
               for u in updates]
        if ops:
            self.stats.bulk_write(ops, ordered=False)  # one round trip for the whole match

    # ---- users / groups / usernames ----
    def add_user(self, uid, name):
        self.users.replace_one({"_id": uid}, {"name": name}, upsert=True)

    def add_chat(self, chat_id, title):
        self.chats.replace_one({"_id": chat_id}, {"title": title}, upsert=True)

    def add_uname(self, uname, uid, name):
        self.unames_c.replace_one({"_id": uname}, {"uid": uid, "name": name}, upsert=True)

    def user_ids(self):
        return [d["_id"] for d in self.users.find({}, {"_id": 1})]

    def chat_ids(self):
        return [d["_id"] for d in self.chats.find({}, {"_id": 1})]

    def unames(self):
        return {d["_id"]: (d["uid"], d.get("name", "")) for d in self.unames_c.find()}

    def remove_chat(self, cid):
        self.users.delete_one({"_id": cid})
        self.chats.delete_one({"_id": cid})

    # ---- json documents (stored as a JSON string so any key is safe in Mongo) ----
    def load_json(self, name, default=None):
        try:
            d = self.kv.find_one({"_id": name})
            if d:
                return json.loads(d["data"])
        except Exception as e:
            print(f"[store] could not load '{name}': {e}")
        return {} if default is None else default

    def save_json(self, name, data):
        self.kv.replace_one({"_id": name}, {"data": json.dumps(data)}, upsert=True)

    # ---- migration from the old stats.db / json files ----
    def migrated(self):
        return bool(self.meta.find_one({"_id": "migrated"}))

    def _put_many(self, coll, items, overwrite):
        """items: [(_id, doc)]. Without overwrite only MISSING documents are added."""
        from pymongo import ReplaceOne, UpdateOne
        ops = [ReplaceOne({"_id": i}, d, upsert=True) if overwrite
               else UpdateOne({"_id": i}, {"$setOnInsert": d}, upsert=True) for i, d in items]
        for k in range(0, len(ops), 500):
            coll.bulk_write(ops[k:k + 500], ordered=False)
        return len(ops)

    def import_from_dir(self, data_dir, overwrite=False):
        """Copy stats.db and the *.json files found in data_dir into MongoDB.
        Safe to run again: existing documents are kept unless overwrite=True."""
        counts = {}
        path = os.path.join(data_dir, "stats.db")
        if os.path.isfile(path):
            src = sqlite3.connect(path)
            src.row_factory = sqlite3.Row

            def rows(sql):
                try:
                    return src.execute(sql).fetchall()
                except sqlite3.Error:
                    return []
            counts["stats"] = self._put_many(self.stats, [
                (r["uid"], {k: r[k] for k in r.keys() if k != "uid"}) for r in rows("SELECT * FROM stats")], overwrite)
            counts["users"] = self._put_many(self.users, [
                (r["uid"], {"name": r["name"]}) for r in rows("SELECT * FROM users")], overwrite)
            counts["chats"] = self._put_many(self.chats, [
                (r["chat_id"], {"title": r["title"]}) for r in rows("SELECT * FROM chats")], overwrite)
            counts["unames"] = self._put_many(self.unames_c, [
                (r["uname"], {"uid": r["uid"], "name": r["name"]}) for r in rows("SELECT * FROM unames")], overwrite)
            src.close()
        for name in KV_NAMES:
            p = os.path.join(data_dir, name + ".json")
            if not os.path.isfile(p):
                continue
            try:
                with open(p, encoding="utf-8") as f:
                    data = json.load(f)
            except Exception as e:
                print(f"[store] skipped {name}.json: {e}")
                continue
            if data in EMPTY_JSON:
                continue
            counts[name] = self._put_many(self.kv, [(name, {"data": json.dumps(data)})], overwrite)
        self.meta.replace_one({"_id": "migrated"}, {"done": True}, upsert=True)
        return counts

    # ---- /backup + /restore (a JSON snapshot of the whole database) ----
    def export_all(self):
        return {
            "format": "matrix-mongo-backup-1",
            "stats": list(self.stats.find()), "users": list(self.users.find()),
            "chats": list(self.chats.find()), "unames": list(self.unames_c.find()),
            "kv": {d["_id"]: d["data"] for d in self.kv.find()},
        }

    def import_all(self, snap):
        if snap.get("format") != "matrix-mongo-backup-1":
            raise ValueError("not a Matrix Mongo backup file")
        counts = {}
        for key, coll in (("stats", self.stats), ("users", self.users),
                          ("chats", self.chats), ("unames", self.unames_c)):
            items = [(d["_id"], {k: v for k, v in d.items() if k != "_id"}) for d in snap.get(key, [])]
            counts[key] = self._put_many(coll, items, True)
        kv = [(n, {"data": s}) for n, s in (snap.get("kv") or {}).items()]
        counts["kv"] = self._put_many(self.kv, kv, True)
        return counts


_STORE = None


def get_store():
    """The one shared store (created on first use)."""
    global _STORE
    if _STORE is None:
        if USE_MONGO:
            _STORE = MongoStore(MONGO_URI, MONGO_DB)
        else:
            _STORE = SqliteStore(os.environ.get("DATA_DIR", "."))
    return _STORE


# ============================================================================================
# PLAYER PROFILE: /country and /mytimezone (was profile_mode.py; register() is now profile_register())
# profile_mode.py - player profile extras for Matrix Cricket Bot.
# 
#   /country [name]      choose your country (flag + name shown on /usercard)
#   /mytimezone [place]  see match times in your own time (used by the "My Time" button and match DMs)
# 
# Used by bot.py   : register(app, bot_module), country_of(uid)
# Used by tournament_mode.py : tz_of(uid), fmt_when(ts, tzname)
# Data is saved through the bot's own STORE ("profiles"), like jerseys and cash.
# ============================================================================================
try:
    from zoneinfo import ZoneInfo
except Exception:  # pragma: no cover
    ZoneInfo = None

_pf_log = logging.getLogger("cricket")
HTML = ParseMode.HTML

_BOT = None            # the bot.py module, set in profile_register()
_DATA = None           # {"country": {uid: code}, "tz": {uid: zone}}

# code -> (flag, display name, extra search words)
_FLAG_OVERRIDE = {"ENG": "🏴󠁧󠁢󠁥󠁮󠁧󠁿", "SCO": "🏴󠁧󠁢󠁳󠁣󠁴󠁿", "WAL": "🏴󠁧󠁢󠁷󠁬󠁳󠁿", "WI": "🏝️"}
_COUNTRIES = [
    ("IN", "India", "bharat"), ("PK", "Pakistan", ""), ("BD", "Bangladesh", ""), ("LK", "Sri Lanka", "srilanka"),
    ("NP", "Nepal", ""), ("AF", "Afghanistan", ""), ("BT", "Bhutan", ""), ("MV", "Maldives", ""),
    ("AE", "UAE", "united arab emirates dubai"), ("SA", "Saudi Arabia", "saudi"), ("QA", "Qatar", ""),
    ("KW", "Kuwait", ""), ("OM", "Oman", ""), ("BH", "Bahrain", ""), ("IR", "Iran", ""), ("IQ", "Iraq", ""),
    ("TR", "Turkey", ""), ("IL", "Israel", ""), ("AU", "Australia", "aus"), ("NZ", "New Zealand", "nz"),
    ("ENG", "England", ""), ("SCO", "Scotland", ""), ("WAL", "Wales", ""), ("GB", "United Kingdom", "uk britain"),
    ("IE", "Ireland", ""), ("WI", "West Indies", "caribbean windies"), ("ZA", "South Africa", "sa rsa"),
    ("ZW", "Zimbabwe", ""), ("KE", "Kenya", ""), ("NG", "Nigeria", ""), ("GH", "Ghana", ""), ("UG", "Uganda", ""),
    ("TZ", "Tanzania", ""), ("NA", "Namibia", ""), ("EG", "Egypt", ""), ("US", "USA", "united states america us"),
    ("CA", "Canada", ""), ("MX", "Mexico", ""), ("BR", "Brazil", ""), ("AR", "Argentina", ""),
    ("BB", "Barbados", ""), ("JM", "Jamaica", ""), ("TT", "Trinidad and Tobago", "trinidad"),
    ("GY", "Guyana", ""), ("SG", "Singapore", ""), ("MY", "Malaysia", ""), ("ID", "Indonesia", ""),
    ("TH", "Thailand", ""), ("PH", "Philippines", ""), ("VN", "Vietnam", ""), ("CN", "China", ""),
    ("JP", "Japan", ""), ("KR", "South Korea", "korea"), ("HK", "Hong Kong", ""), ("NL", "Netherlands", "holland"),
    ("DE", "Germany", ""), ("FR", "France", ""), ("IT", "Italy", ""), ("ES", "Spain", ""), ("PT", "Portugal", ""),
    ("SE", "Sweden", ""), ("NO", "Norway", ""), ("DK", "Denmark", ""), ("FI", "Finland", ""), ("CH", "Switzerland", ""),
    ("BE", "Belgium", ""), ("AT", "Austria", ""), ("PL", "Poland", ""), ("RU", "Russia", ""), ("UA", "Ukraine", ""),
    ("GR", "Greece", ""), ("RO", "Romania", ""), ("PG", "Papua New Guinea", "png"), ("FJ", "Fiji", ""),
]
_BY_CODE = {}
_BY_KEY = {}


def _flag(code):
    if code in _FLAG_OVERRIDE:
        return _FLAG_OVERRIDE[code]
    return "".join(chr(0x1F1E6 + ord(c) - 65) for c in code)


for _c, _n, _x in _COUNTRIES:
    _BY_CODE[_c] = (_flag(_c), _n)
    for _k in [_n.lower(), _c.lower()] + _x.split():
        _BY_KEY.setdefault(_k, _c)
    if _x:
        _BY_KEY.setdefault(_x.lower(), _c)

_POPULAR = ["IN", "PK", "BD", "LK", "AF", "NP", "AE", "AU", "NZ", "ENG", "ZA", "WI", "US", "CA", "SA", "ZW", "IE", "SG"]


def _find_country(text):
    key = " ".join((text or "").lower().replace(".", " ").split())
    if not key:
        return None
    if key in _BY_KEY:
        return _BY_KEY[key]
    hits = {c for c, n, _ in _COUNTRIES if n.lower().startswith(key)}
    return hits.pop() if len(hits) == 1 else None


# ---------------------------------------------------------------- storage
def _data():
    global _DATA
    if _DATA is None:
        try:
            _DATA = _BOT.STORE.load_json("profiles", {}) if _BOT else {}
        except Exception:
            _DATA = {}
        _DATA.setdefault("country", {})
        _DATA.setdefault("tz", {})
    return _DATA


def _save():
    try:
        _BOT.STORE.save_json("profiles", _data())
        if hasattr(_BOT, "backup_soon"):
            _BOT.backup_soon()
    except Exception as e:  # pragma: no cover
        _pf_log.warning("profile_mode: could not save: %s", e)


# ---------------------------------------------------------------- public API
def country_of(uid):
    """(flag, name) of the player's chosen country, or None."""
    code = _data()["country"].get(str(uid))
    return _BY_CODE.get(code) if code else None


def tz_of(uid):
    """The player's own /mytimezone (IANA name or +05:30), or None."""
    return _data()["tz"].get(str(uid)) or None


def _tz(name):
    m = re.fullmatch(r"([+-])(\d{1,2})(?::?(\d{2}))?", (name or "").strip())
    if m:
        sign = -1 if m.group(1) == "-" else 1
        return timezone(sign * timedelta(hours=int(m.group(2)), minutes=int(m.group(3) or 0)))
    return ZoneInfo(name)


def _tz_ok(name):
    try:
        _tz(name)
        return True
    except Exception:
        return False


def fmt_when(ts, tzname):
    """'Tue 08 Dec, 07:00 PM (IST)' - the same look as the /schedule lines."""
    dt = datetime.fromtimestamp(ts, _tz(tzname))
    return f"{dt.strftime('%a %d %b, %I:%M %p')} ({dt.tzname()})"


# used when tournament_mode is not available: country / abbreviation -> IANA zone
_FALLBACK_TZ = {
    "india": "Asia/Kolkata", "ist": "Asia/Kolkata", "pakistan": "Asia/Karachi", "pkt": "Asia/Karachi",
    "bangladesh": "Asia/Dhaka", "nepal": "Asia/Kathmandu", "sri lanka": "Asia/Colombo", "srilanka": "Asia/Colombo",
    "bhutan": "Asia/Thimphu", "maldives": "Indian/Maldives", "afghanistan": "Asia/Kabul",
    "uae": "Asia/Dubai", "united arab emirates": "Asia/Dubai", "dubai": "Asia/Dubai", "gst": "Asia/Dubai",
    "saudi arabia": "Asia/Riyadh", "saudi": "Asia/Riyadh", "qatar": "Asia/Qatar", "kuwait": "Asia/Kuwait",
    "oman": "Asia/Muscat", "bahrain": "Asia/Bahrain", "iran": "Asia/Tehran", "iraq": "Asia/Baghdad",
    "turkey": "Europe/Istanbul", "israel": "Asia/Jerusalem", "singapore": "Asia/Singapore",
    "malaysia": "Asia/Kuala_Lumpur", "indonesia": "Asia/Jakarta", "thailand": "Asia/Bangkok",
    "philippines": "Asia/Manila", "china": "Asia/Shanghai", "japan": "Asia/Tokyo", "south korea": "Asia/Seoul",
    "hong kong": "Asia/Hong_Kong", "australia": "Australia/Sydney", "aest": "Australia/Sydney",
    "new zealand": "Pacific/Auckland", "nz": "Pacific/Auckland", "england": "Europe/London",
    "uk": "Europe/London", "united kingdom": "Europe/London", "scotland": "Europe/London", "wales": "Europe/London",
    "ireland": "Europe/Dublin", "bst": "Europe/London", "south africa": "Africa/Johannesburg",
    "sast": "Africa/Johannesburg", "zimbabwe": "Africa/Harare", "kenya": "Africa/Nairobi",
    "nigeria": "Africa/Lagos", "egypt": "Africa/Cairo", "usa": "America/New_York", "us": "America/New_York",
    "est": "America/New_York", "pst": "America/Los_Angeles", "canada": "America/Toronto",
    "west indies": "America/Barbados", "barbados": "America/Barbados", "jamaica": "America/Jamaica",
    "guyana": "America/Guyana", "utc": "UTC", "gmt": "UTC", "cet": "Europe/Paris",
    "germany": "Europe/Berlin", "france": "Europe/Paris", "netherlands": "Europe/Amsterdam",
}


def _resolve_tz(text):
    """'India' / 'Dubai' / 'Asia/Kolkata' / '+05:30' / 'IST' -> zone name or None."""
    try:  # the tournament module already knows countries, cities and abbreviations
        import tournament_mode
        zone = tournament_mode.resolve_tz(text)
        if zone and _tz_ok(zone):
            return zone
    except Exception:
        pass
    raw = " ".join((text or "").split())
    low = raw.lower().strip(" .")
    zone = _FALLBACK_TZ.get(low)
    if zone and _tz_ok(zone):
        return zone
    if re.fullmatch(r"[a-z ]+", low):  # a city name: 'Karachi', 'New York'
        try:
            from zoneinfo import available_timezones
            key = low.replace(" ", "_")
            for z in sorted(available_timezones()):
                if z.lower().rsplit("/", 1)[-1] == key:
                    return z
        except Exception:
            pass
    if re.fullmatch(r"(?:utc|gmt)?\s*[+-]\d{1,2}(?::?\d{2})?", raw.lower()) and _tz_ok(re.sub(r"(?i)^(utc|gmt)\s*", "", raw)):
        return re.sub(r"(?i)^(utc|gmt)\s*", "", raw).replace(" ", "")
    if "/" in raw and _tz_ok(raw):
        return raw
    return None


# ---------------------------------------------------------------- /country (premium look)
_STYLES = ("primary", "success", "danger")      # Telegram button colours: blue, green, red
_PAGE = 18                                      # countries per page (3 columns x 6 rows)
_ORDER = _POPULAR + sorted((c for c, _, _ in _COUNTRIES if c not in _POPULAR), key=lambda c: _BY_CODE[c][1])
_PAGES = max(1, -(-len(_ORDER) // _PAGE))


def _line():
    return getattr(_BOT, "LINE", None) or "━━━━━━━━━━━━━━━━━━━━"


def _btn(text, data, style=None, url=None):
    """A coloured button. Uses the bot's own styled Btn (premium icons) when it accepts a colour,
    otherwise a plain Telegram button with the colour passed straight to the Bot API."""
    try:
        from styled_buttons import Btn
    except Exception:
        Btn = None
    kw = {"url": url} if url else {"callback_data": data}
    if Btn is not None and style:
        try:
            return Btn(text, style=style, **kw)
        except TypeError:
            pass
    if style:
        try:
            return InlineKeyboardButton(text, api_kwargs={"style": style}, **kw)
        except Exception:
            pass
    return Btn(text, **kw) if Btn is not None else InlineKeyboardButton(text, **kw)


def _country_kb(uid, page=0):
    page = max(0, min(_PAGES - 1, page))
    chunk = _ORDER[page * _PAGE:(page + 1) * _PAGE]
    cur = _data()["country"].get(str(uid))
    rows, row = [], []
    for i, code in enumerate(chunk):
        flag, name = _BY_CODE[code]
        label = f"✅ {name}" if code == cur else f"{flag} {name}"
        row.append(_btn(label, f"pf:c:{uid}:{code}", "success" if code == cur else _STYLES[i % 3]))
        if len(row) == 3:
            rows.append(row)
            row = []
    if row:
        rows.append(row)
    if _PAGES > 1:
        nav = []
        nav.append(_btn("⬅️ Back", f"pf:p:{uid}:{page - 1}", "primary") if page > 0
                   else _btn("🏠 Top", f"pf:p:{uid}:0", "primary"))
        nav.append(_btn(f"📄 {page + 1}/{_PAGES}", "pf:n:0:0"))
        nav.append(_btn("More ➡️", f"pf:p:{uid}:{page + 1}", "primary") if page < _PAGES - 1
                   else _btn("🔁 Start", f"pf:p:{uid}:0", "primary"))
        rows.append(nav)
    rows.append([_btn("🗑 Remove my country", f"pf:c:{uid}:-", "danger")])
    return InlineKeyboardMarkup(rows)


def _country_card(uid):
    cur = country_of(uid)
    now = (f"<blockquote>🌍 Your country: <b>{cur[0]} {html.escape(cur[1])}</b></blockquote>\n" if cur
           else "<blockquote>🌍 Your country: <b>not set</b></blockquote>\n")
    return (f"<b>『 🌍 CHOOSE YOUR COUNTRY 』</b>\n{_line()}\n{now}"
            "🏏 It shows on your <b>/usercard</b>.\n"
            "<i>Not listed? Send</i> <code>/country [name]</code>, <i>e.g.</i> <code>/country Kenya</code>")


def _done_card(code):
    flag, name = _BY_CODE[code]
    return (f"<b>『 {flag} COUNTRY SAVED 』</b>\n{_line()}\n"
            f"<blockquote>✨ You now represent <b>{flag} {html.escape(name)}</b></blockquote>\n"
            "🪪 See it on your <b>/usercard</b> · change it any time with /country")


def _removed_card():
    return f"<b>『 🗑 COUNTRY REMOVED 』</b>\n{_line()}\n<blockquote>Your country is cleared from your profile.</blockquote>"


async def country_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/country - pick from the buttons, or /country India. /country remove clears it."""
    msg, user = update.message, update.effective_user
    if not msg or not user:
        return
    arg = " ".join(ctx.args or []).strip()
    if arg.lower() in ("remove", "clear", "reset", "none", "off"):
        _data()["country"].pop(str(user.id), None)
        _save()
        await msg.reply_text(_removed_card(), parse_mode=HTML)
        return
    if arg:
        code = _find_country(arg)
        if not code:
            await msg.reply_text("<b>『 ❓ COUNTRY NOT FOUND 』</b>\n" + _line() + "\n"
                                 "<blockquote>I don't know that one. Pick it from the buttons with /country, "
                                 "or try the full name, e.g. <code>/country India</code></blockquote>", parse_mode=HTML)
            return
        _data()["country"][str(user.id)] = code
        _save()
        await msg.reply_text(_done_card(code), parse_mode=HTML)
        return
    if update.effective_chat.type != "private":      # in a group: choose it in the bot's DM instead
        url = f"https://t.me/{ctx.bot.username}?start=country"
        await msg.reply_text(
            f"<b>『 🌍 CHOOSE YOUR COUNTRY 』</b>\n{_line()}\n"
            "<blockquote>Tap the button to pick your country in my DM, so this chat stays clean.</blockquote>\n"
            "<i>Or type it here:</i> <code>/country India</code>",
            parse_mode=HTML, reply_markup=InlineKeyboardMarkup([[_btn("🌍 Choose in DM", None, "success", url=url)]]))
        return
    await country_picker(update, ctx)


async def country_picker(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """The full country menu (used in DM, and by the /start country link from a group)."""
    user = update.effective_user
    await update.effective_message.reply_text(_country_card(user.id), parse_mode=HTML,
                                              reply_markup=_country_kb(user.id))


async def profile_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    p = (q.data or "").split(":")
    if len(p) != 4 or p[1] not in ("c", "p"):
        await q.answer()                      # the page counter button does nothing
        return
    if str(q.from_user.id) != p[2]:
        await q.answer("This menu belongs to someone else. Send /country to get your own.", show_alert=True)
        return
    if p[1] == "p":                           # next / previous page, edited in place
        try:
            page = int(p[3])
        except ValueError:
            page = 0
        await q.answer()
        try:
            await q.edit_message_reply_markup(reply_markup=_country_kb(p[2], page))
        except Exception:
            pass
        return
    code = p[3]
    if code == "-":
        _data()["country"].pop(p[2], None)
        _save()
        await q.answer("Country removed")
        await q.edit_message_text(_removed_card(), parse_mode=HTML)
        return
    if code not in _BY_CODE:
        await q.answer("Unknown country", show_alert=True)
        return
    _data()["country"][p[2]] = code
    _save()
    await q.answer(f"{_BY_CODE[code][1]} saved ✅")
    await q.edit_message_text(_done_card(code), parse_mode=HTML)


# ---------------------------------------------------------------- /mytimezone
async def mytimezone_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/mytimezone - show it; /mytimezone India (or Dubai, Asia/Kolkata, +05:30) - set it; /mytimezone remove."""
    msg, user = update.message, update.effective_user
    if not msg or not user:
        return
    arg = " ".join(ctx.args or []).strip()
    uid = str(user.id)
    if arg.lower() in ("remove", "clear", "reset", "none", "off"):
        _data()["tz"].pop(uid, None)
        _save()
        await msg.reply_text("🗑 Your timezone was removed. Match times show in the tournament's timezone again.")
        return
    if arg:
        zone = _resolve_tz(arg)
        if not zone:
            await msg.reply_text("❓ I don't know that place. Send a country or city, e.g. /mytimezone India, "
                                 "/mytimezone Dubai, an IANA name like Asia/Kolkata, or an offset like +05:30.")
            return
        _data()["tz"][uid] = zone
        _save()
        now = datetime.now(_tz(zone))
        await msg.reply_text(
            f"🕒 <b>Timezone saved</b> · <b>{html.escape(zone)}</b> ({html.escape(now.tzname())})\n"
            f"Time there now: {now.strftime('%a %d %b, %I:%M %p')}\n"
            "Tap <b>🕒 My Time</b> under /schedule to see the fixtures in your time; match DMs use it too.",
            parse_mode=HTML)
        return
    zone = tz_of(user.id)
    if zone:
        now = datetime.now(_tz(zone))
        await msg.reply_text(
            f"🕒 Your timezone: <b>{html.escape(zone)}</b> ({html.escape(now.tzname())})\n"
            f"Time there now: {now.strftime('%a %d %b, %I:%M %p')}\n"
            "Change it: <code>/mytimezone [country or city]</code> · remove it: <code>/mytimezone remove</code>",
            parse_mode=HTML)
        return
    hint = ""
    cur = country_of(user.id)
    if cur:
        hint = f"\nTip: you chose {cur[0]} {html.escape(cur[1])}, so try <code>/mytimezone {html.escape(cur[1])}</code>"
    await msg.reply_text("🕒 You haven't set a timezone yet.\nSend <code>/mytimezone [country or city]</code>, e.g. "
                         "<code>/mytimezone India</code>, <code>/mytimezone Dubai</code> or <code>/mytimezone +05:30</code>."
                         + hint, parse_mode=HTML)


# ---------------------------------------------------------------- registration
def profile_register(app, bot_module):
    global _BOT, _DATA
    _BOT, _DATA = bot_module, None
    _data()
    app.add_handler(CommandHandler("country", country_cmd))
    app.add_handler(CommandHandler("mytimezone", mytimezone_cmd))
    app.add_handler(CallbackQueryHandler(profile_cb, pattern=r"^pf:"))


# ------------------------------------------------------------------ Google / STUMPS linking
import base64, secrets

_LK_LOCK, _LK_PENDING, _LK_NAMES, _LK = threading.RLock(), {}, {}, {}

def _lk_db():
    """Opened on first use, so .env is already loaded."""
    if not _LK:
        if os.getenv("MONGO_URI"):
            from pymongo import MongoClient
            _LK["mongo"] = MongoClient(os.getenv("MONGO_URI"))["matrix_links"]["links"]
        else:
            _LK["sql"] = sqlite3.connect(os.path.join(os.getenv("DATA_DIR", "."), "links.db"), check_same_thread=False)
            _LK["sql"].execute("CREATE TABLE IF NOT EXISTS links(uid INTEGER PRIMARY KEY, d TEXT)")
    return _LK

def _lk_rows():
    with _LK_LOCK:
        db = _lk_db()
        if "mongo" in db:
            return [(x["_id"], x["d"]) for x in db["mongo"].find()]
        return [(u, json.loads(d)) for u, d in db["sql"].execute("SELECT uid,d FROM links")]

def _lk_load(uid):
    return dict(_lk_rows()).get(uid, {})

def _lk_save(uid, d):
    with _LK_LOCK:
        db = _lk_db()
        if "mongo" in db:
            db["mongo"].replace_one({"_id": uid}, {"_id": uid, "d": d}, upsert=True)
        else:
            with db["sql"]:
                db["sql"].execute("REPLACE INTO links VALUES(?,?)", (uid, json.dumps(d)))

def _lk_sign(text):
    return hmac.new(CFG["token"].encode(), b"link:" + text.encode(), hashlib.sha256).hexdigest()[:32]

def _lk_redirect_uri(): return CFG["url"] + "/oauth/google"

_LK_CSS = """:root{color-scheme:dark}body{margin:0;min-height:100vh;display:flex;align-items:center;justify-content:center;background:radial-gradient(circle at 50% 0,#17603a,#04120a 65%);color:#eefff3;font:16px/1.5 system-ui,sans-serif;text-align:center}
main{width:100%;max-width:340px;margin:16px;padding:28px 22px;border:1px solid #2f8f55;border-radius:22px;background:#0d2819;box-shadow:0 18px 50px #0009;overflow-wrap:anywhere}
.i{font-size:46px}h1{font-size:22px;margin:8px 0}a{display:block;margin-top:18px;padding:15px;border-radius:14px;background:#46f07a;color:#052010;font-weight:700;text-decoration:none}small{color:#9cc7ac}"""

def _lk_page(h, msg, icon="⚠️", title="Couldn't link", button=None):
    if not button and CFG.get("uname"):
        button = ("Back to Telegram", "https://t.me/" + CFG["uname"])
    link = f"<a href='{html.escape(button[1])}'>{button[0]}</a>" if button else ""
    h._send(200, "<!doctype html><meta charset=utf-8><meta name=viewport content='width=device-width,initial-scale=1'>"
                 f"<title>Matrix Cricket</title><style>{_LK_CSS}</style><main><div class=i>{icon}</div><h1>{title}</h1><p>{msg}</p>{link}"
                 "<p><small>Matrix Cricket</small></p></main>", "text/html; charset=utf-8")

def _lk_callback(h, q):
    try:
        uid, ts, sig = q["state"].split(".")
        if not hmac.compare_digest(sig, _lk_sign(uid + "." + ts)) or time.time() - int(ts) > 600:
            raise ValueError
        body = urllib.parse.urlencode({"code": q["code"], "client_id": os.environ["GOOGLE_CLIENT_ID"],
            "client_secret": os.environ["GOOGLE_CLIENT_SECRET"], "redirect_uri": _lk_redirect_uri(),
            "grant_type": "authorization_code"}).encode()
        with urllib.request.urlopen("https://oauth2.googleapis.com/token", body, timeout=15) as r:
            part = json.load(r)["id_token"].split(".")[1]
        info = json.loads(base64.urlsafe_b64decode(part + "=" * (-len(part) % 4)))
        if not info.get("email_verified"):
            raise ValueError
    except Exception:
        return _lk_page(h, "Sign-in failed. Go back to Telegram and try again.")
    key = secrets.token_urlsafe(24)
    _LK_PENDING[key] = (int(uid), info["sub"], info["email"], time.time())
    who = html.escape(_LK_NAMES.get(int(uid), "")) + f" (ID {int(uid)})"
    _lk_page(h, f"<b>{html.escape(info['email'])}</b><br>will be linked to<br><b>{who}</b>"
                "<br><br><small>Not your account? Close this page.</small>",
             "🔗", "Confirm your link", ("Confirm link", "/oauth/confirm?t=" + key))

def _lk_confirm(h, q):
    p = _LK_PENDING.pop(q.get("t", ""), None)
    if not p or time.time() - p[3] > 600:
        return _lk_page(h, "Expired. Tap Link Google again.")
    uid, sub, email = p[:3]
    with _LK_LOCK:
        if any(u != uid and x.get("sub") == sub for u, x in _lk_rows()):
            return _lk_page(h, "This Google account is linked to another player.")
        d = _lk_load(uid)
        d.update(sub=sub, email=email)
        _lk_save(uid, d)
    try:
        _api(CFG["token"], "sendMessage", {"chat_id": uid, "parse_mode": "HTML",
             "text": f"✅ <b>Google linked!</b>\n📧 <code>{html.escape(email)}</code>\n\nRemove anytime with /unlinkgoogle"})
    except Exception:
        log.warning("Could not send the Google linked message", exc_info=True)
    _lk_page(h, f"<b>{html.escape(email)}</b><br>is now connected. A message was sent to your Telegram.", "✅", "Google linked")

CLIPS = {"emerald": "clip.mp4", "dhoni": "dhoni.mp4", "intro": "intro.mp4"}
_CLIP_DONE, _CLIP_LOCK = set(), threading.Lock()

def _restore_clip(name):
    """After a redeploy, fetches the /addclip video from Telegram again."""
    with _CLIP_LOCK:
        if name in _CLIP_DONE:
            return
        try:
            fid = (CFG["B"].STORE.load_json("clips", {}) or {}).get(name)
            if fid:
                path = _api(CFG["token"], "getFile", {"file_id": fid})["result"]["file_path"]
                tmp = os.path.join(HERE, name + ".part")
                urllib.request.urlretrieve(f"{API}/file/bot{CFG['token']}/{path}", tmp)
                os.replace(tmp, os.path.join(HERE, name))
            _CLIP_DONE.add(name)
        except Exception:
            log.warning("Could not restore %s", name)

async def addclip_cmd(update, ctx):
    """Owner only: reply to a video with /addclip emerald|dhoni|intro."""
    m = update.effective_message
    if update.effective_user.id not in CFG["B"].OWNER_IDS:
        return
    name = CLIPS.get(ctx.args[0].lower()) if ctx.args else None
    r = m.reply_to_message
    v = r and (r.video or r.animation or r.document)
    if not name or not v or v.mime_type != "video/mp4":
        return await m.reply_text("Reply to an MP4 video with /addclip emerald, /addclip dhoni or /addclip intro.\n"
                                  "Use only videos you made or have permission to use.")
    if (v.file_size or 0) > 20 * 1024 * 1024:
        return await m.reply_text("That video is over 20 MB. Please send a smaller one.")
    tmp = os.path.join(HERE, name + ".part")
    await (await ctx.bot.get_file(v.file_id)).download_to_drive(tmp)
    os.replace(tmp, os.path.join(HERE, name))
    store = CFG["B"].STORE
    clips = store.load_json("clips", {}) or {}
    clips[name] = v.file_id
    store.save_json("clips", clips)
    _CLIP_DONE.add(name)
    await m.reply_text("✅ Video added. Close and reopen the mini app.")

def _send_video(h, fp):
    """Serves your own video, with byte ranges so phones can stream and loop it."""
    if not os.path.isfile(fp):
        return h._send(404, {"error": "no video"})
    size = os.path.getsize(fp)
    r = re.match(r"bytes=(\d+)-(\d*)", h.headers.get("Range", ""))
    a = int(r[1]) if r else 0
    b = min(int(r[2]), size - 1) if r and r[2] else size - 1
    if a >= size or b < a:
        return h._send(416, {"error": "bad range"})
    h.send_response(206 if r else 200)
    h.send_header("Content-Type", "video/mp4")
    h.send_header("Accept-Ranges", "bytes")
    h.send_header("Content-Length", str(b - a + 1))
    if r:
        h.send_header("Content-Range", f"bytes {a}-{b}/{size}")
    h.end_headers()
    with open(fp, "rb") as f:
        f.seek(a)
        left = b - a + 1
        while left > 0:
            chunk = f.read(min(65536, left))
            if not chunk:
                break
            h.wfile.write(chunk)
            left -= len(chunk)

def _lk_route(h, path):
    """Returns True when the request was one of ours."""
    q = dict(urllib.parse.parse_qsl(urllib.parse.urlparse(h.path).query))
    if path == "/oauth/google":
        _lk_callback(h, q)
        return True
    if path in ("/bg.mp4", "/intro.mp4", "/dhoni.mp4", "/clip.mp4"):
        _restore_clip(path[1:])
        _send_video(h, os.path.join(HERE, path[1:]))
        return True
    if path == "/link":
        h._send(200, _LK_APP, "text/html; charset=utf-8")
        return True
    if path == "/oauth/confirm":
        _lk_confirm(h, q)
        return True
    if not path.startswith("/api/link"):
        return False
    user = h._user()
    if not user or not user.get("id"):
        h._send(401, {"error": "Open this from Telegram."})
        return True
    uid, out, err = user["id"], {}, None
    with _LK_LOCK:
        d = _lk_load(uid)
        if path == "/api/link/google":
            if not os.getenv("GOOGLE_CLIENT_ID"):
                err = "Google linking is not set up yet."
            else:
                ts = str(int(time.time()))
                _LK_NAMES[uid] = user.get("first_name") or _LK_NAMES.get(uid, "")
                out["url"] = "https://accounts.google.com/o/oauth2/v2/auth?" + urllib.parse.urlencode({
                    "client_id": os.environ["GOOGLE_CLIENT_ID"], "redirect_uri": _lk_redirect_uri(),
                    "response_type": "code", "scope": "openid email", "prompt": "select_account",
                    "state": f"{uid}.{ts}.{_lk_sign(f'{uid}.{ts}')}"})
        elif path == "/api/link/unlink":
            for k in {"google": ("email", "sub"), "stumps": ("stumps", "ok")}.get(q.get("v"), ()):
                d.pop(k, None)
            _lk_save(uid, d)
        elif path == "/api/link/stumps":
            v = q.get("v", "").strip()
            if not re.fullmatch(r"[A-Za-z0-9_-]{3,40}", v):
                err = "Enter a valid STUMPS profile ID."
            else:
                if any(u != uid and str(x.get("stumps", "")).lower() == v.lower() for u, x in _lk_rows()):
                    err = "This STUMPS ID is already linked to another player. If it is yours, contact the owner."
                else:
                    d.update(stumps=v, ok=True)
                    _lk_save(uid, d)
    if err:
        h._send(400, {"error": err})
    else:
        h._send(200, out or {"email": d.get("email"), "stumps": d.get("stumps"), "ok": d.get("ok", False)})
    return True

async def _lk_stumps_cmd(update, ctx):
    m = update.effective_message
    if update.effective_user.id not in CFG["B"].OWNER_IDS:
        return
    if m.text.split()[0].lower().startswith("/stumpslist"):
        got = [f"{u}: {d['stumps']}" for u, d in _lk_rows() if d.get("stumps")]
        return await m.reply_text(f"🏏 Linked STUMPS IDs ({len(got)})\n" + "\n".join(got[-50:]))
    uid = int(ctx.args[0]) if ctx.args and ctx.args[0].isdigit() else 0
    d = _lk_load(uid)
    if not d.get("stumps"):
        return await m.reply_text("Use: /stumpsremove <telegram_id> (see /stumpslist)")
    old = d.pop("stumps")
    d["ok"] = False
    _lk_save(uid, d)
    await m.reply_text(f"🗑 Removed {old} from {uid}.")

async def unlink_cmd(update, ctx):
    m, uid = update.effective_message, update.effective_user.id
    google = m.text.lower().startswith("/unlinkgoogle")
    d = _lk_load(uid)
    if not d.get("email" if google else "stumps"):
        return await m.reply_text("Nothing is linked yet.")
    for k in (("email", "sub") if google else ("stumps", "ok")):
        d.pop(k, None)
    _lk_save(uid, d)
    await m.reply_text(("Google" if google else "STUMPS") + " unlinked ✅")

_LK_APP = """<!doctype html><meta charset=utf-8><meta name=viewport content="width=device-width,initial-scale=1">
<title>Linked accounts</title><script src="https://telegram.org/js/telegram-web-app.js"></script>
<style>:root{color-scheme:dark;--g:#3bff88;--m:#8fbda2}*{box-sizing:border-box;-webkit-tap-highlight-color:transparent}
body{margin:0;min-height:100vh;padding:22px 16px calc(28px + env(safe-area-inset-bottom,0px));color:#ecfff3;font:500 15px/1.5 system-ui,sans-serif;background:#020d08;overflow-x:hidden}
body::before{content:"";position:fixed;inset:-40%;z-index:-1;background:radial-gradient(circle at 35% 30%,#127a44 0,transparent 30%),radial-gradient(circle at 70% 70%,#0b5c4a 0,transparent 32%);animation:au 12s ease-in-out infinite alternate}
@keyframes au{to{transform:translate(8%,6%) rotate(14deg)}}
h1{margin:6px 0 4px;text-align:center;font-size:30px;font-weight:800;letter-spacing:-.5px;background:linear-gradient(100deg,#fff 35%,var(--g) 50%,#fff 65%) 0 0/250% 100%;-webkit-background-clip:text;background-clip:text;color:transparent;animation:sh 5s linear infinite}
@keyframes sh{to{background-position:-250% 0}}
section{margin:16px 0;padding:22px;border-radius:26px;background:linear-gradient(160deg,rgba(40,130,80,.3),rgba(3,22,13,.85));border:1px solid rgba(59,255,136,.25);box-shadow:inset 0 1px 0 rgba(220,255,235,.14),0 22px 40px -22px #000;backdrop-filter:blur(16px);-webkit-backdrop-filter:blur(16px)}
h2{margin:0;font-size:19px}p{margin:6px 0 16px;color:var(--m);overflow-wrap:anywhere}
input,button{width:100%;padding:16px;border-radius:18px;font:700 15px system-ui}
input{margin-bottom:12px;border:1px solid rgba(59,255,136,.3);background:rgba(0,10,5,.7);color:#ecfff3;outline:none}
input:focus{border-color:var(--g);box-shadow:0 0 0 4px rgba(59,255,136,.18)}
button{border:0;background:linear-gradient(100deg,var(--g),#c8ff6a);color:#032010;box-shadow:0 12px 26px -12px var(--g);transition:transform .15s}
button:active{transform:scale(.97)}button:focus-visible{outline:2px solid #fff}
button.x{background:transparent;box-shadow:none;border:1px solid rgba(255,120,120,.5);color:#ff9c9c}
[hidden]{display:none}#msg{min-height:22px;margin:0;text-align:center;color:#ffd77a}
@media (prefers-reduced-motion:reduce){body::before,h1{animation:none}}</style>
<h1>🔗 Linked accounts</h1><p id=msg>Loading…</p>
<section><h2>📧 Google</h2><p id=gs></p><button id=gl hidden>Sign in with Google</button><button id=gu class=x hidden>Unlink Google</button></section>
<section><h2>🏏 STUMPS</h2><p id=ss></p><div id=sf hidden><input id=sid placeholder="Your profile ID, e.g. abcd1234" maxlength=40><button id=sl>Link STUMPS</button></div><button id=su class=x hidden>Unlink STUMPS</button></section>
<script>
const tg=Telegram.WebApp,$=i=>document.getElementById(i);tg.ready();tg.expand();
async function call(p){
  try{const r=await fetch("/api/link"+p,{headers:{"X-Init-Data":tg.initData}}),d=await r.json();
    if(!r.ok)throw Error(d.error||"Something went wrong");
    $("msg").textContent="";if(d.url)tg.openLink(d.url);else show(d)
  }catch(e){$("msg").textContent=e.message}}
function show(d){
  $("gs").textContent=d.email?"✅ "+d.email:"Not linked. Sign-in opens in your browser.";
  $("gl").hidden=!!d.email;$("gu").hidden=!d.email;
  $("ss").textContent=d.stumps?"✅ "+d.stumps:"Not linked. Enter your profile ID.";
  $("sf").hidden=!!d.stumps;$("su").hidden=!d.stumps}
$("gl").onclick=()=>call("/google");
$("sl").onclick=()=>call("/stumps?v="+encodeURIComponent($("sid").value.trim()));
for(const[b,v]of[["gu","google"],["su","stumps"]])$(b).onclick=()=>tg.showConfirm("Unlink this account?",ok=>ok&&call("/unlink?v="+v));
document.addEventListener("visibilitychange",()=>{if(!document.hidden)call("")});
call("");
</script>"""

async def link_cmd(update, ctx):
    m = update.effective_message
    CFG["uname"] = ctx.bot.username
    if update.effective_chat.type != "private":
        kb = InlineKeyboardMarkup([[InlineKeyboardButton("Open bot DM", url=f"https://t.me/{ctx.bot.username}")]])
        return await m.reply_text("Link your accounts in my DM. Send /linkstumps or /linkgoogle there.", reply_markup=kb)
    kb = InlineKeyboardMarkup([[InlineKeyboardButton("🔗 Open linking page", web_app=WebAppInfo(CFG["url"] + "/link"))]])
    await m.reply_text("🔗 <b>Link your accounts</b>\n\nAdd your Google email and STUMPS profile on one page.",
                       parse_mode=ParseMode.HTML, reply_markup=kb)
