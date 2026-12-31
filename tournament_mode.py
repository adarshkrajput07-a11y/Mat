"""Tournament mode for Matrix Cricket Bot.

Team matches only.  Flow:
  Menu -> Tournament -> name -> number of teams -> venue group ids -> import teams
  (manual and/or Auction squads) -> number of groups -> schedule is built automatically.
  /remakeschedule (host, only before any match is played) puts the group matches in A, B, A, B order
  /resetmatch [No] (host) undoes a free win / walkover so the match can be scheduled and played again
  /clearallschedule (host) removes date, time & venue from every unplayed match (asks to confirm)
  /clearschedule [No] (host) removes date, time & venue from ONE unplayed match, e.g. /clearschedule 5
  /schedule scheduled matches, /fixtures matches still waiting for a slot (both paged)
  /hpanel   host panel: venues, date/time/venue per match, fixtures, points table, auto-schedule
  /edittour tournament rules: overs, playing XI size, mode, pick time, timezone, points, Test mode (2 innings a side)
  Teams: /addteam /addcap /addvc /addsquad /removesquad /rmsquad /syncsquad /setsquadsize /squadcap /squadvc /setteamlogo /removesquadlogo /changecap /squad
  Stats: /tourrecords /orangecap /purplecap /mvprace /mytourstats
  Stat fixes (host): /addtourruns [runs] and /addtourwicket [wickets] (reply to / @mention the player; negative numbers take stats away)
  Stages: group -> /endgroupstage -> (Super N: one group, or 2-4 groups with their own points tables)
          -> /startplayoffs -> Qualifier 1 / Eliminator / Qualifier 2 / Final
  /resetsuperstage (host) throws the Super stage away and goes back to the group stage, so /endgroupstage can be done again
  When a match's time arrives the bot first asks the captain / vice captain of BOTH teams to press their
  team's button within 5 minutes (presence check; a team that doesn't show up loses by walkover), then the bot
  does the toss (the winner chooses bat / bowl), then the Playing-XI picker opens for both teams, then the
  match is handed to the Team engine in bot.py.  No team logos are sent when a match starts.
  /dummytourmatch [@Captain1] [@Captain2] (host / sudo / owner) runs a throw-away test match that starts in 5 minutes.

  Live match: /declare (batting captain / host closes the innings), /forfeit (captain: forfeits that match;
  host: /forfeit [Team_Code] removes the team from the whole tournament, even mid-match;
  /unforfeit [Team_Code] brings it back).

bot.py calls setup(<bot module>) and register(app) once, and on_finish() after every match.
"""
import asyncio
import html
import logging
import os
import random
import re
import base64
import contextvars
import functools
import hashlib
import hmac
import io
import json
import textwrap
import unicodedata
import zlib
import time
from datetime import datetime, timedelta, timezone
from zoneinfo import ZoneInfo

from telegram.error import TelegramError
from telegram.ext import (ApplicationHandlerStop, CallbackQueryHandler, CommandHandler,
                          MessageHandler, filters)

B = None                      # the bot.py module (set by setup)
DATA_KEY = "cricket_tournaments"
DB = {"seq": 0, "items": {}}  # persisted
INPUT = {}                    # (chat_id, user_id) -> pending typed answer
PICK = {}                     # (tour_id, match_no) -> playing-XI selection state
TEXT_KINDS = {"tadd", "pbet", "name", "n", "venues", "team", "groups", "vadd", "date", "rule", "auto1", "auto2"}
INPUT_TTL = 600               # a half-finished question is forgotten after 10 minutes
DEFAULT_RULES = {"overs": 5, "playing": 11, "spam_free": True, "pick_secs": 480,
                 "tz": "Asia/Kolkata", "win_pts": 2, "tie_pts": 1, "impact": False, "rebat": False,
                 "impact_who": "any", "impact_max": 1, "either_or": False,
                 "max_bowl": 0, "max_full": 0, "squad_max": 25,  # 0 = no limit (max_bowl / max_full)
                 "test": False}  # True = Test matches (2 innings a side, no over limit)
STATUS_ICON = {"pending": "⏳", "scheduled": "🗓", "lineup": "📝", "live": "🔴", "done": "✅"}


# ------------------------------------------------------------------ bold text everywhere in tournament mode
# Every message the tournament code sends (setup, schedule, tables, results, DMs, /predict ...) goes out in bold,
# quotes included. It is done once, at the Telegram send layer, and only while a tournament handler is running.
_FMT = contextvars.ContextVar("tour_bold", default=False)
_TAG_RE = re.compile(r"(<[^>]*>)")
_TAGNAME_RE = re.compile(r"</?\s*([a-zA-Z][a-zA-Z0-9\-]*)")


def bold_html(s):
    """Wraps every piece of text in <b>. Code / pre blocks can't be bold in Telegram, so they stay as they are."""
    out, code = [], 0
    for tok in _TAG_RE.split(s):
        if not tok:
            continue
        nm = _TAGNAME_RE.match(tok) if tok.startswith("<") and tok.endswith(">") else None
        if nm:
            name = nm.group(1).lower()
            if name in ("b", "strong"):
                continue  # dropped: every text piece gets its own <b> below
            if name in ("code", "pre"):
                code += -1 if tok.startswith("</") else 1
            out.append(tok)
        elif code or not tok.strip():
            out.append(tok)
        else:
            lead = tok[:len(tok) - len(tok.lstrip())]
            tail = tok[len(tok.rstrip()):]
            out.append(f"{lead}<b>{tok.strip()}</b>{tail}")
    return "".join(out)


def _tour_fmt(fn):
    """Marks everything `fn` sends (also the tasks it starts) as tournament-mode output."""
    @functools.wraps(fn)
    async def wrapper(*a, **kw):
        token = _FMT.set(True)
        try:
            return await fn(*a, **kw)
        finally:
            _FMT.reset(token)
    return wrapper


def _bold_call(args, kw, key, idx):
    """-> (args, kw) with the text/caption made bold, or None when it should be sent untouched."""
    if kw.get("entities") or kw.get("caption_entities"):
        return None
    args, kw = list(args), dict(kw)
    if key in kw:
        txt, where = kw[key], "kw"
    elif idx is not None and len(args) == idx + 1:  # nothing positional after the text (parse_mode would be there)
        txt, where = args[idx], "arg"
    else:
        return None
    if not isinstance(txt, str) or not txt.strip():
        return None
    pm = kw.get("parse_mode")
    if pm and str(pm).upper().endswith("HTML"):
        new = bold_html(txt)
    elif not pm:
        new = bold_html(html.escape(txt, quote=False))
        kw["parse_mode"] = "HTML"
    else:
        return None
    if len(new) > (1024 if key == "caption" else 4096):
        return None  # the bold tags would push it over Telegram's length limit
    if where == "kw":
        kw[key] = new
    else:
        args[idx] = new
    return args, kw


def _patch_bot_api():
    from telegram import Bot
    from telegram.error import BadRequest
    if getattr(Bot, "_tour_bold_patched", False):
        return

    def make(orig, key, idx):
        @functools.wraps(orig)
        async def patched(self, *args, **kw):
            if _FMT.get():
                fixed = _bold_call(args, kw, key, idx)
                if fixed:
                    try:
                        return await orig(self, *fixed[0], **fixed[1])
                    except BadRequest as e:
                        if "parse entities" not in str(e).lower():
                            raise  # a real error: let the caller see it
                        # our bold made the text unparsable: send the original instead
            return await orig(self, *args, **kw)
        return patched

    for name, key, idx in (("send_message", "text", 1), ("edit_message_text", "text", 0),
                           ("send_photo", "caption", None), ("send_document", "caption", None),
                           ("send_animation", "caption", None), ("send_video", "caption", None),
                           ("edit_message_caption", "caption", None)):
        orig = getattr(Bot, name, None)
        if orig:
            setattr(Bot, name, make(orig, key, idx))
    Bot._tour_bold_patched = True


# ------------------------------------------------------------------ plumbing
def setup(bot_module):
    global B, DB
    B = bot_module
    data = B.STORE.load_json(DATA_KEY, {"seq": 0, "items": {}})
    if not isinstance(data, dict) or "items" not in data:
        data = {"seq": 0, "items": {}}
    DB = data
    for t in DB["items"].values():
        t["rules"].setdefault("impact", False)
        t["rules"].setdefault("rebat", False)
        t["rules"].setdefault("impact_who", "any")   # who can be impacted: out / notout / any
        t["rules"].setdefault("impact_max", 1)       # impacts per team per match
        t["rules"].setdefault("either_or", False)    # captain may use Impact OR Rebat, not both
        t["rules"].setdefault("test", False)         # Test match format
        t["rules"].setdefault("max_bowl", 0)         # max overs one bowler may bowl (0 = no limit)
        t["rules"].setdefault("squad_max", 25)       # players one team may hold
        t["rules"].setdefault("max_full", 0)         # how many bowlers per team may bowl that maximum (0 = no limit)
        t.setdefault("phase", "group")
        t.setdefault("ngroups", max(1, len(t.get("groups", {}))))
        if t["rules"].get("pick_secs") == 300:  # the old default: squad selection is now 8 minutes
            t["rules"]["pick_secs"] = 480
        for tm in t["teams"].values():
            if not tm.get("code"):
                tm["code"] = _code_for(t, tm["name"])
        for m in t["matches"]:
            if m["status"] in ("lineup", "live"):
                # Keep a live fixture only when bot.py successfully restored its matching
                # TeamGame snapshot. Otherwise fail safely back to the schedule.
                restored = any(
                    getattr(g, "tour", None) == (t["id"], m["no"])
                    and getattr(g, "chat_id", None) == m.get("venue")
                    for g in B.tgames.values()
                )
                if not restored:
                    m["status"] = "scheduled" if (m.get("ts") and m.get("venue")) else "pending"
    if any([_renumber(t) for t in DB["items"].values()]):
        _save()


def _renumber(t):
    """A tournament nothing has been played in yet gets its match numbers in A, B, A, B ... order
    (M1 = Group A, M2 = Group B, M3 = Group A ...). Once a match has started or finished, numbers are never touched."""
    ms = t["matches"]
    if not ms or any(m["status"] in ("lineup", "live", "done") for m in ms):
        return False
    order = _mixed(ms)
    if all(a is b for a, b in zip(order, ms)) and all(m["no"] == i for i, m in enumerate(order, 1)):
        return False
    for i, m in enumerate(order, 1):
        m["no"] = i
    t["matches"] = order
    return True


# ------------------------------------------------------------------ /testtourposter
TEST_POSTER = {}  # (chat id, user id) -> {"names": [...], "logos": [...], "step": 0 or 1, "ts": ...}
TEST_POSTER_SECS = 300


def _test_names(raw):
    """'A vs B', 'A | B', 'A, B' or two single words -> [A, B], else None."""
    parts = re.split(r"\s*[|,]\s*|\s+v/?s\.?\s+", raw.strip(), flags=re.I)
    if len(parts) == 1:
        parts = raw.split()
    parts = [x.replace("_", " ").strip() for x in parts]
    return parts if len(parts) == 2 and all(parts) else None


def _test_pending(chat_id, uid):
    st = TEST_POSTER.get((chat_id, uid))
    if st and time.time() - st["ts"] > TEST_POSTER_SECS:
        TEST_POSTER.pop((chat_id, uid), None)
        return None
    return st


class _TestLogoWait(filters.MessageFilter):
    """True only for a picture from someone whose test poster is waiting for a logo."""

    def filter(self, message):
        return bool(message.from_user and _test_pending(message.chat_id, message.from_user.id))


async def _test_poster_send(msg, st, caption):
    from telegram import ForceReply
    try:
        png = await asyncio.to_thread(_match_poster_png, st["names"][0], st["logos"][0],
                                      st["names"][1], st["logos"][1])
        step = st["step"]
        ask = None
        if step < 2:
            ask = ForceReply(selective=True, input_field_placeholder="Send the team logo")
            caption += (f"\n\n🖼 Now send the logo of <b>Team {step + 1}: {esc(st['names'][step])}</b> "
                        "as a photo, replying to this message.\n"
                        "<code>/testtourposter skip</code> · <code>/testtourposter cancel</code>")
        await B._retry(msg.reply_photo, png, caption=caption, parse_mode=B.HTML, reply_markup=ask, **UPLOAD_WAIT)
        return True
    except Exception:
        logging.getLogger("cricket").exception("test poster failed")
        await msg.reply_text("Could not make the poster. Add " + POSTER_BG + " with /addpng (send it as a file).")
        return False


async def testreminder_cmd(update, ctx):
    """/testreminder [Venue_Link] - previews the match reminder here, with the button opening that link."""
    msg, user = update.message, update.effective_user
    if not (B.owner_ok(update) or any(_can_edit(t, user.id) for t in DB["items"].values())):
        await msg.reply_text("Only the owner, a sudo user or a tournament host can use this.")
        return
    link = (ctx.args[0] if ctx.args else "").strip()
    link = re.sub(r"^(https?://)?(t\.me|telegram\.me)/", "https://t.me/", link)
    if not link.startswith("https://t.me/") or len(link) <= len("https://t.me/"):
        await _reply(msg, "Usage: <code>/testreminder https://t.me/your_venue_group</code>")
        return
    t = {"name": "Test Tournament Season 1", "rules": {"tz": "Asia/Kolkata"}}
    a, b = {"name": "Sydney Thunder", "code": "ST"}, {"name": "Perth Scorchers", "code": "PS"}
    me = B.link(user.id, f"@{user.username}" if user.username else user.full_name)
    venue = f'<a href="{html.escape(link, quote=True)}">Test Venue</a>'
    text = _reminder_text(t, {"no": 1, "group": "A"}, a, b, me, me, venue, _when_text(t, time.time() + 300), 5, locked=True)
    await B.say(ctx, msg.chat_id, text, _venue_kb(link))


async def testtourposter_cmd(update, ctx):
    """/testtourposter [Team1] vs [Team2] - a dummy poster, then asks for each logo. Nothing is saved."""
    msg, user = update.message, update.effective_user
    if not (B.owner_ok(update) or any(_can_edit(t, user.id) for t in DB["items"].values())):
        await msg.reply_text("Only the owner, a sudo user or a tournament host can use this.")
        return
    key = (msg.chat_id, user.id)
    raw = " ".join(ctx.args).strip()
    st = _test_pending(*key)
    if raw.lower() == "cancel":
        TEST_POSTER.pop(key, None)
        await msg.reply_text("Test poster cancelled.")
        return
    if raw.lower() == "skip":
        if not st:
            await msg.reply_text("There is no test poster waiting for a logo.")
            return
        await _test_next(msg, key, st, None)
        return
    names = _test_names(raw)
    if not names:
        await _reply(msg, "Usage: <code>/testtourposter Team1 vs Team2</code>\n"
                          "Example: <code>/testtourposter Midnight Lords vs Shadow Army</code>")
        return
    st = {"names": [n[:40] for n in names], "logos": [None, None], "step": 0, "ts": time.time()}
    TEST_POSTER[key] = st
    if not await _test_poster_send(msg, st, "🧪 <b>Dummy poster</b>"):
        TEST_POSTER.pop(key, None)


async def _test_next(msg, key, st, logo):
    """Stores the logo (None = skipped) and asks for the next one, or sends the final poster."""
    step = st["step"]
    if step > 1:
        return
    st["logos"][step], st["step"], st["ts"] = logo, step + 1, time.time()
    if st["step"] == 2:
        TEST_POSTER.pop(key, None)
        await _test_poster_send(msg, st, "✅ <b>Test poster ready</b>")
    else:
        await _test_poster_send(msg, st, f"✅ Team 1 {'logo added' if logo else 'skipped'}")


async def testtourposter_logo(update, ctx):
    msg, user = update.message, update.effective_user
    key = (msg.chat_id, user.id)
    st = _test_pending(*key)
    if not st:
        return
    pic = msg.photo[-1] if msg.photo else msg.document
    step = st["step"]
    try:
        f = await ctx.bot.get_file(pic.file_id)
        data = bytes(await f.download_as_bytearray())
    except Exception:
        logging.getLogger("cricket").exception("test logo download failed")
        await msg.reply_text("I couldn't download that picture, send it again.")
        return
    if TEST_POSTER.get(key) is st and st["step"] == step:  # not cancelled or answered meanwhile
        await _test_next(msg, key, st, data)


# ------------------------------------------------------------------ /linkteamgc: a team's own group
def _linked(chat_id):
    """(tournament, team) pairs linked to this group, running tournaments only, newest first."""
    return [(t, tm) for t in sorted(_all_tours(), key=lambda x: -x["id"]) if t.get("phase") != "done"
            for tm in t["teams"].values() if tm.get("gc") == chat_id]


def _can_link(t, tm, user):
    """Host / co-host / sudo / owner, or the team's captain or vice-captain."""
    if _can_edit(t, user.id):
        return True
    leads = (tm.get("cap"), tm.get("vc"))
    if user.id in leads:
        return True
    uname = f"@{user.username}".lower() if user.username else None  # captain saved by username only
    return any(p["uid"] in leads and str(p["name"]).lower() == uname for p in tm["players"]) if uname else False


async def linkteamgc_cmd(update, ctx):
    """/linkteamgc [Team_Code] - makes this group the team's group (match reminders, /schedule, caps, /mvp)."""
    msg, user = update.message, update.effective_user
    if not _in_group(update):
        await msg.reply_text("Use this inside your team's group.")
        return
    code = " ".join(ctx.args or [])
    if not code:
        await _reply(msg, "Usage: <code>/linkteamgc [Team_Code]</code>")
        return
    found = [(t, _find_team(t, code)) for t in sorted(_all_tours(), key=lambda x: -x["id"]) if t.get("phase") != "done"]
    found = [(t, tm) for t, tm in found if tm]
    if not found:
        await msg.reply_text("I couldn't find that team in a running tournament.")
        return
    pick = next(((t, tm) for t, tm in found if _can_link(t, tm, user)), None)
    if not pick:
        await msg.reply_text("Only the team's captain, vice-captain or a tournament host can link this group.")
        return
    t, tm = pick
    for _, old in _linked(msg.chat_id):  # one group belongs to one team
        old.pop("gc", None)
    tm["gc"] = msg.chat_id
    _save()
    await _reply(msg, f"✅ This group is now linked to <b>{esc(tm['name'])}</b> ({esc(t['name'])}).\n\n"
                      "You can use /schedule /orangecap /purplecap /mvp here. "
                      "Match reminders: 12 hours, 30, 15, 10 and 5 minutes before.")


def register(app):
    _before = {id(h) for hs in app.handlers.values() for h in hs}
    _patch_bot_api()
    app.add_handler(CallbackQueryHandler(tour_cb, pattern=r"^tour:"))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND & _Pending(), on_text))
    app.add_handler(CommandHandler("hpanel", hpanel_cmd))
    app.add_handler(CommandHandler(["tours", "tour"], tours_cmd))
    app.add_handler(CallbackQueryHandler(_tsq_cb, pattern=r"^tsq:"))
    app.add_handler(CommandHandler("tourhost", tourhost_cmd))
    app.add_handler(CommandHandler("edittour", edittour_cmd))
    app.add_handler(CommandHandler("gid", gid_cmd))
    app.add_handler(CommandHandler("linkteamgc", linkteamgc_cmd))
    for name, fn in (("testpurple", testpurple_cmd), ("testorange", testorange_cmd), ("testmvp", testmvp_cmd),
                     ("testtourchampion", testtourchampion_cmd)):
        app.add_handler(CommandHandler(name, fn))
    for name, fn in (("addteam", addteam_cmd), ("addcap", addcap_cmd), ("addvc", addvc_cmd),
                     ("squadcap", squadcap_cmd), ("squadvc", squadvc_cmd), ("addsquad", addsquad_cmd), ("rmsquad", removesquad_cmd),
                     ("removesquad", removesquad_cmd), ("syncsquad", syncsquad_cmd), ("setsquadsize", setsquadsize_cmd), ("delteam", delteam_cmd),
                     ("mysquad", mysquad_cmd), ("mytourstats", mytourstats_cmd), ("tourrecords", tourrecords_cmd), ("orangecap", orangecap_cmd),
                     ("purplecap", purplecap_cmd), (["mvprace", "mvp"], mvprace_cmd),
                     ("addtourruns", addtourruns_cmd), ("addtourwicket", addtourwicket_cmd),
                     ("addtourwickets", addtourwicket_cmd),
                     ("endgroupstage", endgroupstage_cmd), ("startplayoffs", startplayoffs_cmd),
                     ("resetsuperstage", resetsuperstage_cmd)):
        app.add_handler(CommandHandler(name, fn))
    app.add_handler(CommandHandler("testtourposter", testtourposter_cmd))
    app.add_handler(CommandHandler(["testreminder", "testreaminder"], testreminder_cmd))
    app.add_handler(MessageHandler((filters.PHOTO | filters.Document.IMAGE) & ~filters.CaptionRegex(r"^/")
                                   & _TestLogoWait(), testtourposter_logo), group=7)
    # match-time lock: runs before every other handler (group -1)
    app.add_handler(CommandHandler("squadsize", _squadsize_hook, filters=filters.ChatType.GROUPS), group=-100)
    app.add_handler(CommandHandler(["start", "1v1", "vsbot"], _lock_cmd, filters=filters.ChatType.GROUPS), group=-1)
    app.add_handler(CommandHandler(["join", "joingame"], _lock_join_cmd, filters=filters.ChatType.GROUPS), group=-1)
    app.add_handler(CallbackQueryHandler(_lock_cb, pattern=r"^(mode:(solo|team)|auction:start|tour:new|t:again|again:.*)$"), group=-1)
    app.add_handler(CommandHandler("schedule", schedule_cmd))
    app.add_handler(CommandHandler("fixtures", fixtures_cmd))
    app.add_handler(CommandHandler("predict", predict_cmd))
    app.add_handler(CommandHandler("savetour", savetour_cmd))
    app.add_handler(CommandHandler("matchid", matchid_cmd))
    app.add_handler(CommandHandler("restoretour", restoretour_cmd))
    app.add_handler(CommandHandler("remakeschedule", remakeschedule_cmd))
    app.add_handler(CommandHandler("clearallschedule", clearallschedule_cmd))
    app.add_handler(CommandHandler(["clearschedule", "clearfixture"], clearschedule_cmd))
    app.add_handler(CommandHandler(["timezone", "settimezone"], timezone_cmd))
    app.add_handler(CommandHandler(["pointstable", "points"], pointstable_cmd))
    app.add_handler(CommandHandler("endtour", endtour_cmd))
    app.add_handler(CommandHandler("deltour", deltour_cmd))
    app.add_handler(CommandHandler(["checktag", "checktags"], checktag_cmd, block=False))
    app.add_handler(CommandHandler("restoredeltour", restoredeltour_cmd))
    app.add_handler(CallbackQueryHandler(_restoredel_cb, pattern=r"^rdt:\d+$"))
    app.add_handler(CommandHandler("freewin", freewin_cmd))
    app.add_handler(CommandHandler("resetmatch", resetmatch_cmd))
    app.add_handler(CommandHandler("forfeit", forfeit_cmd))
    app.add_handler(CommandHandler("unforfeit", unforfeit_cmd))
    app.add_handler(CommandHandler("dummytourmatch", dummytourmatch_cmd, filters=filters.ChatType.GROUPS))
    app.add_handler(CommandHandler("declare", declare_cmd, filters=filters.ChatType.GROUPS & _TourGame()))
    app.add_handler(CallbackQueryHandler(_declare_cb, pattern=r"^dcl:(yes|no):\d+:\d+$"))
    app.add_handler(CallbackQueryHandler(_mf_cb, pattern=r"^mf:(yes|no):\d+:[AB]$"))
    app.add_handler(CommandHandler("toursquad", toursquad_cmd))
    # /squad is the tournament squads' command (the auction no longer has /squad, /squads or /addsquad)
    app.add_handler(CommandHandler("squad", squad_cmd))
    # /setteamlogo (and its old name /squadlogo) sets the logo of a TOURNAMENT team; the auction has no /teamlogo any more
    app.add_handler(CommandHandler(["setteamlogo", "squadlogo"], squadlogo_cmd))
    app.add_handler(CommandHandler(["removesquadlogo", "removesquallogo"], removesquadlogo_cmd))
    app.add_handler(MessageHandler(filters.CaptionRegex(r"^/(setteamlogo|squadlogo)"), squadlogo_cmd))
    # inside a live tournament match /changecap is handled here; every other chat falls through to bot.py
    app.add_handler(CommandHandler("changecap", changecap_live,
                                   filters=filters.ChatType.GROUPS & _TourGame()))
    # tournament commands work in a group only if it is a venue of a tournament (DMs are unchanged)
    free = {hpanel_cmd, edittour_cmd, gid_cmd, tourhost_cmd, savetour_cmd, restoretour_cmd, dummytourmatch_cmd,
            _squadsize_hook, setsquadsize_cmd, _lock_cmd, _lock_join_cmd, declare_cmd, changecap_live, tours_cmd,
            deltour_cmd, restoredeltour_cmd, endtour_cmd, checktag_cmd,
            testtourposter_cmd, testtourposter_logo, testreminder_cmd, linkteamgc_cmd}
    for _hs in app.handlers.values():
        for _h in _hs:
            if (id(_h) not in _before and isinstance(_h, (CommandHandler, MessageHandler))
                    and _h.callback is not on_text and _h.callback not in free):
                _h.callback = _venue_only(_h.callback)
    for _hs in app.handlers.values():  # everything these handlers send is bold
        for _h in _hs:
            if id(_h) not in _before and hasattr(_h, "callback"):
                _h.callback = _tour_fmt(_h.callback)
    app.job_queue.run_repeating(_flush_job, interval=2, first=2)
    app.job_queue.run_repeating(_tag_job, interval=30, first=15)
    app.job_queue.run_repeating(tick, interval=5, first=5, job_kwargs={"misfire_grace_time": 30, "coalesce": True})


# ------------------------------------------------------------------ member tags in venue groups
_TAG_WAIT = {}  # (chat, uid) or chat -> time before which we do not try again


def _tag_text(tm, uid):
    role = "Cap" if uid == tm.get("cap") else ("VC" if uid == tm.get("vc") else "Player")
    code = re.sub(r"[^A-Za-z0-9]", "", str(tm.get("code") or "")) or "T"
    return f"{code[:15 - len(role)]} {role}"  # Telegram allows 16 characters, no emoji


def _wanted_tags():
    """{"chat:uid": tag} for every squad member in every venue of a running tournament (newest one wins)."""
    out = {}
    for t in sorted(DB["items"].values(), key=lambda x: x["id"]):
        if t.get("dummy") or t.get("phase") == "done":
            continue
        busy = any(m["status"] in ("lineup", "live") for m in t["matches"])
        for tm in t["teams"].values():
            if not busy:
                _link_ghosts(tm)  # @usernames the bot has seen since registration get their real id
            for p in tm["players"]:
                uid = p.get("uid")
                if isinstance(uid, int) and uid > 0:  # negative = player the bot has never seen
                    for v in t["venues"]:
                        out[f"{v['id']}:{uid}"] = _tag_text(tm, uid)
    return out


async def _tag_job(ctx):
    """Makes the group tags match the squads. At most 15 changes per run, to stay clear of flood limits."""
    want, have, now = _wanted_tags(), DB.setdefault("tags", {}), time.time()
    calls = 0
    keys = sorted(set(want) | set(have), key=lambda k: _TAG_WAIT.get(tuple(map(int, k.split(":"))), 0))
    for key in keys:
        tag = want.get(key, "")  # "" removes a tag the bot set earlier
        if have.get(key, "") == tag:
            continue
        chat, uid = map(int, key.split(":"))
        if now < max(_TAG_WAIT.get(chat, 0), _TAG_WAIT.get((chat, uid), 0)):
            continue
        if calls >= 15:
            break
        calls += 1
        try:
            await ctx.bot.do_api_request("setChatMemberTag",
                                         api_kwargs={"chat_id": chat, "user_id": uid, "tag": tag})
        except TelegramError as e:
            print("[tournament] tag failed:", chat, uid, e)
            if "right" in str(e).lower() or "flood" in str(e).lower():
                _TAG_WAIT[chat] = now + 600  # no permission / flood: leave this group alone for a while
            else:
                _TAG_WAIT[(chat, uid)] = now + 3600  # not in the group yet, is an admin, ...
            continue
        if tag:
            have[key] = tag
        else:
            have.pop(key, None)
        _save()


async def checktag_cmd(update, ctx):
    """/checktag - in a venue group: tags every squad member now and says who could not be tagged, and why."""
    msg, uid, chat = update.message, update.effective_user.id, update.effective_chat.id
    here = [t for t in _all_tours() if any(v["id"] == chat for v in t["venues"])]
    live = [t for t in here if t.get("phase") != "done"]
    if not live:
        await msg.reply_text("The tournament of this group has ended, so it gets no tags." if here else
                             "This group is not a venue of any tournament. Add it as a venue in /hpanel.")
        return
    if not any(_can_edit(t, uid) for t in live):
        await msg.reply_text("Only the tournament host or a sudo user can do this.")
        return
    try:
        me = await ctx.bot.get_chat_member(chat, ctx.bot.id)
        admins = {a.user.id for a in await ctx.bot.get_chat_administrators(chat)}
    except TelegramError as e:
        await msg.reply_text(f"Couldn't check this group: {e}")
        return
    if me.status != "administrator" or not me.to_dict().get("can_manage_tags"):
        await msg.reply_text("Make me an admin here with the Manage Tags permission, then send /checktag again.")
        return
    status = await msg.reply_text("🔎 Checking tags...")
    want, have = _wanted_tags(), DB.setdefault("tags", {})
    names = {p["uid"]: p["name"] for t in live for tm in t["teams"].values() for p in tm["players"]}
    done, bad = 0, [f"{n}: bot hasn't seen this account yet" for u, n in names.items() if u < 0]
    # a bot can't list a group's members, so ask about the squad players 15 at a time and tag only those here
    real, here_now = [u for u in names if u > 0], []
    for i in range(0, len(real), 15):
        part = real[i:i + 15]
        res = await asyncio.gather(*(ctx.bot.get_chat_member(chat, u) for u in part), return_exceptions=True)
        here_now += [u for u, r in zip(part, res)
                     if not isinstance(r, BaseException) and r.status not in ("left", "kicked")]
        await asyncio.sleep(0.5)
    away = len(real) - len(here_now)
    for u in here_now:
        name = names[u]
        tag = want.get(f"{chat}:{u}")
        if u < 0 or not tag:
            continue
        if u in admins:
            bad.append(f"{name}: is a group admin/owner")
            continue
        try:
            await ctx.bot.do_api_request("setChatMemberTag",
                                         api_kwargs={"chat_id": chat, "user_id": u, "tag": tag})
            have[f"{chat}:{u}"] = tag
            done += 1
        except Exception as e:  # always report, never stop silently
            bad.append(f"{name}: {e}")
            if "flood" in str(e).lower():
                bad.append("Stopped by Telegram's flood limit. Try /checktag again later.")
                break
        await asyncio.sleep(0.5)
    _save()
    text = f"🏷 Tagged: {done}\n⚠️ Not tagged: {len(bad)}\n🚪 Squad players not found in this group: {away}"
    if bad:
        text += "\n\n" + "\n".join(bad[-40:])
    await msg.reply_text(text[:4000])


_SAVE = {"last": 0.0, "dirty": False}
SAVE_GAP = 2.0  # seconds: changes inside this window are written together by the flush job


def _write_db():
    try:
        B.STORE.save_json(DATA_KEY, DB)
        _SAVE["last"], _SAVE["dirty"] = time.time(), False
    except Exception as e:
        print("[tournament] could not save:", e)


def _save():
    """Writes at once when the last write was a while ago; a burst of changes is written once by _flush_job."""
    if time.time() - _SAVE["last"] >= SAVE_GAP:
        _write_db()
    else:
        _SAVE["dirty"] = True


def flush():
    if _SAVE["dirty"]:
        _write_db()


async def _flush_job(ctx):
    flush()


class _Pending(filters.MessageFilter):
    """Only lets a text message through while this user is answering one of our questions."""

    def filter(self, message):
        if not message.from_user:
            return False
        key = (message.chat_id, message.from_user.id)
        st = INPUT.get(key)
        if not st:
            return False
        if time.time() - st["ts"] > INPUT_TTL or st["kind"] not in TEXT_KINDS:
            if time.time() - st["ts"] > INPUT_TTL:
                INPUT.pop(key, None)
            return False
        return message.chat_id not in B.games and message.chat_id not in B.tgames


def btn(text, data):
    return B.Btn(text, callback_data=data)


def kb(rows):
    return B.Markup(rows)


_ENT = re.compile(r"(&\w+;|&#\d+;)")


def fancy(s):
    """ASCII letters/digits -> bold sans-serif Unicode (a cleaner look than plain bold); HTML entities are kept."""
    def conv(ch):
        if "A" <= ch <= "Z":
            return chr(0x1D5D4 + ord(ch) - 65)
        if "a" <= ch <= "z":
            return chr(0x1D5EE + ord(ch) - 97)
        if "0" <= ch <= "9":
            return chr(0x1D7EC + ord(ch) - 48)
        return ch
    return "".join(p if _ENT.fullmatch(p) else "".join(conv(c) for c in p) for p in _ENT.split(s))


def head(title):
    return f"<b>『 {fancy(title)} 』</b>\n{B.LINE}\n"


def quote(text):
    """A Telegram block quote - used for hints, rules and notes so they stand apart from the main content."""
    return f"<blockquote>{text}</blockquote>"


async def _banner(ctx, chat, key, caption):
    """Sends the image/GIF/video saved with /addfile <key>, if there is one (nothing otherwise)."""
    if getattr(B, "MEDIA", {}).get(key):
        try:
            await B.say_media(ctx, chat, key, caption)
        except TelegramError:
            pass


async def _send_logo(ctx, chat, tm, caption):
    val = tm.get("logo")
    if not val:
        return False
    kind, fid = val.split(":", 1)
    send = {"photo": ctx.bot.send_photo, "video": ctx.bot.send_video,
            "animation": ctx.bot.send_animation}.get(kind)
    try:
        await send(chat, fid, caption=caption, parse_mode=B.HTML)
        return True
    except Exception:
        return False


def esc(s):
    return html.escape(str(s))


def _tnorm(text):
    """Lower-case words only, so emoji, punctuation and extra spaces never break a name match."""
    return " ".join(re.findall(r"\w+", B.plain(str(text)).lower()))


def _tcode(t):
    """The short code of a tournament: its initials (Diamond Playzone S1 -> DPS)."""
    ini = "".join(w[0] for w in re.findall(r"\w+", t["name"])).upper()
    return ini or str(t["id"])


def _tcode_show(t):
    """The code for display; adds the number when another tournament has the same initials."""
    code = _tcode(t)
    if sum(1 for x in DB["items"].values() if not x.get("dummy") and _tcode(x) == code) > 1:
        return f"{code} · #{t['id']}"
    return code


def _all_tours():
    return [t for t in DB["items"].values() if not t.get("dummy")]


def _match_tours(key, cands):
    """Tournaments whose full name, code (initials) or number equals `key`."""
    k = _tnorm(key)
    return [t for t in cands if k and k in (_tnorm(t["name"]), _tcode(t).lower(), str(t["id"]))]


def _tour(tid):
    return DB["items"].get(str(tid))


def _is_host(t, uid):
    """The tournament's main host, a co-host added with /tourhost, or the bot owner."""
    return uid == t["host_id"] or uid in t.get("cohosts", ()) or uid in B.OWNER_IDS


def _match(t, no):
    return next((m for m in t["matches"] if m["no"] == int(no)), None)


def _tname(t, tid):
    return t["teams"][tid]["name"]


def _vtitle(t, vid):
    v = next((v for v in t["venues"] if v["id"] == vid), None)
    return v["title"] if v else "—"


def _vlink(t, vid):
    """The venue's name as a blue, tappable link that opens the group's join page (plain text if no link is known)."""
    v = next((v for v in t["venues"] if v["id"] == vid), None)
    if not v:
        return "—"
    url = v.get("link")
    if url and url.startswith("https://"):
        return f'<a href="{html.escape(url, quote=True)}">{esc(v["title"])}</a>'
    return esc(v["title"])


async def _group_link(ctx, cid, chat=None):
    """Best-effort join link of a group: public @username link, else the group's invite link, else a new one.
    (A private group needs the bot to be an admin with the 'invite users' right.)"""
    try:
        chat = chat or await ctx.bot.get_chat(cid)
        if getattr(chat, "username", None):
            return f"https://t.me/{chat.username}"
        if getattr(chat, "invite_link", None):
            return chat.invite_link
        made = await ctx.bot.create_chat_invite_link(cid, name="Tournament match")  # doesn't revoke the old links
        return made.invite_link
    except TelegramError:
        return None


async def _fill_links(ctx, t):
    """Makes sure every venue has a join link saved (retries a missing one at most every 10 minutes)."""
    changed = False
    for v in t["venues"]:
        if v.get("link") or time.time() - v.get("link_ts", 0) < 600:
            continue
        v["link_ts"] = time.time()
        url = await _group_link(ctx, v["id"])
        if url:
            v["link"] = url
        changed = True
    if changed:
        _save()


async def _ask(ctx, chat_id, text, uid, st):
    st["ts"] = time.time()
    INPUT[(chat_id, uid)] = st
    await B.say(ctx, chat_id, text, kb([[btn("✖️ Cancel", "tour:wc")]]))


# ------------------------------------------------------------------ time helpers
def _tz(name):
    m = re.fullmatch(r"([+-])(\d{1,2})(?::?(\d{2}))?", (name or "").strip())
    if m:
        sign = -1 if m.group(1) == "-" else 1
        return timezone(sign * timedelta(hours=int(m.group(2)), minutes=int(m.group(3) or 0)))
    try:
        return ZoneInfo(name)
    except Exception:
        return timezone(timedelta(hours=5, minutes=30))


def _tz_ok(name):
    return bool(re.fullmatch(r"([+-])(\d{1,2})(?::?(\d{2}))?", name.strip())) or _zone_exists(name)


def _zone_exists(name):
    try:
        ZoneInfo(name)
        return True
    except Exception:
        return False


def fmt_ts(ts, tzname):
    return datetime.fromtimestamp(ts, _tz(tzname)).strftime("%d %b, %I:%M %p")


_HM = re.compile(r"(\d{1,2}):(\d{2})\s*(am|pm)?")
_AP = re.compile(r"(\d{1,2})\s*(am|pm)")
_DATE = re.compile(r"(\d{1,2})[-/.](\d{1,2})(?:[-/.](\d{2,4}))?")


def parse_when(text, tzname, now=None):
    """'15-11-2026 18:30', '15/11 6:30pm', 'tomorrow 20:00', '21:00' (today) -> unix time or None."""
    tz = _tz(tzname)
    now = now or datetime.now(tz)
    s = text.strip().lower()
    tm = _HM.search(s)
    if tm:
        h, mi, ap = int(tm.group(1)), int(tm.group(2)), tm.group(3)
    else:
        tm = _AP.search(s)
        if not tm:
            return None
        h, mi, ap = int(tm.group(1)), 0, tm.group(2)
    if ap:
        if not 1 <= h <= 12:
            return None
        h = h % 12 + (12 if ap == "pm" else 0)
    if h > 23 or mi > 59:
        return None
    rest = (s[:tm.start()] + " " + s[tm.end():]).strip()
    dm = _DATE.search(rest)
    try:
        if dm:
            y = dm.group(3)
            y = (int(y) + 2000 if len(y) == 2 else int(y)) if y else now.year
            dt = datetime(y, int(dm.group(2)), int(dm.group(1)), h, mi, tzinfo=tz)
        else:
            base = now + timedelta(days=1) if ("tomorrow" in rest or "tmrw" in rest) else now
            dt = base.replace(hour=h, minute=mi, second=0, microsecond=0)
    except ValueError:
        return None
    return int(dt.timestamp())


# ------------------------------------------------------------------ pure tournament logic
def split_groups(team_ids, g):
    """Shuffle the teams and deal them into g groups as evenly as possible (14 -> 7 + 7)."""
    ids = list(team_ids)
    random.shuffle(ids)
    base, extra = divmod(len(ids), g)
    out, i = {}, 0
    for k in range(g):
        size = base + (1 if k < extra else 0)
        out[chr(65 + k)] = ids[i:i + size]
        i += size
    return out


def round_robin(ids):
    """Circle method: list of rounds, each a list of (a, b) pairs; every pair meets once."""
    ids = list(ids)
    if len(ids) % 2:
        ids.append(None)
    n, rounds = len(ids), []
    for _ in range(n - 1):
        rounds.append([(ids[i], ids[n - 1 - i]) for i in range(n // 2)
                       if ids[i] is not None and ids[n - 1 - i] is not None])
        ids = [ids[0]] + [ids[-1]] + ids[1:-1]
    return rounds


def build_matches(groups, start_no=0, stage="group", legs=1):
    """legs=2: every pair meets twice, the second leg with the two sides swapped."""
    per_group = {g: round_robin(ids) for g, ids in groups.items()}
    if legs == 2:
        per_group = {g: rounds + [[(b, a) for a, b in r] for r in rounds] for g, rounds in per_group.items()}
    matches, no = [], start_no
    for r in range(max((len(x) for x in per_group.values()), default=0)):
        width = max((len(rounds[r]) for rounds in per_group.values() if r < len(rounds)), default=0)
        for i in range(width):  # round 1: A, B, A, B ... then round 2 ...
            for g, rounds in per_group.items():
                if r < len(rounds) and i < len(rounds[r]):
                    a, b = rounds[r][i]
                    no += 1
                    matches.append({"no": no, "group": g, "round": r + 1, "a": a, "b": b,
                                    "ts": None, "venue": None, "status": "pending", "res": None,
                                    "stage": stage})
    return matches


_STAGE_RANK = {"group": 0, "super": 1, "playoff": 2}


def _mixed(ms):
    """Matches in play order: round by round, groups alternating (A, B, A, B ...). Also fixes the order of
    tournaments that were built before, without changing any match number."""
    seen, keyed = {}, []
    for m in sorted(ms, key=lambda x: x["no"]):
        st = m.get("stage", "group")
        if st != "group":
            keyed.append(((_STAGE_RANK.get(st, 9), 0, 0, "", m["no"]), m))
            continue
        k = (m["group"], m.get("round", 1))
        i = seen.get(k, 0)
        seen[k] = i + 1
        keyed.append(((0, m.get("round", 1), i, str(m["group"]), m["no"]), m))
    return [m for _, m in sorted(keyed, key=lambda x: x[0])]


def standings(t, stage="group"):
    rows = {tid: {"tid": tid, "p": 0, "w": 0, "l": 0, "t": 0, "pts": 0,
                  "rf": 0, "bf": 0, "ra": 0, "bb": 0, "nrr": 0.0} for tid in t["teams"]}
    rules = t["rules"]
    for m in t["matches"]:
        r = m.get("res")
        if m["status"] != "done" or not r or m.get("stage", "group") != stage:
            continue
        for x, key, okey in ((m["a"], "a", "b"), (m["b"], "b", "a")):
            row = rows[x]
            row["p"] += 1
            if r["winner"] == x:
                row["w"] += 1
                row["pts"] += rules["win_pts"]
            elif r["winner"] is None:
                row["t"] += 1
                row["pts"] += rules["tie_pts"]
            else:
                row["l"] += 1
            row["rf"] += r[key]["score"]
            row["bf"] += r[key]["faced"]
            row["ra"] += r[okey]["score"]
            row["bb"] += r[okey]["faced"]
    for row in rows.values():
        f = row["rf"] / (row["bf"] / 6) if row["bf"] else 0.0
        a = row["ra"] / (row["bb"] / 6) if row["bb"] else 0.0
        row["nrr"] = f - a
    return rows


def _rank_key(t):
    return lambda r: (-r["pts"], -r["nrr"], -r["w"], t["teams"][r["tid"]]["name"].lower())


def ranked(t, tids, stage="group"):
    st = standings(t, stage)
    return sorted((st[x] for x in tids), key=_rank_key(t))


def table_text(t, stage="group", only=None):
    out = []
    if stage == "super":
        groups = _super_groups(t)
    else:
        groups = t["groups"]
    for gname, tids in groups.items():
        if only and gname != only:
            continue
        lines = [f"{'Team':<12}{'P':>2}{'W':>3}{'L':>3}{'T':>3}{'Pts':>4}{'NRR':>7}"]
        for r in ranked(t, tids, stage):
            lines.append(f"{t['teams'][r['tid']]['name'][:12]:<12}{r['p']:>2}{r['w']:>3}{r['l']:>3}"
                         f"{r['t']:>3}{r['pts']:>4}{r['nrr']:>+7.2f}")
        title = _sg_title(t, gname, tids) if stage == "super" else f"GROUP {gname}"
        out.append(f"<b>{title}</b>\n<pre>{esc(chr(10).join(lines))}</pre>")
    return "\n".join(out)


def _super_groups(t):
    """{name: [team ids]} of the Super stage: 'S1', 'S2'... when it was split, one 'S' group otherwise."""
    sp = t.get("super") or {}
    return sp.get("groups") or ({"S": sp["teams"]} if sp.get("teams") else {})


def _sg_title(t, gname, tids):
    if len(_super_groups(t)) <= 1:
        return f"SUPER {len(tids)}"
    return f"SUPER {len(t['super']['teams'])} · GROUP {str(gname).lstrip('S') or gname}"


def _split_super(ids, n):
    """Snake draft of the seeded qualifiers into n Super groups (1st -> G1, 2nd -> G2, ... 2n-th -> G1 ...)."""
    names = [f"S{i + 1}" for i in range(n)]
    groups = {g: [] for g in names}
    for idx, tid in enumerate(ids):
        r, c = divmod(idx, n)
        groups[names[c if r % 2 == 0 else n - 1 - c]].append(tid)
    return groups


def _super_adv(t):
    """How many teams of EACH Super group are sure to reach the playoffs (4 for a single group)."""
    n = len(_super_groups(t))
    return 4 if n <= 1 else max(1, 4 // n)


def _super_seeds(t):
    """The 4 playoff teams: best places first (all group winners, then runners-up ...), ties by points / NRR."""
    cand = []
    for tids in _super_groups(t).values():
        for pos, r in enumerate(ranked(t, tids, "super")):
            cand.append((pos, -r["pts"], -r["nrr"], -r["w"], r["tid"]))
    cand.sort()
    return [c[4] for c in cand[:4]]


def _super_done_text(t):
    n, ng = len(t["super"]["teams"]), len(_super_groups(t))
    host = B.link(t["host_id"], t["host_name"])
    if ng <= 1:
        rule = "(the top 4 go through)"
    elif 4 % ng:
        rule = "(every group winner + the best of the rest go through)"
    else:
        rule = f"(the top {4 // ng} of each group go through)"
    return f"\n{B.LINE}\n⚡ <b>Super {n} complete!</b>\n👑 {host}: send <b>/startplayoffs</b> {rule}."


def table_all(t):
    s = table_text(t, "group")
    if t.get("super"):
        s += "\n" + table_text(t, "super")
    return s


PO_LABEL = {"q1": "QUALIFIER 1", "el": "ELIMINATOR", "q2": "QUALIFIER 2", "final": "FINAL"}


def mtitle(m):
    s = m.get("stage", "group")
    if s == "playoff":
        return PO_LABEL.get(m.get("key"), "PLAYOFF")
    if s == "super":
        g = str(m.get("group", "S"))
        return "SUPER STAGE" if g == "S" else f"SUPER STAGE · GROUP {g.lstrip('S') or g}"
    return f"GROUP {m['group']}"


def _status(m):
    if m["status"] in ("pending", "scheduled"):
        m["status"] = "scheduled" if (m.get("ts") and m.get("venue")) else "pending"


def mline(t, m):
    a, b = _tname(t, m["a"]), _tname(t, m["b"])
    when = fmt_ts(m["ts"], t["rules"]["tz"]) if m.get("ts") else "no time"
    where = _vtitle(t, m["venue"]) if m.get("venue") else "no venue"
    tag = (f" · <i>{mtitle(m).title()}</i>" if m.get("stage") == "playoff"
           else f" · <i>Super G{str(m['group']).lstrip('S')}</i>"
           if m.get("stage") == "super" and str(m.get("group", "S")) != "S" else "")
    dot = (GROUP_DOT.get(str(m.get("group")), "🔹") + " ") if m.get("stage", "group") == "group" else ""
    s = f"{STATUS_ICON[m['status']]} {dot}<b>M{m['no']}</b>{tag} · <b>{esc(a)}</b> vs <b>{esc(b)}</b>"
    if m["status"] == "done" and m.get("res"):
        return s + f"\n   ┗ 🏆 {esc(m['res']['text'])}"
    return s + f"\n   ┣ 🗓 {when}\n   ┗ 🏟 {esc(where)}"


# ------------------------------------------------------------------ auction squad import (best effort)
UID_KEYS = ("uid", "user_id", "userid", "telegram_id", "tg_id", "id")
NAME_KEYS = ("name", "player", "full_name", "player_name")
PL_KEYS = ("players", "squad", "members", "team_players", "roster")
TEAM_KEYS = ("name", "team", "team_name", "title")
CAP_KEYS = ("captain_id", "manager_id", "captain", "manager", "cap", "owner", "manager_username", "mgr")
VC_KEYS = ("vc_id", "vc", "vice_captain", "vicecaptain", "vice", "vc_username")


def _uname_of(uid):
    for u, (i, n) in B.known_unames.items():
        if i == uid:
            return n
    return f"Player {uid}"


def _ghost(name):
    """A stand-in id for a saved player the bot has never seen (no username, or never messaged the bot),
    so the player stays in the squad instead of being dropped. Negative = not a real Telegram id."""
    name = str(name).strip()
    key = name.lstrip("@").lower()
    if not key:
        return None
    return {"uid": -(10_000_000 + zlib.crc32(key.encode()) % 900_000_000), "name": name, "ghost": True}


def _player(x):
    """int / 'Name | @user | 123456789' / {uid, name, ...} -> {"uid", "name"} or None."""
    if isinstance(x, bool):
        return None
    if isinstance(x, int):
        return {"uid": x, "name": _uname_of(x)} if abs(x) >= 10000 else None
    if isinstance(x, str):
        m = re.search(r"(?<!\d)\d{5,}(?!\d)", x)
        if not m:
            hit = B.known_unames.get(x.strip().lstrip("@").lower())
            return {"uid": hit[0], "name": hit[1]} if hit else _ghost(x.split("|")[0])
        name = x.split("|")[0].strip() or _uname_of(int(m.group()))
        return {"uid": int(m.group()), "name": name}
    if isinstance(x, dict):
        uid = None
        for k in UID_KEYS:
            v = str(x.get(k, "")).strip()
            if v.lstrip("-").isdigit() and len(v.lstrip("-")) >= 5:
                uid = int(v)
                break
        if uid is None:  # saved auction squads keep only @username: find the id of a user the bot has seen
            for k in ("username", "user", "handle"):
                hit = B.known_unames.get(str(x.get(k) or "").strip().lstrip("@").lower())
                if hit:
                    uid = hit[0]
                    break
        if uid is None:
            nm = next((str(x[k]) for k in ("username", "user", "handle") if x.get(k)), None) or \
                 next((str(x[k]) for k in NAME_KEYS if x.get(k)), None)
            if nm and not str(nm).startswith("@") and x.get("username"):
                nm = "@" + str(nm)
            return _ghost(nm) if nm else None
        name = next((str(x[k]) for k in NAME_KEYS if x.get(k)), None) or _uname_of(uid)
        return {"uid": uid, "name": name}
    return None


def _uid_of(x):
    p = _player(x)
    return p["uid"] if p else None


def _first_uid(obj, keys):
    """First key of `obj` that gives a real user id (a saved team keeps both an id and a @username)."""
    if not isinstance(obj, dict):
        return None
    for k in keys:
        if obj.get(k):
            u = _uid_of(obj[k])
            if u:
                return u
    return None


def _squad(obj, hint, players):
    name = next((str(obj[k]) for k in TEAM_KEYS if isinstance(obj, dict) and obj.get(k)), None) or hint or "Team"
    cap = _first_uid(obj, CAP_KEYS)
    vc = _first_uid(obj, VC_KEYS)
    # Captain and Vice-Captain are the 1st and 2nd player of a tournament team. In the saved auction
    # squads they are the team's managers, not bought players, so put them in front of the list.
    players = list(players)
    for who, key_n, key_u in ((vc, "vc_name", "vc"), (cap, "captain_name", "captain")):
        if who and not any(p["uid"] == who for p in players):
            nm_ = (obj.get(key_n) if isinstance(obj, dict) else "") or \
                  (("@" + obj[key_u]) if isinstance(obj, dict) and obj.get(key_u) else "") or _uname_of(who)
            players.insert(0, {"uid": who, "name": str(nm_)})
    if cap and vc and cap != vc:  # order: captain, vice-captain, the rest
        order = {cap: 0, vc: 1}
        players.sort(key=lambda p: order.get(p["uid"], 2))
    if not cap:  # no captain saved: the first player who is not the vice-captain
        cap = next((p["uid"] for p in players if p["uid"] != vc), players[0]["uid"])
    vc = vc or next((p["uid"] for p in players if p["uid"] != cap), cap)
    if cap != vc:
        order = {cap: 0, vc: 1}
        players.sort(key=lambda p: order.get(p["uid"], 2))
    return {"name": name[:30], "cap": cap, "vc": vc, "players": players}


def find_squads(obj, hint="", depth=0):
    out = []
    if depth > 5:
        return out
    if isinstance(obj, dict):
        plist = next((obj[k] for k in PL_KEYS if isinstance(obj.get(k), (list, dict))), None)
        if plist is not None:
            items = plist if isinstance(plist, list) else list(plist.values())
            players = [p for p in (_player(x) for x in items) if p]
            if players:
                return [_squad(obj, hint, players)]
        for k, v in obj.items():
            out += find_squads(v, str(k), depth + 1)
    elif isinstance(obj, list):
        for v in obj:
            out += find_squads(v, hint, depth + 1)
        if not out and obj and hint:
            players = [p for p in (_player(x) for x in obj) if p]
            if players:
                out.append(_squad({}, hint, players))
    return out


def auction_squads():
    raw = B.STORE.load_json("auction_squads", {})
    seen, res = set(), []
    for s in find_squads(raw):
        if s["name"].lower() not in seen:
            seen.add(s["name"].lower())
            res.append(s)
    return res, raw


def _shape(raw, limit=500):
    try:
        if isinstance(raw, dict):
            s = "dict keys: " + ", ".join(str(k) for k in list(raw)[:12])
            for k, v in list(raw.items())[:1]:
                s += f"\nfirst item [{k}] = {str(v)[:250]}"
        else:
            s = f"{type(raw).__name__}: {str(raw)[:limit]}"
        return s[:limit]
    except Exception:
        return "unreadable"


# ------------------------------------------------------------------ create wizard
async def _wiz_start(q, ctx):
    chat, user = q.message.chat, q.from_user
    if not _is_sudo(user.id):
        await q.answer("Only sudo users can host a tournament.", show_alert=True)
        return
    if chat.type == "private":
        await q.answer("Create the tournament inside a group.", show_alert=True)
        return
    if chat.id in B.games or chat.id in B.tgames:
        await q.answer("A game is running here. Finish it first.", show_alert=True)
        return
    await q.answer()
    st = {"kind": "name", "w": {"home": chat.id, "host": user.id, "host_name": user.full_name,
                                "teams": [], "venues": []}}
    await B.edit_any(q.message, head("🏆 NEW TOURNAMENT") + "Team matches only.\n\n"
                     "<b>1/5</b> · Send the <b>tournament name</b>.", kb([[btn("✖️ Cancel", "tour:wc")]]))
    st["ts"] = time.time()
    INPUT[(chat.id, user.id)] = st


async def _wiz_cb(q, ctx, p):
    key = (q.message.chat_id, q.from_user.id)
    st = INPUT.get(key)
    act = p[1]
    if act == "wc":
        if INPUT.pop(key, None) is None:
            await q.answer("Nothing to cancel here.", show_alert=True)
            return
        await q.answer()
        await B.edit_any(q.message, "❌ Cancelled.")
        return
    if not st or "w" not in st:
        await q.answer("This setup belongs to someone else or has expired.", show_alert=True)
        return
    w = st["w"]
    n = w.get("n", 0)
    if act == "imp":
        await q.answer()
        if p[2] == "cmd":
            await B.edit_any(q.message, head("🆕 TEAMS LATER") +
                             f"{len(w['teams'])} of {w['n']} teams in. You'll add the rest with "
                             "<code>/addteam [Team Name]</code> after the tournament is created.")
            await _ask_groups(ctx, q.message.chat_id, q.from_user.id, w)
            return
        if p[2] == "man":
            st["kind"] = "team"
            await B.edit_any(q.message, _team_prompt(w))
            st["ts"] = time.time()
            return
        squads, raw = auction_squads()
        if not squads:
            await B.edit_any(q.message, head("📥 AUCTION SQUADS") +
                             "I couldn't read any squads from the saved auction data.\n\n"
                             f"<code>{esc(_shape(raw))}</code>\n\nUse manual import instead 👇",
                             kb([[btn("✍️ Manual Import", "tour:imp:man")]]))
            return
        st["kind"], st["sq"] = "squads", {"list": squads, "sel": []}
        await B.edit_any(q.message, *_sq_view(st))
        return
    if st["kind"] != "squads":
        await q.answer("Pick an import type first.", show_alert=True)
        return
    sq, remaining = st["sq"], n - len(w["teams"])
    if act == "sq":
        i = int(p[2])
        if i in sq["sel"]:
            sq["sel"].remove(i)
        elif len(sq["sel"]) >= remaining:
            await q.answer(f"You only need {remaining} more team(s).", show_alert=True)
            return
        else:
            sq["sel"].append(i)
        await q.answer()
        await B.edit_any(q.message, *_sq_view(st))
    elif act == "sqall":
        await q.answer()
        sq["sel"] = list(range(min(remaining, len(sq["list"]))))
        await B.edit_any(q.message, *_sq_view(st))
    elif act == "sqgo":
        if not sq["sel"]:
            await q.answer("Select at least one squad.", show_alert=True)
            return
        await q.answer()
        used = {pl["uid"]: tm["name"] for tm in w["teams"] for pl in tm["players"]}
        msgs = []
        for i in sorted(sq["sel"]):
            s_ = sq["list"][i]
            clash = next((pl for pl in s_["players"] if pl["uid"] in used), None)
            if clash:
                msgs.append(f"⚠️ <b>{esc(s_['name'])}</b> skipped — {esc(clash['name'])} is already in "
                            f"{esc(used[clash['uid']])}.")
                continue
            w["teams"].append(s_)
            used.update({pl["uid"]: s_["name"] for pl in s_["players"]})
            msgs.append(f"✅ <b>{esc(s_['name'])}</b> imported · {len(s_['players'])} players")
        await B.edit_any(q.message, head("📥 AUCTION SQUADS") + "\n".join(msgs))
        await _after_import(ctx, q.message.chat_id, q.from_user.id, st)


def _sq_view(st):
    sq, w = st["sq"], st["w"]
    remaining = w["n"] - len(w["teams"])
    rows, row = [], []
    for i, s in enumerate(sq["list"][:40]):
        row.append(btn(("✅ " if i in sq["sel"] else "⬜ ") + f"{s['name'][:14]} ({len(s['players'])})",
                       f"tour:sq:{i}"))
        if len(row) == 2:
            rows.append(row)
            row = []
    if row:
        rows.append(row)
    rows.append([btn("☑️ Select All", "tour:sqall"), btn(f"📥 Import ({len(sq['sel'])})", "tour:sqgo")])
    rows.append([btn("✍️ Enter Manually", "tour:imp:man"), btn("✖️ Cancel", "tour:wc")])
    text = (head("📥 AUCTION SQUADS") + f"Pick up to <b>{remaining}</b> team(s) to import.\n"
            "Captain = manager, VC = vice-captain from the auction.")
    return text, kb(rows)


def _team_prompt(w):
    k = len(w["teams"]) + 1
    return (head("✍️ MANUAL IMPORT") + f"<b>Team {k} of {w['n']}</b>\n\n"
            "Send ONE message:\n<code>Team Name\n@captain\n@vice_captain\n@player3\n@player4 ...</code>\n\n"
            "• First line = team name\n• First player = captain, second = vice captain\n"
            "• Players must have messaged the bot once (or tap-mention them / use their numeric id)")


async def _ask_import(ctx, chat_id, uid, st):
    w = st["w"]
    st["kind"], st["ts"] = "choose", time.time()
    await B.say(ctx, chat_id, head("📥 IMPORT TEAMS") + f"<b>4/5</b> · {len(w['teams'])} of {w['n']} teams added.\n"
                "How do you want to import the next team(s)?",
                kb([[btn("📥 From Auction Squads", "tour:imp:auc"), btn("✍️ Manual", "tour:imp:man")],
                    [btn("🆕 I'll Use /addteam", "tour:imp:cmd")],
                    [btn("✖️ Cancel", "tour:wc")]]))


async def _after_import(ctx, chat_id, uid, st):
    w = st["w"]
    if len(w["teams"]) < w["n"]:
        await _ask_import(ctx, chat_id, uid, st)
        return
    await _ask_groups(ctx, chat_id, uid, w)


async def _ask_groups(ctx, chat_id, uid, w):
    mx = max(1, min(26, w["n"] // 2))
    await _ask(ctx, chat_id, head("🧩 GROUPS") + f"<b>5/5</b> · Into how many <b>groups</b> should the "
               f"{w['n']} teams be divided? (1–{mx})\n<i>e.g. 14 teams into 2 → 7 + 7</i>", uid,
               {"kind": "groups", "w": w})


async def on_text(update, ctx):
    msg = update.message
    key = (msg.chat_id, msg.from_user.id)
    st = INPUT.get(key)
    if not st:
        return
    text = (msg.text or "").strip()
    if text.lower() == "cancel":
        INPUT.pop(key, None)
        await msg.reply_text("❌ Cancelled.")
        return
    fn = {"name": _w_name, "n": _w_n, "venues": _w_venues, "team": _w_team, "groups": _w_groups,
          "pbet": _i_pbet, "tadd": _i_tadd, "vadd": _i_vadd, "date": _i_date, "sdate": _i_sdate, "stime": _i_stime, "rule": _i_rule, "auto1": _i_auto1, "auto2": _i_auto2}[st["kind"]]
    await fn(update, ctx, st, text)


async def _w_name(update, ctx, st, text):
    if not text or len(text) > 40:
        await update.message.reply_text("Send a name up to 40 characters.")
        return
    msg = update.message
    st["w"]["name"] = text
    await _ask(ctx, msg.chat_id, head("🏆 NEW TOURNAMENT") + "<b>2/5</b> · How many <b>teams</b> (2–32)?",
               msg.from_user.id, {"kind": "n", "w": st["w"]})


async def _w_n(update, ctx, st, text):
    msg = update.message
    if not text.isdigit() or not 2 <= int(text) <= 32:
        await msg.reply_text("Send a number between 2 and 32.")
        return
    st["w"]["n"] = int(text)
    await _ask(ctx, msg.chat_id, head("🏟 VENUES") + "<b>3/5</b> · Send the venue <b>group ids</b> separated by "
               "commas, e.g. <code>-1001234567890, -1009876543210</code>\n"
               "• Add the bot to each venue group first (send /gid in a group to get its id)\n"
               "• Type <code>here</code> to use this group, or <code>skip</code> to add venues later in /hpanel",
               msg.from_user.id, {"kind": "venues", "w": st["w"]})


async def _check_venues(ctx, text, here):
    ok, bad = [], []
    for tok in re.split(r"[,\s]+", text.strip()):
        if not tok or tok.lower() in ("skip", "none", "no"):
            continue
        if tok.lower() == "here":
            cid = here
        else:
            try:
                cid = int(tok)
            except ValueError:
                bad.append((tok, "not a number"))
                continue
        if any(v["id"] == cid for v in ok):
            continue
        try:
            chat = await ctx.bot.get_chat(cid)
        except TelegramError:
            bad.append((tok, "the bot can't see this group"))
            continue
        if chat.type not in ("group", "supergroup"):
            bad.append((tok, "not a group"))
            continue
        v = {"id": cid, "title": chat.title or str(cid)}
        url = await _group_link(ctx, cid, chat)
        if url:
            v["link"] = url
        ok.append(v)
    return ok, bad


def _venue_report(ok, bad):
    s = "".join(f"✅ {esc(v['title'])}\n" for v in ok)
    s += "".join(f"⚠️ {esc(tok)} — {why}\n" for tok, why in bad)
    return s


async def _w_venues(update, ctx, st, text):
    msg = update.message
    ok, bad = await _check_venues(ctx, text, msg.chat_id)
    st["w"]["venues"] = ok
    if ok or bad:
        await msg.reply_text(_venue_report(ok, bad) + ("\nFix the ⚠️ ones later in /hpanel → Venues." if bad else ""),
                             parse_mode=B.HTML)
    await _ask_import(ctx, msg.chat_id, msg.from_user.id, st)


async def _parse_team(ctx, msg, used):
    text = B.plain(msg.text or "")
    lines = text.split("\n")
    if len(lines) < 3 or not lines[0].strip():
        return None, ["Send the team name on line 1 and at least 2 players below it."]
    name = lines[0].strip()[:30]
    card = re.search(r"SQUAD\s*[-–—:]\s*(.+?)\s*(?:\(([A-Za-z0-9]{1,6})\))?\s*$", lines[0], re.I)  # squad card
    code, grp, cap, vc = "", "", None, None
    if card:
        name, code = card.group(1)[:30], (card.group(2) or "").upper()
        g_ = re.search(r"Group\s*:\s*([A-Za-z])\b", text)
        grp = g_.group(1).upper() if g_ else ""
    by_line, u16 = {}, text.encode("utf-16-le")
    for e in msg.entities or []:
        if e.type == "text_mention" and e.user:
            pos = len(u16[:e.offset * 2].decode("utf-16-le"))
            by_line.setdefault(text.count("\n", 0, pos), []).append((e.user.id, e.user.full_name))
    players, errs, seen = [], [], set()
    for i, line in enumerate(lines[1:], 1):
        if card and not re.match(r"\s*\d{1,2}\s*[.)]", line):
            continue  # in a squad card only the numbered lines are players
        is_cap, is_vc = "🧢" in line, "🏅" in line
        line = line.replace("🧢", "").replace("🏅", "")
        found = list(by_line.get(i, []))
        for tok in re.findall(r"@(\w{3,})", line):
            hit = B.known_unames.get(tok.lower())
            if hit:
                found.append((hit[0], hit[1]))
            else:  # never seen by the bot: still accepted, linked to the real account once the bot sees them
                gp = _ghost("@" + tok)
                found.append((gp["uid"], gp["name"]))
        for tok in re.findall(r"(?<![\w@])(\d{6,})(?!\w)", line):
            uid = int(tok)
            try:
                nm_ = (await ctx.bot.get_chat(uid)).full_name or f"Player {uid}"
            except TelegramError:
                nm_ = f"Player {uid}"
            found.append((uid, nm_))
        if not found:  # a plain name with no @ / id / tapped mention: add it as a placeholder player
            plain = re.sub(r"^[\s\-\d.)•*]+", "", line).strip()[:30]
            gp = _ghost(plain) if plain else None
            if gp:
                found.append((gp["uid"], gp["name"]))
        if found and is_cap:
            cap = found[0][0]
        if found and is_vc:
            vc = found[0][0]
        for uid, nm_ in found:
            if uid in seen:
                errs.append(f"{nm_} is listed twice")
            elif uid in used:
                errs.append(f"{nm_} is already in {used[uid]}")
            else:
                seen.add(uid)
                players.append({"uid": uid, "name": nm_, **({"ghost": True} if uid < 0 else {})})
    if not errs and len(players) < B.MIN_TEAM:
        errs.append(f"A team needs at least {B.MIN_TEAM} players.")
    if errs:
        return None, errs
    cap = cap or next(p["uid"] for p in players if p["uid"] != vc)
    if not vc or vc == cap:
        vc = next(p["uid"] for p in players if p["uid"] != cap)
    return {"name": name, "cap": cap, "vc": vc, "players": players, "code": code, "grp": grp}, []


async def _w_team(update, ctx, st, text):
    msg, w = update.message, st["w"]
    used = {pl["uid"]: tm["name"] for tm in w["teams"] for pl in tm["players"]}
    team, errs = await _parse_team(ctx, msg, used)
    if errs:
        await msg.reply_text("❌ " + "\n❌ ".join(errs) + "\n\nFix it and send the team again.")
        return
    w["teams"].append(team)
    await msg.reply_text(f"✅ {team['name']} added · {len(team['players'])} players\n"
                         f"© {team['players'][0]['name']} · VC {team['players'][1]['name']}")
    st["ts"] = time.time()
    if len(w["teams"]) < w["n"]:
        await B.say(ctx, msg.chat_id, _team_prompt(w), kb([[btn("✖️ Cancel", "tour:wc")]]))
        return
    await _after_import(ctx, msg.chat_id, msg.from_user.id, st)


async def _w_groups(update, ctx, st, text):
    msg, w = update.message, st["w"]
    mx = max(1, min(26, w["n"] // 2))
    if not text.isdigit() or not 1 <= int(text) <= mx:
        await msg.reply_text(f"Send a number between 1 and {mx}.")
        return
    INPUT.pop((msg.chat_id, msg.from_user.id), None)
    await _create(ctx, w, int(text))


async def _create(ctx, w, ngroups):
    DB["seq"] += 1
    tid = DB["seq"]
    t = {"id": tid, "name": w["name"], "host_id": w["host"], "host_name": w["host_name"],
         "home": w["home"], "rules": dict(DEFAULT_RULES), "venues": w["venues"], "teams": {},
         "groups": {}, "matches": [], "phase": "setup", "n": w["n"], "ngroups": ngroups}
    for i, tm in enumerate(w["teams"], 1):
        t["teams"][str(i)] = {"id": str(i), "name": tm["name"], "code": _card_code(t, tm), "grp": tm.get("grp", ""),
                              "cap": tm["cap"], "vc": tm["vc"], "players": tm["players"], "group": ""}
    DB["items"][str(tid)] = t
    if len(t["teams"]) >= t["n"]:
        _build_fixtures(t)
        _save()
        await _announce(ctx, t)
        return
    _save()
    await B.say_long(ctx, t["home"], head(f"🏆 {esc(t['name']).upper()}") +
                     f"🛠 <b>Team setup</b> · {len(t['teams'])} of {t['n']} teams added\n{B.LINE}\n"
                     "➕ <code>/addteam [Team Name]</code> — creates a team and gives it a code\n"
                     "🎖 <code>/addcap [Team Name]</code> · <code>/addvc [Team Name]</code> (reply to the player "
                     "or add @username)\n👥 <code>/addsquad [Team Name or Code] @player</code>\n"
                     f"{B.LINE}\nFixtures are built automatically when all {t['n']} teams are in "
                     f"({ngroups} group(s)). {B.link(t['host_id'], t['host_name'])}: /hpanel to add venues.")


def _card_code(t, tm):
    """The code written on a squad card, unless another team already has it."""
    code = tm.get("code") or ""
    used = {(x.get("code") or "").lower() for x in t["teams"].values()}
    return code if code and code.lower() not in used else _code_for(t, tm["name"])


def _build_fixtures(t):
    ids = list(t["teams"])
    g = max(1, min(t.get("ngroups", 1), len(ids) // 2))
    t["groups"] = split_groups(ids, g)
    given = {chr(65 + k): [x for x in ids if t["teams"][x].get("grp") == chr(65 + k)] for k in range(g)}
    if sum(map(len, given.values())) == len(ids) and all(len(v) >= 2 for v in given.values()):
        t["groups"] = given  # every squad card named a valid group
    for gname, members in t["groups"].items():
        for x in members:
            t["teams"][x]["group"] = gname
    t["matches"] = build_matches(t["groups"])
    t["phase"] = "group"


async def _announce(ctx, t):
    await _banner(ctx, t["home"], "tour_welcome", f"🏆 <b>{fancy(t['name'].upper())}</b>\n✨ The tournament begins!")
    lines = []
    for g, ids in t["groups"].items():
        lines.append(f"<b>GROUP {g}</b> · {len(ids)} teams")
        lines += [f"  {i}. {esc(t['teams'][x]['name'])} <code>{esc(t['teams'][x]['code'])}</code>"
                  for i, x in enumerate(ids, 1)]
        lines.append("")
    await B.say_long(ctx, t["home"],
                     head(f"🏆 {esc(t['name']).upper()}") +
                     f"👥 {len(t['teams'])} teams · {len(t['groups'])} group(s) · 📅 <b>{len(t['matches'])}</b> matches (round robin)\n"
                     f"🏏 {_ov_txt(t['rules'])} · {t['rules']['playing']} playing · "
                     f"🏟 {len(t['venues'])} venue(s)\n{B.LINE}\n" + "\n".join(lines) + B.LINE +
                     f"\n👑 {B.link(t['host_id'], t['host_name'])}: open <b>/hpanel</b> to add venues and set "
                     "date, time & venue for each match. Rules can be changed with <b>/edittour</b>.")


async def _i_tadd(update, ctx, st, text):
    msg = update.message
    key = (msg.chat_id, msg.from_user.id)
    t = _tour(st["tid"])
    if not t or t.get("phase") not in ("setup", "group") or not _is_host(t, msg.from_user.id):
        INPUT.pop(key, None)
        await msg.reply_text("Teams can't be added to this tournament now.")
        return
    if len(t["teams"]) >= 32:
        INPUT.pop(key, None)
        await msg.reply_text("A tournament can have at most 32 teams.")
        return
    if "\n" in text:
        used = {pl["uid"]: x["name"] for x in t["teams"].values() for pl in x["players"]}
        team, errs = await _parse_team(ctx, msg, used)
        if errs:
            await msg.reply_text("❌ " + "\n❌ ".join(errs) + "\n\nFix it and send the team again.")
            return
    else:
        team = {"name": text[:30], "cap": None, "vc": None, "players": []}
    if not team["name"] or any(x["name"].lower() == team["name"].lower() for x in t["teams"].values()):
        await msg.reply_text("Send a team name that isn't already used.")
        return
    INPUT.pop(key, None)
    new = str(max((int(x) for x in t["teams"]), default=0) + 1)
    t["teams"][new] = {**team, "id": new, "code": _card_code(t, team), "group": ""}
    note = ""
    if t["phase"] == "setup":
        t["n"] = max(t["n"], len(t["teams"]))
        if len(t["teams"]) >= t["n"]:
            _build_fixtures(t)
            note = f"All teams are in: {len(t['matches'])} fixtures built."
    else:  # fixtures exist: join the smallest group and add only the new team's matches
        g = team.get("grp") if team.get("grp") in t["groups"] else \
            min(sorted(t["groups"]), key=lambda x: len(t["groups"][x]))
        rnd = max((m.get("round", 1) for m in t["matches"] if m.get("group") == g), default=0)
        no = max((m["no"] for m in t["matches"]), default=0)
        for k, other in enumerate(t["groups"][g], 1):
            t["matches"].append({"no": no + k, "group": g, "round": rnd + k, "a": new, "b": other,
                                 "ts": None, "venue": None, "status": "pending", "res": None, "stage": "group"})
        note = f"Joined Group {g} with {len(t['groups'][g])} new match(es). Set their times in /hpanel."
        t["groups"][g].append(new)
        t["teams"][new]["group"] = g
        t["n"] = len(t["teams"])
    _save()
    await _reply(msg, f"✅ <b>{esc(team['name'])}</b> added · code <code>{esc(t['teams'][new]['code'])}</code>\n{note}")


# ------------------------------------------------------------------ host panel screens
def screen_panel(t):
    done = sum(m["status"] == "done" for m in t["matches"])
    sched = sum(m["status"] in ("scheduled", "lineup", "live", "done") for m in t["matches"])
    r = t["rules"]
    phase = t.get("phase", "group")
    stage = {"setup": f"Team setup ({len(t['teams'])}/{t.get('n', len(t['teams']))} teams)",
             "group": "Group stage",
             "super": (f"Super {len(t.get('super', {}).get('teams', []))}" +
                       (f" · {len(_super_groups(t))} groups" if len(_super_groups(t)) > 1 else "")),
             "playoffs": "Playoffs", "done": "Completed"}[phase]
    text = (head(f"🏆 {esc(t['name']).upper()}") +
            f"📍 Stage: <b>{stage}</b>\n"
            f"👥 {len(t['teams'])} teams · {len(t['groups'])} group(s)\n"
            f"🏟 {len(t['venues'])} venue(s)\n"
            f"📅 Scheduled <b>{sched}/{len(t['matches'])}</b> · Played <b>{done}</b>\n{B.LINE}\n"
            f"🏏 {_ov_txt(r, True)} · 👥 {r['playing']} playing · "
            f"{'🛡 Spam-Free' if r['spam_free'] else '⚔️ Normal'} · 🌍 {esc(r['tz'])}")
    i = t["id"]
    rows = [
        [btn("🏟️ Venues", f"tour:v:{i}"), btn("📅 Schedule", f"tour:s:{i}:0")],
        [btn("📋 Fixtures", f"tour:f:{i}"), btn("📊 Points Table", f"tour:t:{i}")],
        [btn("⚡ Auto-Schedule", f"tour:au:{i}"), btn("⚙️ Rules", f"tour:r:{i}")],
        [btn("⬅️ My Tournaments", "tour:l")]]
    if phase == "done":  # only an ended tournament can be deleted
        rows[-1].insert(0, btn("🗑️ Delete", f"tour:x:{i}"))
    if phase in ("setup", "group"):
        rows.insert(0, [btn("➕ Add Team", f"tour:ta:{i}")])
    if phase == "setup":
        rows.insert(0, [btn("✅ Finish Teams & Build Fixtures", f"tour:fin:{i}")])
    return text, kb(rows)


def screen_venues(t):
    i = t["id"]
    lines = [f"{n}. {esc(v['title'])} <code>{v['id']}</code>" for n, v in enumerate(t["venues"], 1)] or ["No venues yet."]
    rows = [[btn(f"❌ {n}", f"tour:vd:{i}:{n - 1}") for n in range(s, min(s + 5, len(t['venues']) + 1))]
            for s in range(1, len(t["venues"]) + 1, 5)]
    rows.append([btn("➕ Add Venue", f"tour:va:{i}")])
    rows.append([btn("⬅️ Back", f"tour:p:{i}")])
    return head("🏟 VENUES") + "\n".join(lines) + "\n\n" + quote("💡 A venue is a group where matches are played."), kb(rows)


def screen_sched(t, page):
    i, per = t["id"], 8
    pages = max(1, (len(t["matches"]) + per - 1) // per)
    page = max(0, min(page, pages - 1))
    chunk = t["matches"][page * per:(page + 1) * per]
    rows, row = [], []
    for m in chunk:
        row.append(btn(f"M{m['no']}", f"tour:m:{i}:{m['no']}"))
        if len(row) == 4:
            rows.append(row)
            row = []
    if row:
        rows.append(row)
    nav = []
    if page > 0:
        nav.append(btn("◀️", f"tour:s:{i}:{page - 1}"))
    nav.append(btn(f"{page + 1}/{pages}", "noop"))
    if page < pages - 1:
        nav.append(btn("▶️", f"tour:s:{i}:{page + 1}"))
    rows += [nav, [btn("⬅️ Back", f"tour:p:{i}")]]
    text = head("📅 SCHEDULE") + "\n".join(mline(t, m) for m in chunk) + "\n\n" + quote("👆 Tap a match to set its date, time & venue.")
    return text, kb(rows)


def screen_match(t, m):
    i, no = t["id"], m["no"]
    text = (head(f"M{no} · {mtitle(m)}") + f"{mline(t, m)}\n")
    rows = []
    if m["status"] in ("pending", "scheduled"):
        rows = [[btn("🔄 Reschedule" if m.get("ts") else "📅 Schedule", f"tour:sw:{i}:{no}")],
                [btn("🗓️ Set Date & Time", f"tour:md:{i}:{no}"), btn("🏟️ Set Venue", f"tour:mv:{i}:{no}")],
                [btn("🧹 Clear", f"tour:mc:{i}:{no}"), btn("▶️ Start Now", f"tour:ms:{i}:{no}")]]
    elif m["status"] in ("lineup", "live"):
        rows = [[btn("🛑 Cancel & Unschedule Match", f"tour:cx:{i}:{no}:a")]]
    elif m["status"] == "done" and not _reset_blocker(t, m):
        rows = [[btn("♻️ Reset · Undo Walkover", f"tour:rsm:{i}:{no}:y")]]
    rows.append([btn("⬅️ Schedule", f"tour:s:{i}:{(no - 1) // 8}")])
    return text, kb(rows)



# ------------------------------------------------------------------ guided scheduling: date -> time -> venue (buttons)
def _dparse(x):
    return datetime.strptime(x, "%Y%m%d").date()


def _wts(t, d, h, mi):
    return int(datetime(d.year, d.month, d.day, h, mi, tzinfo=_tz(t["rules"]["tz"])).timestamp())


def _hlabel(h):
    return f"{h % 12 or 12} {'AM' if h < 12 else 'PM'}"


def _wiz_top(t, m, step, what):
    return (head(f"📅 M{m['no']} · SCHEDULE") + f"{esc(_tname(t, m['a']))} vs {esc(_tname(t, m['b']))}\n"
            f"<b>Step {step}/3 · {what}</b> · <i>{esc(t['rules']['tz'])}</i>\n\n")


def screen_w_date(t, m):
    i, no = t["id"], m["no"]
    today = datetime.now(_tz(t["rules"]["tz"])).date()
    rows, row = [], []
    for off in range(8):
        d = today + timedelta(days=off)
        lab = "Today" if off == 0 else "Tomorrow" if off == 1 else d.strftime("%a")
        row.append(btn(f"{lab} · {d.strftime('%d %b')}", f"tour:sd:{i}:{no}:{d.strftime('%Y%m%d')}"))
        if len(row) == 2:
            rows.append(row)
            row = []
    rows.append([btn("✍️ Other Date", f"tour:sdc:{i}:{no}")])
    rows.append([btn("⬅️ Back", f"tour:m:{i}:{no}")])
    return _wiz_top(t, m, 1, "Date") + "Pick the match day 👇", kb(rows)


def screen_w_time(t, m, d):
    i, no = t["id"], m["no"]
    now = time.time()
    rows, row = [], []
    for h in range(8, 24):
        if _wts(t, d, h, 45) <= now:  # nothing left in this hour
            continue
        row.append(btn(_hlabel(h), f"tour:sh:{i}:{no}:{d.strftime('%Y%m%d')}:{h:02d}"))
        if len(row) == 4:
            rows.append(row)
            row = []
    if row:
        rows.append(row)
    rows.append([btn("✍️ Other Time", f"tour:stc:{i}:{no}:{d.strftime('%Y%m%d')}")])
    rows.append([btn("⬅️ Date", f"tour:sw:{i}:{no}")])
    return _wiz_top(t, m, 2, "Time") + f"📅 {d.strftime('%a, %d %b %Y')}\nPick the start time 👇", kb(rows)


def screen_w_min(t, m, d, h):
    i, no = t["id"], m["no"]
    now = time.time()
    row = [btn(f"{h % 12 or 12}:{mi:02d} {'AM' if h < 12 else 'PM'}",
               f"tour:st:{i}:{no}:{d.strftime('%Y%m%d')}:{h:02d}{mi:02d}")
           for mi in (0, 15, 30, 45) if _wts(t, d, h, mi) > now]
    rows = [row, [btn("✍️ Other Time", f"tour:stc:{i}:{no}:{d.strftime('%Y%m%d')}")],
            [btn("⬅️ Hour", f"tour:sd:{i}:{no}:{d.strftime('%Y%m%d')}")]]
    return (_wiz_top(t, m, 2, "Time") + f"📅 {d.strftime('%a, %d %b %Y')} · {_hlabel(h)}\n"
            "Pick the minutes 👇"), kb(rows)


def _busy_at(t, m, vid, ts):
    return any(o is not m and o.get("venue") == vid and o.get("ts") and abs(o["ts"] - ts) < 20 * 60
               and o["status"] != "done" for o in t["matches"])


def screen_w_venue(t, m, d, hm):
    i, no = t["id"], m["no"]
    ts = _wts(t, d, int(hm[:2]), int(hm[2:]))
    rows = [[btn(("⚠️ " if _busy_at(t, m, v["id"], ts) else "🏟 ") + v["title"][:28],
                 f"tour:sv:{i}:{no}:{d.strftime('%Y%m%d')}:{hm}:{n}")] for n, v in enumerate(t["venues"])]
    rows.append([btn("⬅️ Time", f"tour:sd:{i}:{no}:{d.strftime('%Y%m%d')}")])
    return (_wiz_top(t, m, 3, "Venue") + f"🗓 {fmt_ts(ts, t['rules']['tz'])}\nPick the venue 👇"
            + ("\n" + quote("⚠️ = another match is within 20 min there.") if any(_busy_at(t, m, v["id"], ts) for v in t["venues"]) else "")), kb(rows)


def _apply_slot(t, m, ts, vidx=None):
    m["ts"] = ts
    if vidx is not None:
        m["venue"] = t["venues"][vidx]["id"]
    _status(m)
    _save()
    clash = next((o for o in t["matches"] if o is not m and m.get("venue") and o.get("venue") == m["venue"]
                  and o.get("ts") and abs(o["ts"] - ts) < 20 * 60 and o["status"] != "done"), None)
    note = f"\n⚠️ M{clash['no']} is at the same venue within 20 minutes." if clash else ""
    if ts <= time.time():
        note += "\n⏰ That time is in the past: the match starts right away. Tap 🧹 Clear to remove it."
    return note


RULE_LABEL = {"name": "✏️ Name", "overs": "🏏 Overs", "playing": "👥 Playing", "pick_secs": "⏱ Pick time (s)",
              "tz": "🌍 Timezone", "win_pts": "🏆 Win pts", "tie_pts": "🤝 Tie pts",
              "max_bowl": "🎯 Max overs per bowler", "max_full": "🥇 Bowlers on max overs",
              "squad_max": "👥 Squad limit"}


WHO_LABEL = {"out": "Out players", "notout": "Not-out players", "any": "Any player"}


def _impact_summary(r):
    """The Impact / Rebat lines of the rules screen."""
    lines = []
    if r.get("impact"):
        n = r.get("impact_max", 1)
        lines.append(f"⚡ Impact: <b>ON</b> · {WHO_LABEL.get(r.get('impact_who'), 'Any player')} · "
                     f"<b>{n}</b> per team per match")
    else:
        lines.append("⚡ Impact: <b>OFF</b>")
    lines.append("🔁 Rebat: <b>ON</b> · out players only" if r.get("rebat") else "🔁 Rebat: <b>OFF</b>")
    if r.get("impact") and r.get("rebat"):
        lines.append("↔️ Captain's choice: <b>Impact OR Rebat (one only)</b>" if r.get("either_or")
                     else "↔️ Captain's choice: <b>Impact and Rebat both</b>")
    return "\n".join(lines)


def _bowl_summary(r):
    """The bowling-quota lines of the rules screen."""
    mb, mf = r.get("max_bowl", 0), r.get("max_full", 0)
    line = (f"🎯 Max overs per bowler: <b>{mb}</b>" if mb else "🎯 Max overs per bowler: <b>No limit</b>")
    if mb:
        line += (f"\n🥇 Bowlers allowed {mb} overs: <b>{mf}</b> per team" if mf
                 else f"\n🥇 Bowlers allowed {mb} overs: <b>No limit</b>")
        pl, ov = r.get("playing", 11), r.get("overs", 5)
        cap = (mf * mb + (pl - mf) * (mb - 1)) if mf else pl * mb
        if cap < ov:
            line += "\n⚠️ <i>Too few bowling overs for this match — the limit is ignored when bowlers run out.</i>"
    return line


def screen_impact_who(t):
    i = t["id"]
    return (head("⚡ IMPACT PLAYER") + "<b>Step 1/2</b> · Which player can be impacted (swapped)?\n\n" +
            quote("Out — only a batter who is already out\nNot out — only a batter still at the crease\n"
                  "Any — any player"),
            kb([[btn("🔴 Out", f"tour:iw:{i}:out"), btn("🟢 Not Out", f"tour:iw:{i}:notout"),
                 btn("⚪ Any", f"tour:iw:{i}:any")],
                [btn("⬅️ Cancel · Impact Off", f"tour:impact:{i}:off")]]))


def screen_impact_max(t):
    i = t["id"]
    return (head("⚡ IMPACT PLAYER") + "<b>Step 2/2</b> · How many impacts can one team use in a match?",
            kb([[btn(str(n), f"tour:ic:{i}:{n}") for n in (1, 2, 3)],
                [btn("⬅️ Back", f"tour:impact:{i}:redo")]]))


def screen_either(t):
    i = t["id"]
    return (head("↔️ IMPACT OR REBAT") + "Can the captain use <b>both</b>, or only <b>one</b> of them in a match?\n\n" +
            quote("Rebat is only for players who are out."),
            kb([[btn("✅ Either One Only", f"tour:ie:{i}:1"), btn("➕ Both Allowed", f"tour:ie:{i}:0")]]))


def _ov_txt(r, short=False):
    """'5 overs' / '5 ov', or 'Test match' when the tournament plays Tests."""
    if r.get("test"):
        return "Test match"
    return f"{r['overs']} ov" if short else f"{r['overs']} overs"


def screen_rules(t):
    r, i = t["rules"], t["id"]
    text = (head("⚙️ TOURNAMENT RULES") + f"✏️ Name: <b>{esc(t['name'])}</b>\n"
            f"🏏 Overs: <b>{'Test (no limit)' if r.get('test') else r['overs']}</b>\n"
            f"📋 Format: <b>{'Test match (2 innings a side)' if r.get('test') else 'Limited overs'}</b>\n👥 Playing: <b>{r['playing']}</b> per side\n"
            f"🧾 Squad limit: <b>{r.get('squad_max', 25)}</b> players per team\n"
            f"{'🛡' if r['spam_free'] else '⚔️'} Mode: <b>{'Spam-Free' if r['spam_free'] else 'Normal'}</b>\n"
            f"⏱ XI pick time: <b>{r['pick_secs']}s</b>\n🌍 Timezone: <b>{esc(r['tz'])}</b>\n"
            f"🏆 Win: <b>{r['win_pts']}</b> pts · 🤝 Tie: <b>{r['tie_pts']}</b> pts\n"
            f"{_bowl_summary(r)}\n"
            f"{_impact_summary(r)}\n\n" +
            quote("ℹ️ Changes apply to matches that haven't started yet."))
    rows = [[btn(RULE_LABEL["overs"], f"tour:re:{i}:overs"), btn(RULE_LABEL["playing"], f"tour:re:{i}:playing")],
            [btn("🛡/⚔️ Toggle mode", f"tour:rm:{i}"), btn(RULE_LABEL["pick_secs"], f"tour:re:{i}:pick_secs")],
            [btn(RULE_LABEL["tz"], f"tour:re:{i}:tz"), btn(RULE_LABEL["name"], f"tour:re:{i}:name")],
            [btn(RULE_LABEL["win_pts"], f"tour:re:{i}:win_pts"), btn(RULE_LABEL["tie_pts"], f"tour:re:{i}:tie_pts")],
            [btn(RULE_LABEL["max_bowl"], f"tour:re:{i}:max_bowl"), btn(RULE_LABEL["max_full"], f"tour:re:{i}:max_full")],
            [btn(RULE_LABEL["squad_max"], f"tour:re:{i}:squad_max"),
             btn(f"🏏 Test mode: {'ON' if r.get('test') else 'OFF'}", f"tour:rt:{i}")],
            [btn(f"⚡ Impact: {'ON' if r.get('impact') else 'OFF'}", f"tour:impact:{i}"),
             btn(f"🔁 Rebat: {'ON' if r.get('rebat') else 'OFF'}", f"tour:rebat:{i}")]]
    if r.get("impact"):
        rows.append([btn("⚙️ Impact Settings", f"tour:impact:{i}:redo")])
    if r.get("impact") and r.get("rebat"):
        rows.append([btn(f"↔️ Impact or Rebat: {'ONE ONLY' if r.get('either_or') else 'BOTH'}", f"tour:ie:{i}:t")])
    rows.append([btn("⬅️ Back", f"tour:p:{i}")])
    return text, kb(rows)


def _mine(uid):
    return [t for t in DB["items"].values() if _is_host(t, uid) and not t.get("dummy")]


def _list_screen(mine, act):
    rows = [[btn(f"🏆 {t['name'][:30]}", f"tour:{act}:{t['id']}" + (":0" if act == "s" else ""))] for t in mine]
    return head("🏆 MY TOURNAMENTS") + "Pick one 👇", kb(rows)


async def hpanel_cmd(update, ctx):
    await _open(update, "p")


async def edittour_cmd(update, ctx):
    await _open(update, "r")


async def _open(update, act):
    mine = _mine(update.effective_user.id)
    msg = update.message
    if not mine:
        await msg.reply_text("You aren't hosting a tournament yet. Send /start in a group → 🏆 Tournament.")
        return
    if len(mine) == 1:
        text, markup = screen_panel(mine[0]) if act == "p" else screen_rules(mine[0])
    else:
        text, markup = _list_screen(mine, act)
    await msg.reply_text(text, parse_mode=B.HTML, reply_markup=markup)


async def gid_cmd(update, ctx):
    chat = update.effective_chat
    await update.message.reply_text(f"Group id: {chat.id}")


# ------------------------------------------------------------------ host panel callbacks
async def tour_cb(update, ctx):
    q = update.callback_query
    uid, p = q.from_user.id, q.data.split(":")
    act = p[1]
    if act in ("pr", "pa", "pl"):  # /predict betting buttons
        await _predict_cb(q, ctx, p)
        return
    if act == "records":
        t_rec = _tour(p[2])
        if not t_rec:
            await q.answer("Tournament not found", show_alert=True); return
        text_rec, markup_rec = _records_screen(t_rec, int(p[3]))
        await q.answer(); await B.edit_any(q.message, text_rec, markup_rec); return
    if act == "rc":
        t_rec = _tour(p[2]); m_rec = _match(t_rec, p[3]) if t_rec else None
        if not m_rec or m_rec.get("status") != "done" or not m_rec.get("res"):
            await q.answer("Scorecard unavailable", show_alert=True); return
        await q.answer()
        await B.edit_any(q.message, head(f"📜 {esc(t_rec['name']).upper()} · M{m_rec['no']}") + scorecard_text(t_rec, m_rec),
                         kb([[btn("⬅️ Match Records", f"tour:records:{t_rec['id']}:0")]])); return
    if act == "rs":  # /remakeschedule confirmation (host / sudo / owner)
        t_rs = _tour(p[2]) if len(p) > 3 else None
        if not t_rs:
            await q.answer("Tournament not found", show_alert=True); return
        if not _can_edit(t_rs, uid):
            await q.answer("Only the host, a sudo user or the owner can do this.", show_alert=True); return
        if p[3] == "x":
            await q.answer("Cancelled")
            await B.edit_any(q.message, "❌ Cancelled — the schedule is unchanged.")
            return
        if _played_any(t_rs):
            await q.answer("A match has already been played — the schedule can't be remade now.", show_alert=True)
            await B.edit_any(q.message, "❌ The schedule can only be remade before any match has been played.")
            return
        n = _remake(t_rs, keep_slots=(p[3] == "k"))
        await q.answer("Done")
        await B.edit_any(q.message, head("🔁 SCHEDULE REMADE") +
                         f"✅ <b>{n}</b> group match(es) are now in 🔵 A, 🟢 B order.\n"
                         + ("🗓 Time slots were kept.\n" if p[3] == "k" else
                            "🧹 Dates were cleared: use ⚡ Auto-schedule in /hpanel.\n")
                         + "See /fixtures and /schedule.")
        return
    if act == "cx":  # cancel a match that already started (lineup / live): back to "not scheduled"
        t_cx = _tour(p[2]) if len(p) > 4 else None
        m_cx = _match(t_cx, p[3]) if t_cx else None
        if not m_cx:
            await q.answer("Match not found", show_alert=True); return
        if not _can_edit(t_cx, uid):
            await q.answer("Only the host, a sudo user or the owner can do this.", show_alert=True); return
        if m_cx["status"] not in ("lineup", "live"):
            await q.answer("This match is not running.", show_alert=True); return
        if p[4] == "a":
            await q.answer()
            await B.edit_any(q.message, head(f"🛑 CANCEL MATCH {m_cx['no']}") +
                             f"{esc(_tname(t_cx, m_cx['a']))} vs {esc(_tname(t_cx, m_cx['b']))}\n"
                             "The match is stopped, nothing is counted in the points table, and it goes back to "
                             "<b>no date, time or venue</b>.",
                             kb([[btn("🛑 Yes, cancel it", f"tour:cx:{t_cx['id']}:{m_cx['no']}:y")],
                                 [btn("❌ No", f"tour:cx:{t_cx['id']}:{m_cx['no']}:x")]]))
            return
        if p[4] == "x":
            await q.answer("Cancelled")
            await B.edit_any(q.message, f"❌ M{m_cx['no']} is unchanged.")
            return
        await _cancel_running(ctx, t_cx, m_cx)
        await q.answer("Match cancelled")
        await B.edit_any(q.message, head(f"🛑 MATCH {m_cx['no']} CANCELLED") +
                         "It is back to <b>not scheduled</b>. Set a new date, time & venue in /hpanel → Schedule.")
        return
    if act == "rsm":  # /resetmatch confirmation (host / sudo / owner)
        t_rm = _tour(p[2]) if len(p) > 4 else None
        m_rm = _match(t_rm, p[3]) if t_rm else None
        if not m_rm:
            await q.answer("Match not found", show_alert=True); return
        if not _can_edit(t_rm, uid):
            await q.answer("Only the host, a sudo user or the owner can do this.", show_alert=True); return
        if p[4] == "x":
            await q.answer("Cancelled")
            await B.edit_any(q.message, f"❌ Cancelled — M{m_rm['no']} is unchanged.")
            return
        err = _reset_blocker(t_rm, m_rm)
        if err:
            await q.answer(err, show_alert=True); return
        _reset_match(t_rm, m_rm)
        await q.answer("Reset")
        await B.edit_any(q.message, head(f"♻️ MATCH {m_rm['no']} RESET") +
                         f"✅ {esc(_tname(t_rm, m_rm['a']))} vs {esc(_tname(t_rm, m_rm['b']))} is back to "
                         "<b>not scheduled</b>.\nThe points table no longer counts the free win.\n"
                         "Set a new date, time & venue in /hpanel → Schedule.")
        return
    if act == "rss":  # /resetsuperstage confirmation (host / sudo / owner)
        t_ss = _tour(p[2]) if len(p) > 3 else None
        if not t_ss:
            await q.answer("Tournament not found", show_alert=True); return
        if not _can_edit(t_ss, uid):
            await q.answer("Only the host, a sudo user or the owner can do this.", show_alert=True); return
        if p[3] == "x":
            await q.answer("Cancelled")
            await B.edit_any(q.message, "❌ Cancelled — the Super stage is unchanged.")
            return
        if t_ss.get("phase") != "super":
            await q.answer("There is no Super stage to reset.", show_alert=True)
            await B.edit_any(q.message, "❌ There is no Super stage to reset (it was already reset or the playoffs started).")
            return
        n = await _reset_super(ctx, t_ss)
        await q.answer("Reset")
        await B.edit_any(q.message, head("↩️ SUPER STAGE RESET") +
                         f"🗑 <b>{n}</b> Super match(es) removed, the Super points tables are gone.\n"
                         "🏁 You are back in the <b>group stage</b> (the group results are untouched).\n"
                         f"👑 {B.link(t_ss['host_id'], t_ss['host_name'])}: send <b>/endgroupstage</b> to choose "
                         "the qualifiers again.")
        return
    if act == "cs":  # /clearallschedule confirmation (host / sudo / owner)
        t_cs = _tour(p[2]) if len(p) > 3 else None
        if not t_cs:
            await q.answer("Tournament not found", show_alert=True); return
        if not _can_edit(t_cs, uid):
            await q.answer("Only the host, a sudo user or the owner can do this.", show_alert=True); return
        if p[3] == "x":
            await q.answer("Cancelled")
            await B.edit_any(q.message, "❌ Cancelled — all dates & times are unchanged.")
            return
        n = _clear_all_schedule(t_cs)
        await q.answer("Cleared")
        await B.edit_any(q.message, head("🧹 SCHEDULE CLEARED") +
                         f"✅ Date, time & venue removed from <b>{n}</b> match(es).\n"
                         "Matches already started or finished were not touched.\n"
                         "Use ⚡ Auto-schedule in /hpanel to schedule again, or see /fixtures.")
        return
    if act == "pt":  # points table: switch group
        t_pt = _tour(p[2]) if len(p) > 3 else None
        if not t_pt or not t_pt["groups"]:
            await q.answer("Tournament not found", show_alert=True); return
        try:
            ix = int(p[3])
        except ValueError:
            ix = 0
        await q.answer()
        text_pt, markup_pt = _pt_screen(t_pt, ix)
        await _edit_view(q, text_pt, markup_pt)
        return
    if act == "spm":  # "My Time": /schedule in the viewer's own /mytimezone, sent to their DM
        t_pg = _tour(p[2]) if len(p) > 3 else None
        if not t_pg:
            await q.answer("Tournament not found", show_alert=True); return
        try:
            pg = int(p[3])
        except ValueError:
            pg = 0
        try:
            import miniapp as PM
            mytz = PM.tz_of(uid)
        except Exception:
            mytz = None
        if not mytz:
            await q.answer("Set your timezone first: send /mytimezone to me in a private chat.", show_alert=True)
            return
        await _fill_links(ctx, t_pg)
        text_pg, markup_pg = _schedule_screen(t_pg, pg, mytz)
        if text_pg is None:
            await q.answer("No match is scheduled yet.", show_alert=True); return
        if q.message.chat.type == "private":  # already in the DM: turn the page in place
            await q.answer()
            await _edit_view(q, text_pg, markup_pg)
            return
        try:
            await ctx.bot.send_message(uid, text_pg, parse_mode=B.HTML, reply_markup=markup_pg,
                                       disable_web_page_preview=True)
            await q.answer("🕒 Sent to your DM in your time")
        except TelegramError:
            await q.answer("Open my DM and press Start first, then tap again.", show_alert=True)
        return
    if act in ("sp", "fp", "fu"):  # page buttons of /schedule and the fixtures list (open to everyone)
        t_pg = _tour(p[2]) if len(p) > 3 else None
        if not t_pg:
            await q.answer("Tournament not found", show_alert=True); return
        try:
            pg = int(p[3])
        except ValueError:
            pg = 0
        if act == "sp":
            await _fill_links(ctx, t_pg)
            text_pg, markup_pg = _schedule_screen(t_pg, pg)
        else:
            text_pg, markup_pg = _fixtures_screen(t_pg, pg, unset_only=(act == "fu"))
        await q.answer()
        if text_pg is None:
            text_pg = "No match is scheduled yet."
        await _edit_view(q, text_pg, markup_pg)  # same page pressed again is ignored there
        return
    if act in ("ff", "ffn"):
        await _forfeit_cb(q, ctx, p)
        return
    if act in ("dt", "dtn"):
        await _delteam_cb(q, ctx, p)
        return
    if act in ("et", "etn"):
        await _endtour_cb(q, ctx, p)
        return
    if act in ("dx", "dxn"):
        await _deltour_cb(q, ctx, p)
        return
    if act == "close":
        await q.answer()
        try:
            await q.message.delete()
        except TelegramError:
            pass
        return
    if act == "new":
        await _wiz_start(q, ctx)
        return
    if act in ("wc", "imp", "sq", "sqall", "sqgo"):
        await _wiz_cb(q, ctx, p)
        return
    if act in ("xi", "xo"):
        await _xi_cb(q, ctx, p)
        return
    if act == "pc":
        await _presence_cb(q, ctx, p)
        return
    if act == "tc":
        await _toss_cb(q, ctx, p)
        return
    if act == "tk":
        await _toss_call_cb(q, ctx, p)
        return
    if act == "l":
        mine = _mine(uid)
        await q.answer()
        text, markup = _list_screen(mine, "p") if mine else ("You aren't hosting a tournament.", None)
        await B.edit_any(q.message, text, markup)
        return
    t = _tour(p[2]) if len(p) > 2 else None
    if not t:
        await q.answer("This tournament no longer exists.", show_alert=True)
        return
    if not _is_host(t, uid):
        await q.answer("Only the tournament host can use this panel.", show_alert=True)
        return
    i, chat_id = t["id"], q.message.chat_id
    edit = lambda s: B.edit_any(q.message, s[0], s[1])  # noqa: E731

    if act == "p":
        await q.answer()
        await edit(screen_panel(t))
    elif act == "v":
        await q.answer()
        await edit(screen_venues(t))
    elif act == "ta":
        if t.get("phase") not in ("setup", "group"):
            await q.answer("Teams can be added only before the group stage ends.", show_alert=True)
            return
        await q.answer()
        await _ask(ctx, chat_id, head("➕ ADD TEAM") + "Send the <b>team name</b> on line 1.\n"
                   "You can put the players below it, one per line (first = captain, second = vice-captain).",
                   uid, {"kind": "tadd", "tid": i})
    elif act == "va":
        await q.answer()
        await _ask(ctx, chat_id, head("🏟 ADD VENUE") + "Send the venue group id(s), comma separated.\n"
                   "The bot must already be in that group (send /gid there to get the id).",
                   uid, {"kind": "vadd", "tid": i})
    elif act == "vd":
        idx = int(p[3])
        if idx < len(t["venues"]):
            gone = t["venues"].pop(idx)
            for m in t["matches"]:
                if m.get("venue") == gone["id"] and m["status"] in ("pending", "scheduled"):
                    m["venue"] = None
                    _status(m)
            _save()
        await q.answer("Venue removed.")
        await edit(screen_venues(t))
    elif act == "s":
        await q.answer()
        await edit(screen_sched(t, int(p[3])))
    elif act == "m":
        m = _match(t, p[3])
        await q.answer()
        await edit(screen_match(t, m))
    elif act == "md":
        await q.answer()
        r = t["rules"]
        await _ask(ctx, chat_id, head(f"🗓 M{p[3]} DATE & TIME") +
                   f"Send the date and time ({esc(r['tz'])}), e.g.\n<code>15-11-2026 18:30</code>\n"
                   "<code>15/11 6:30pm</code> · <code>tomorrow 20:00</code> · <code>21:00</code> (today)",
                   uid, {"kind": "date", "tid": i, "no": int(p[3])})
    elif act == "mv":
        m = _match(t, p[3])
        if not t["venues"]:
            await q.answer("Add a venue first (Venues).", show_alert=True)
            return
        await q.answer()
        rows = [[btn(f"🏟 {v['title'][:28]}", f"tour:mvs:{i}:{m['no']}:{n}")] for n, v in enumerate(t["venues"])]
        rows.append([btn("⬅️ Back", f"tour:m:{i}:{m['no']}")])
        await B.edit_any(q.message, head(f"🏟 M{m['no']} VENUE") + "Pick the venue 👇", kb(rows))
    elif act == "mvs":
        m = _match(t, p[3])
        if m["status"] not in ("pending", "scheduled"):
            await q.answer("This match already started.", show_alert=True)
            return
        m["venue"] = t["venues"][int(p[4])]["id"]
        _status(m)
        _save()
        await q.answer("Venue set ✅")
        await edit(screen_match(t, m))
    elif act in ("sw", "sd", "sh", "st", "sv", "sdc", "stc"):
        m = _match(t, p[3])
        if not m or m["status"] not in ("pending", "scheduled"):
            await q.answer("This match already started.", show_alert=True)
            return
        if act == "sw":
            await q.answer()
            await edit(screen_w_date(t, m))
        elif act == "sd":
            await q.answer()
            await edit(screen_w_time(t, m, _dparse(p[4])))
        elif act == "sh":
            await q.answer()
            await edit(screen_w_min(t, m, _dparse(p[4]), int(p[5])))
        elif act == "sdc":
            await q.answer()
            await _ask(ctx, chat_id, head(f"📅 M{m['no']} DATE") + f"Send the date ({esc(t['rules']['tz'])}), e.g.\n"
                       "<code>25-11-2026</code> · <code>25/11</code>", uid, {"kind": "sdate", "tid": i, "no": m["no"]})
        elif act == "stc":
            await q.answer()
            await _ask(ctx, chat_id, head(f"🕒 M{m['no']} TIME") + "Send the start time, e.g.\n"
                       "<code>18:45</code> · <code>6:45pm</code>", uid, {"kind": "stime", "tid": i, "no": m["no"], "d": p[4]})
        else:
            d, hm = _dparse(p[4]), p[5]
            ts = _wts(t, d, int(hm[:2]), int(hm[2:]))
            if ts <= time.time():
                await q.answer("That time has already passed.", show_alert=True)
                return
            if act == "st":
                if t["venues"]:
                    await q.answer()
                    await edit(screen_w_venue(t, m, d, hm))
                else:
                    note = _apply_slot(t, m, ts)
                    await q.answer("Time set ✅ · add a venue in Venues")
                    s_ = screen_match(t, m)
                    await B.edit_any(q.message, s_[0] + note, s_[1])
            else:
                note = _apply_slot(t, m, ts, int(p[6]))
                await q.answer("Scheduled ✅")
                s_ = screen_match(t, m)
                await B.edit_any(q.message, s_[0] + note, s_[1])
    elif act == "mc":
        m = _match(t, p[3])
        if m["status"] in ("pending", "scheduled"):
            _clear_one_schedule(m)
        await q.answer("Cleared.")
        await edit(screen_match(t, m))
    elif act == "ms":
        m = _match(t, p[3])
        if m["status"] not in ("pending", "scheduled"):
            await q.answer("This match already started.", show_alert=True)
            return
        if not m.get("venue"):
            await q.answer("Pick a venue first.", show_alert=True)
            return
        if _venue_busy(t, m["venue"]):
            await q.answer("That venue is busy with another match right now.", show_alert=True)
            return
        short = _short_team(t, m)
        if short:
            await q.answer(f"{short} needs at least {B.MIN_TEAM} players first (/addsquad).", show_alert=True)
            return
        await q.answer("Starting…")
        m["ts"] = int(time.time())
        await _begin_lineup(ctx, t, m)
    elif act == "au":
        if not t["venues"]:
            await q.answer("Add at least one venue first (Venues).", show_alert=True)
            return
        await q.answer()
        await _ask(ctx, chat_id, head("⚡ AUTO-SCHEDULE") + "Fills every match that has no slot yet, rotating "
                   f"through your {len(t['venues'])} venue(s).\n\n<b>1/2</b> · When should the <b>first match</b> "
                   f"start? ({esc(t['rules']['tz'])})\n<code>15-11-2026 18:30</code>",
                   uid, {"kind": "auto1", "tid": i})
    elif act == "f":
        await q.answer()
        await _send_fixtures(ctx, t, chat_id)
    elif act == "t":
        await q.answer()
        if t["groups"]:
            await _send_points(ctx, t, chat_id)
        else:
            await B.say(ctx, chat_id, "No groups yet.")
    elif act == "impact":
        sub = p[3] if len(p) > 3 else ""
        if sub == "redo":
            await q.answer()
            await edit(screen_impact_who(t))
            return
        if sub == "off" or (not sub and t["rules"].get("impact")):
            t["rules"]["impact"] = False
            t["rules"]["either_or"] = False
            _save()
            await q.answer("Impact OFF")
            await edit(screen_rules(t))
            return
        t["rules"]["impact"] = True  # turned ON: ask who can be impacted, then how many
        _save()
        await q.answer("Impact ON")
        await edit(screen_impact_who(t))
    elif act == "rebat":
        t["rules"]["rebat"] = not t["rules"].get("rebat", False)
        if not t["rules"]["rebat"]:
            t["rules"]["either_or"] = False
        _save()
        await q.answer(f"Rebat {'ON' if t['rules']['rebat'] else 'OFF'}")
        await edit(screen_either(t) if t["rules"]["rebat"] and t["rules"].get("impact") else screen_rules(t))
    elif act == "iw" and len(p) > 3 and p[3] in WHO_LABEL:
        t["rules"]["impact_who"] = p[3]
        _save()
        await q.answer(WHO_LABEL[p[3]])
        await edit(screen_impact_max(t))
    elif act == "ic" and len(p) > 3 and p[3].isdigit() and 1 <= int(p[3]) <= 3:
        t["rules"]["impact_max"] = int(p[3])
        _save()
        await q.answer(f"{p[3]} per team")
        await edit(screen_either(t) if t["rules"].get("rebat") else screen_rules(t))
    elif act == "ie" and len(p) > 3 and p[3] in ("0", "1", "t"):
        cur = t["rules"].get("either_or", False)
        t["rules"]["either_or"] = (not cur) if p[3] == "t" else p[3] == "1"
        _save()
        await q.answer("Either one only" if t["rules"]["either_or"] else "Both allowed")
        await edit(screen_rules(t))
    elif act == "r":
        await q.answer()
        await edit(screen_rules(t))
    elif act == "rt":
        t["rules"]["test"] = not t["rules"].get("test", False)
        _save()
        await q.answer("Test mode ON: 2 innings a side, no over limit." if t["rules"]["test"]
                       else "Test mode OFF: limited overs.", show_alert=True)
        await edit(screen_rules(t))
    elif act == "rm":
        t["rules"]["spam_free"] = not t["rules"]["spam_free"]
        _save()
        await q.answer("Mode changed.")
        await edit(screen_rules(t))
    elif act == "re":
        await q.answer()
        field = p[3]
        hints = {"name": "Send the new tournament name.", "overs": f"Send overs per side (1–{B.MAX_OVERS}).",
                 "playing": f"Send players per side in the XI (2–{B.MAX_TEAM}).",
                 "pick_secs": "Send seconds the captain/VC get to pick the XI (60–1800).",
                 "tz": "Send a timezone, e.g. <code>Asia/Kolkata</code> or <code>+05:30</code>.",
                 "win_pts": "Send points for a win (0–10).", "tie_pts": "Send points for a tie (0–10).",
                 "max_bowl": f"Send the most overs one bowler may bowl (1–{t['rules']['overs']}). <code>0</code> = no limit.",
                 "max_full": f"Send how many bowlers per team may bowl that maximum (1–{t['rules']['playing']}). "
                             "<code>0</code> = no limit.",
                 "squad_max": f"Send the most players one team may have in its squad ({t['rules']['playing']}–50)."}
        await _ask(ctx, chat_id, head("⚙️ " + RULE_LABEL[field].split(" ", 1)[1].upper()) + hints[field],
                   uid, {"kind": "rule", "tid": i, "field": field})
    elif act == "fin":
        if t.get("phase") != "setup" or len(t["teams"]) < 2:
            await q.answer("Add at least 2 teams first (/addteam).", show_alert=True)
            return
        await q.answer("Building fixtures…")
        t["n"] = len(t["teams"])
        _build_fixtures(t)
        _save()
        await _announce(ctx, t)
    elif act == "egs":
        await q.answer()
        text, markup = _egs_screen(t)
        await B.edit_any(q.message, text, markup)
    elif act == "eq":
        if not _group_stage_over(t):
            await q.answer("The group stage isn't over.", show_alert=True)
            return
        await q.answer()
        n = int(p[3])
        go = f"tour:esg:{i}:{n}" if len(_qualifiers(t, n)) > 4 else f"tour:eqy:{i}:{n}"
        await B.edit_any(q.message, head("🏁 END GROUP STAGE") + _qual_text(t, n),
                         kb([[btn("✅ Confirm", go), btn("⬅️ Back", f"tour:egs:{i}")]]))
    elif act == "esg":  # Super stage: one group or several
        if not _group_stage_over(t):
            await q.answer("The group stage isn't over.", show_alert=True)
            return
        await q.answer()
        n = int(p[3])
        total = len(_qualifiers(t, n))
        rows = [[btn(f"1 group · all {total} teams", f"tour:eqy:{i}:{n}:1")]]
        for g in range(2, min(4, total // 2) + 1):
            sizes = sorted((len(x) for x in _split_super(list(range(total)), g).values()), reverse=True)
            rows.append([btn(f"{g} groups · " + " + ".join(str(x) for x in sizes) + " teams",
                             f"tour:eqy:{i}:{n}:{g}")])
        rows.append([btn("⬅️ Back", f"tour:eq:{i}:{n}")])
        await B.edit_any(q.message, head(f"⚡ SUPER {total}") +
                         f"<b>{total}</b> teams go through.\nPlay the Super stage as one group, or split it into groups?\n" +
                         quote("Every group is a round robin with its own fresh points table. Teams are spread by their "
                               "group-stage rank. The best teams of the Super stage go to the Playoffs."),
                         kb(rows))
    elif act in ("eqy", "eqz"):  # eqy: groups chosen, eqz: once / twice chosen
        if not _group_stage_over(t):
            await q.answer("The group stage isn't over (or was already ended).", show_alert=True)
            return
        n = int(p[3])
        total = len(_qualifiers(t, n))
        ng = _valid_ng(total, int(p[4]) if len(p) > 4 else 1)
        if act == "eqy" and total > 4:  # ask before starting the Super stage
            await q.answer()
            sgroups = _split_super(list(range(total)), ng)
            rows = []
            for legs, label in ((1, "1️⃣ Once"), (2, "2️⃣ Twice")):
                count = legs * sum(len(x) * (len(x) - 1) // 2 for x in sgroups.values())
                rows.append([btn(f"{label} · {count} matches", f"tour:eqz:{i}:{n}:{ng}:{legs}")])
            rows.append([btn("⬅️ Back", f"tour:esg:{i}:{n}")])
            await B.edit_any(q.message, head(f"⚡ SUPER {total}" + (f" · {ng} GROUPS" if ng > 1 else "")) +
                             "Should teams face each other <b>once</b> or <b>twice</b>" +
                             (" (inside their group)?" if ng > 1 else "?"), kb(rows))
            return
        legs = 2 if act == "eqz" and len(p) > 5 and p[5] == "2" else 1
        await q.answer("Done ✅")
        await B.edit_any(q.message, head("🏁 GROUP STAGE ENDED") + _qual_text(t, n, ng))
        await _do_qualify(ctx, t, n, ng, legs)
    elif act == "x":
        if t.get("phase") != "done":
            await q.answer("Only an ended tournament can be deleted. End it first with /endtour.", show_alert=True)
            return
        await q.answer()
        await B.edit_any(q.message, head("🗑 DELETE") + _del_warning(t),
                         kb([[btn("✅ Yes, delete", f"tour:xy:{i}"), btn("❌ No", f"tour:p:{i}")]]))
    elif act == "xy":
        if t.get("phase") != "done":
            await q.answer("Only an ended tournament can be deleted.", show_alert=True)
            return
        _wipe_tour(t)
        await q.answer("Deleted.")
        await B.edit_any(q.message, "🗑 Tournament and all its teams deleted.")


def _fixtures_screen(t, page=0, unset_only=False):
    entries = []  # (section heading or None, match)
    for m in _mixed(t["matches"]):
        st = m.get("stage", "group")
        if st == "group":
            entries.append((None, m))
        elif st == "super":
            entries.append((f"⚡ SUPER {len(t['super']['teams'])}" if t.get("super") else "⚡ SUPER", m))
        else:
            entries.append(("🏆 PLAYOFFS", m))
    if unset_only:
        entries = [(sec, m) for sec, m in entries if m["status"] == "pending"]
    title = head(f"📋 {esc(t['name']).upper()} · " + ("UNSCHEDULED MATCHES" if unset_only else "FIXTURES"))
    if not entries:
        return title + ("Every match has a date, time & venue. See /schedule." if unset_only
                        else "No fixtures yet."), None
    pages = max(1, (len(entries) + FIX_PER_PAGE - 1) // FIX_PER_PAGE)
    page = max(0, min(page, pages - 1))
    chunk = entries[page * FIX_PER_PAGE:(page + 1) * FIX_PER_PAGE]
    lines, last = [], None
    for sec, m in chunk:
        if sec and sec != last:
            if lines:
                lines.append("")
            lines.append(f"<b>{esc(sec)}</b>")
        last = sec
        lines.append(mline(t, m))
    legend = "  ".join(f"{GROUP_DOT.get(str(g), '🔹')} Group {esc(g)}" for g in t["groups"])
    if legend:
        lines += ["", legend]
    if pages > 1:
        lines.append(f"Page {page + 1}/{pages}")
    markup = kb([_nav_row("tour:fu" if unset_only else "tour:fp", t["id"], page, pages)]) if pages > 1 else None
    return title + "\n".join(lines), markup


def _played_any(t):
    """True once any match has started or finished: from then on the schedule can't be remade."""
    return any(m["status"] in ("lineup", "live", "done") for m in t["matches"])


def _remake_split(t):
    """-> (fixed, movable): with nothing played yet, every group match can be re-dealt."""
    return [], [m for m in t["matches"] if m.get("stage", "group") == "group"]


def _alternate(ms):
    """Takes one match from each group in turn (A, B, A, B ...), every group keeping its own round order."""
    queues = {}
    for m in sorted(ms, key=lambda x: (x.get("round", 1), x["no"])):
        queues.setdefault(str(m["group"]), []).append(m)
    out, keys = [], sorted(queues)
    while any(queues.values()):
        for g in keys:
            if queues[g]:
                out.append(queues[g].pop(0))
    return out


def _remake(t, keep_slots):
    """Re-deals the group matches in A, B, A, B order (only called while nothing has been played).
    keep_slots: the date/time/venue slots stay in the timetable and are handed to the matches in the new
    order; otherwise every unplayed match goes back to 'no time / no venue'."""
    if _played_any(t):
        return 0
    _, movable = _remake_split(t)
    if not movable:
        return 0
    nums = sorted(m["no"] for m in movable)
    slots = sorted(((m["ts"], m["venue"]) for m in movable
                    if m["status"] == "scheduled" and m.get("ts") and m.get("venue")), key=lambda x: x[0])
    order = _alternate(movable)
    for m, n in zip(order, nums):
        m["no"] = n
        m["ts"], m["venue"], m["status"] = None, None, "pending"
        for k in [k for k in m if k.startswith("rem")]:  # reminders belong to the old slot
            m.pop(k, None)
    if keep_slots:
        for m, (ts, v) in zip(order, slots):
            m["ts"], m["venue"] = ts, v
            _status(m)
    t["matches"].sort(key=lambda m: m["no"])
    _save()
    return len(order)


def _clear_all_schedule(t):
    """Removes date, time & venue from every unplayed match. Started / finished matches are left alone."""
    n = 0
    for m in t["matches"]:
        if m["status"] not in ("pending", "scheduled"):
            continue
        if m.get("ts") or m.get("venue"):
            n += 1
        m["ts"] = m["venue"] = None
        m["status"] = "pending"
        for k in [k for k in m if k.startswith("rem")]:  # reminders belong to the old slot
            m.pop(k, None)
    _save()
    return n


async def clearallschedule_cmd(update, ctx):
    """/clearallschedule - host / sudo: removes the date, time & venue of every unplayed match (asks first)."""
    msg, user = update.message, update.effective_user
    t = _read_tour(update)
    if not t:
        await msg.reply_text("I couldn't tell which tournament. Use this in its group.")
        return
    if not _can_edit(t, user.id):
        await msg.reply_text("Only the tournament host, a sudo user or the owner can clear the schedule.")
        return
    n = sum(1 for m in t["matches"] if m["status"] in ("pending", "scheduled") and (m.get("ts") or m.get("venue")))
    if not n:
        await msg.reply_text("No match has a date, time or venue to clear.")
        return
    await msg.reply_text(head("🧹 CLEAR ALL SCHEDULE") +
                         f"This removes the date, time & venue from <b>{n}</b> match(es).\n"
                         "Matches already started or finished are not touched.\n\n"
                         "Are you sure?", parse_mode=B.HTML, reply_markup=kb([
        [btn("🧹 Yes, Clear Everything", f"tour:cs:{t['id']}:y")],
        [btn("✖️ Cancel", f"tour:cs:{t['id']}:x")]]))


def _clear_one_schedule(m):
    """Removes date, time & venue (and the old slot's reminders) from one unplayed match."""
    m["ts"] = m["venue"] = None
    m["status"] = "pending"
    for k in [k for k in m if k.startswith("rem")]:  # reminders belong to the old slot
        m.pop(k, None)
    _save()


async def clearschedule_cmd(update, ctx):
    """/clearschedule [Match_Number] - host / sudo: removes the date, time & venue of one unplayed match."""
    msg = update.message
    t, err = _staff_tour(update)
    if err:
        await msg.reply_text(err)
        return
    if not ctx.args or not ctx.args[0].lstrip("mM#").isdigit():
        await _reply(msg, "Usage: <code>/clearschedule [Match_Number]</code>\nExample: <code>/clearschedule 5</code>\n"
                          "Removes the date, time & venue of that match (use /clearallschedule for every match).")
        return
    m = _match(t, ctx.args[0].lstrip("mM#"))
    if not m:
        await msg.reply_text("There is no such match number.")
        return
    if m["status"] in ("lineup", "live"):
        await _reply(msg, f"🔴 <b>M{m['no']}</b> is being played right now. "
                          f"Use /resetmatch {m['no']} to cancel it and unschedule it.")
        return
    if m["status"] == "done":
        await _reply(msg, f"✅ <b>M{m['no']}</b> is already completed, so there is no schedule to clear.")
        return
    if not (m.get("ts") or m.get("venue")):
        await _reply(msg, f"<b>M{m['no']}</b> has no date, time or venue to clear.")
        return
    _clear_one_schedule(m)
    await _reply(msg, head(f"🧹 M{m['no']} CLEARED") +
                 f"{esc(_tname(t, m['a']))} vs {esc(_tname(t, m['b']))}\n"
                 "Date, time & venue removed. Set a new slot in /hpanel → Schedule, or see /fixtures.")


async def remakeschedule_cmd(update, ctx):
    """/remakeschedule - host / sudo: rebuilds the group matches as A, B, A, B ... (only before any match is played)."""
    msg, user = update.message, update.effective_user
    t = _read_tour(update)
    if not t:
        await msg.reply_text("I couldn't tell which tournament. Use this in its group.")
        return
    if not _can_edit(t, user.id):
        await msg.reply_text("Only the tournament host, a sudo user or the owner can remake the schedule.")
        return
    if _played_any(t):
        await msg.reply_text("❌ The schedule can only be remade before any match has been played. "
                             "A match has already started or finished in this tournament.")
        return
    _, movable = _remake_split(t)
    if not movable:
        await msg.reply_text("There are no group matches to remake.")
        return
    slots = sum(1 for m in movable if m["status"] == "scheduled")
    text = (head("🔁 REMAKE SCHEDULE") +
            f"This puts all <b>{len(movable)}</b> group matches in the proper order — "
            "🔵 A, 🟢 B, 🔵 A, 🟢 B … — and renumbers them (M1 = Group A, M2 = Group B …).\n"
            "It only works while no match has been played.\n\n"
            f"🗓 Time slots already set: <b>{slots}</b>\n\n"
            "<b>Keep time slots</b> — the same dates / times / venues stay, the matches in them are rearranged.\n"
            "<b>Clear dates</b> — unplayed matches lose their date, time & venue (then use ⚡ Auto-schedule in /hpanel).")
    await msg.reply_text(text, parse_mode=B.HTML, reply_markup=kb([
        [btn("✅ Remake · Keep Time Slots", f"tour:rs:{t['id']}:k")],
        [btn("🧹 Remake · Clear Dates", f"tour:rs:{t['id']}:c")],
        [btn("✖️ Cancel", f"tour:rs:{t['id']}:x")]]))


async def fixtures_cmd(update, ctx):
    """/fixtures - matches that are not scheduled yet (no date, time or venue), paged."""
    t = _running_tour(update)
    if not t:
        await update.message.reply_text(NO_TOUR)
        return
    text, markup = _fixtures_screen(t, 0, unset_only=True)
    await update.message.reply_text(text, parse_mode=B.HTML, reply_markup=markup,
                                    disable_web_page_preview=True)


async def _send_fixtures(ctx, t, chat_id):
    text, markup = _fixtures_screen(t, 0)
    await B.say(ctx, chat_id, text, markup)


# ------------------------------------------------------------------ typed answers from the panel
async def _i_vadd(update, ctx, st, text):
    msg, t = update.message, _tour(st["tid"])
    INPUT.pop((msg.chat_id, msg.from_user.id), None)
    if not t:
        return
    ok, bad = await _check_venues(ctx, text, msg.chat_id)
    added = []
    for v in ok:
        if not any(x["id"] == v["id"] for x in t["venues"]):
            t["venues"].append(v)
            added.append(v)
    _save()
    await msg.reply_text(_venue_report(added, bad) or "Nothing added.", parse_mode=B.HTML)
    s = screen_venues(t)
    await B.say(ctx, msg.chat_id, s[0], s[1])


async def _i_date(update, ctx, st, text):
    msg, t = update.message, _tour(st["tid"])
    if not t:
        INPUT.pop((msg.chat_id, msg.from_user.id), None)
        return
    ts = parse_when(text, t["rules"]["tz"])
    if not ts:
        await msg.reply_text("I couldn't read that. Try <code>15-11-2026 18:30</code> or "
                             "<code>tomorrow 8pm</code>.", parse_mode=B.HTML)
        return
    if ts <= time.time():
        await msg.reply_text("⏰ That date & time has already passed. Send a future date and time.")
        return
    INPUT.pop((msg.chat_id, msg.from_user.id), None)
    m = _match(t, st["no"])
    if m["status"] not in ("pending", "scheduled"):
        await msg.reply_text("This match already started.")
        return
    m["ts"] = ts
    _status(m)
    _save()
    clash = next((o for o in t["matches"] if o is not m and m.get("venue") and o.get("venue") == m["venue"]
                  and o.get("ts") and abs(o["ts"] - ts) < 20 * 60 and o["status"] != "done"), None)
    if clash:
        await msg.reply_text(f"⚠️ M{clash['no']} is at the same venue within 20 minutes.")
    s = screen_match(t, m)
    await B.say(ctx, msg.chat_id, s[0], s[1])


async def _i_sdate(update, ctx, st, text):
    msg, t = update.message, _tour(st["tid"])
    if not t:
        INPUT.pop((msg.chat_id, msg.from_user.id), None)
        return
    dm = _DATE.search(text)
    now = datetime.now(_tz(t["rules"]["tz"]))
    try:
        if not dm:
            raise ValueError
        y = dm.group(3)
        y = (int(y) + 2000 if len(y) == 2 else int(y)) if y else now.year
        d = datetime(y, int(dm.group(2)), int(dm.group(1))).date()
    except ValueError:
        await msg.reply_text("I couldn't read that. Try <code>25-11-2026</code> or <code>25/11</code>.", parse_mode=B.HTML)
        return
    if d < now.date():
        await msg.reply_text("That date has already passed. Send a later date.")
        return
    INPUT.pop((msg.chat_id, msg.from_user.id), None)
    m = _match(t, st["no"])
    s_ = screen_w_time(t, m, d)
    await B.say(ctx, msg.chat_id, s_[0], s_[1])


async def _i_stime(update, ctx, st, text):
    msg, t = update.message, _tour(st["tid"])
    if not t:
        INPUT.pop((msg.chat_id, msg.from_user.id), None)
        return
    d = _dparse(st["d"])
    ts = parse_when(f"{text} {d.strftime('%d-%m-%Y')}", t["rules"]["tz"])
    if not ts:
        await msg.reply_text("I couldn't read that. Try <code>18:45</code> or <code>6:45pm</code>.", parse_mode=B.HTML)
        return
    if ts <= time.time():
        await msg.reply_text("That time has already passed. Send a later time.")
        return
    INPUT.pop((msg.chat_id, msg.from_user.id), None)
    m = _match(t, st["no"])
    if m["status"] not in ("pending", "scheduled"):
        await msg.reply_text("This match already started.")
        return
    hm = datetime.fromtimestamp(ts, _tz(t["rules"]["tz"])).strftime("%H%M")
    if t["venues"]:
        s_ = screen_w_venue(t, m, d, hm)
    else:
        note = _apply_slot(t, m, ts)
        s_ = screen_match(t, m)
        s_ = (s_[0] + note + "\n" + quote("🏟 Add a venue in Venues to finish scheduling."), s_[1])
    await B.say(ctx, msg.chat_id, s_[0], s_[1])


async def _i_rule(update, ctx, st, text):
    msg, t, f = update.message, _tour(st["tid"]), st["field"]
    if not t:
        INPUT.pop((msg.chat_id, msg.from_user.id), None)
        return
    spec = {"overs": (1, B.MAX_OVERS), "playing": (2, B.MAX_TEAM), "pick_secs": (60, 1800),
            "win_pts": (0, 10), "tie_pts": (0, 10),
            "max_bowl": (0, t["rules"]["overs"] if t else 1), "max_full": (0, t["rules"]["playing"] if t else 1),
            "squad_max": (t["rules"]["playing"] if t else 2, 50)}
    if f == "name":
        if not text or len(text) > 40:
            await msg.reply_text("Send a name up to 40 characters.")
            return
        t["name"] = text
    elif f == "tz":
        if not _tz_ok(text):
            await msg.reply_text("Unknown timezone. Use e.g. Asia/Kolkata or +05:30.")
            return
        t["rules"]["tz"] = text.strip()
    else:
        lo, hi = spec[f]
        if not text.isdigit() or not lo <= int(text) <= hi:
            await msg.reply_text(f"Send a number between {lo} and {hi}.")
            return
        t["rules"][f] = int(text)
    INPUT.pop((msg.chat_id, msg.from_user.id), None)
    _save()
    s = screen_rules(t)
    await B.say(ctx, msg.chat_id, "✅ Saved.\n\n" + s[0], s[1])


async def _i_auto1(update, ctx, st, text):
    msg, t = update.message, _tour(st["tid"])
    ts = parse_when(text, t["rules"]["tz"]) if t else None
    if not ts:
        await msg.reply_text("I couldn't read that. Try <code>15-11-2026 18:30</code>.", parse_mode=B.HTML)
        return
    if ts <= time.time():
        await msg.reply_text("⏰ That time has already passed. Send a future date and time.")
        return
    await _ask(ctx, msg.chat_id, head("⚡ AUTO-SCHEDULE") + "<b>2/2</b> · Minutes between matches at the same venue "
               "(e.g. <code>45</code>)", msg.from_user.id, {"kind": "auto2", "tid": st["tid"], "ts0": ts})


async def _i_auto2(update, ctx, st, text):
    msg, t = update.message, _tour(st["tid"])
    if not text.isdigit() or not 5 <= int(text) <= 1440:
        await msg.reply_text("Send minutes between 5 and 1440.")
        return
    INPUT.pop((msg.chat_id, msg.from_user.id), None)
    k = 0
    for m in _mixed(t["matches"]):
        if m["status"] != "pending":
            continue
        v = t["venues"][k % len(t["venues"])]
        m["venue"], m["ts"] = v["id"], st["ts0"] + (k // len(t["venues"])) * int(text) * 60
        _status(m)
        k += 1
    _save()
    await msg.reply_text(f"✅ {k} match(es) scheduled.")
    await _send_fixtures(ctx, t, msg.chat_id)


# ------------------------------------------------------------------ match start: playing XI -> engine
def _venue_busy(t, chat_id):
    if chat_id in B.tgames or chat_id in B.games:
        return True
    if B.auction_mode and B.auction_mode.active_auction(chat_id):
        return True
    return any(m["venue"] == chat_id and m["status"] in ("lineup", "live")
               for x in DB["items"].values() for m in x["matches"])


_TICK_LOCK = None
_TASKS = set()  # background tasks (kept referenced so they are not garbage collected)


def _spawn(coro):
    """Run slow match-start work independently and always report background failures."""
    task = asyncio.ensure_future(coro)
    _TASKS.add(task)

    def _done(completed):
        _TASKS.discard(completed)
        if completed.cancelled():
            return
        try:
            error = completed.exception()
        except asyncio.CancelledError:
            return
        if error is not None:
            logging.getLogger("cricket").error(
                "Tournament background task failed",
                exc_info=(type(error), error, error.__traceback__))

    task.add_done_callback(_done)
    return task


async def tick(ctx):
    """Runs every 5 s, and also at the exact second a scheduled match is due (see _tick)."""
    global _TICK_LOCK
    if _TICK_LOCK is None:
        _TICK_LOCK = asyncio.Lock()
    async with _TICK_LOCK:  # the regular tick and an exact-time tick never overlap
        await _tick(ctx)


async def _tick(ctx):
    now, changed = time.time(), False
    # Matches due within the next 25 s get their own one-shot job at the exact second, so a match
    # starts on time instead of waiting for the next tick.
    for t in list(DB["items"].values()):
        if t.get("phase") == "done":
            continue
        for m in t["matches"]:
            if m["status"] == "scheduled" and m.get("ts") and now < m["ts"] <= now + 25:
                name = f"tgo:{t['id']}:{m['no']}:{int(m['ts'])}"
                if not ctx.job_queue.get_jobs_by_name(name):
                    ctx.job_queue.run_once(tick, max(0.0, m["ts"] - now) + 0.1, name=name,
                                           job_kwargs={"misfire_grace_time": 60})
    # Matches that are due go FIRST, so a slow message about another match can never delay a start.
    todo = [(t, m) for t in list(DB["items"].values()) for m in list(t["matches"])]
    todo.sort(key=lambda tm: 0 if (tm[1]["status"] == "scheduled" and tm[1].get("ts") and tm[1]["ts"] <= now) else 1)
    for t, m in todo:
        try:  # one broken match (a failed message, odd data) must not stop the other matches from starting
            if await _tick_match(ctx, t, m, now):
                changed = True
        except Exception:
            logging.getLogger("cricket").exception(
                "Tournament tick failed (tournament=%s, match=%s)",
                t.get("id"), m.get("no"))
    for tid_, t_ in list(DB["items"].items()):  # throw-away /dummytourmatch tournaments disappear after the test
        if not t_.get("dummy"):
            continue
        st_ = t_["matches"][0]["status"]
        if st_ == "pending":  # cancelled / ended without a result
            DB["items"].pop(tid_, None)
            changed = True
        elif st_ == "done":
            t_.setdefault("dummy_done", now)
            if now - t_["dummy_done"] > 180:
                DB["items"].pop(tid_, None)
                changed = True
    if changed:
        _save()


async def _tick_match(ctx, t, m, now) -> bool:
    """One match's step of the tick. -> True if the saved state changed."""
    changed = False
    if (m["status"] == "scheduled" and m.get("ts") and m.get("venue")
            and -1800 < m["ts"] - now <= LOCK_SECS):  # last 5 minutes: clear the venue group
        await _free_venue(ctx, t, m)
    if m["status"] in ("pending", "scheduled") and t.get("phase") != "done":
        ao, bo = t["teams"][m["a"]].get("out"), t["teams"][m["b"]].get("out")
        if ao != bo:  # a team that left the tournament: its new fixtures are free wins for the other side
            out, win = (m["a"], m["b"]) if ao else (m["b"], m["a"])
            await _award(ctx, t, m, win, f"{_tname(t, win)} won by walkover ({_tname(t, out)} forfeited the tournament)",
                         f"🚫 <b>{esc(_tname(t, out))}</b> has forfeited the tournament.", [t["home"]])
            return True
    if m["status"] == "live":
        if m["venue"] in B.tgames:
            m.pop("gone", None)
        elif not m.get("gone"):  # give t_finish a moment to report the result first
            m["gone"] = 1
        else:  # ended early (/endgame) without a result
            m["status"], m["ts"] = "pending", None
            m.pop("gone", None)
            changed = True
            await _tell(ctx, t, f"⚠️ <b>M{m['no']}</b> ({esc(_tname(t, m['a']))} vs "
                        f"{esc(_tname(t, m['b']))}) was ended without a result. Set a new date & time "
                        "in /hpanel to replay it.")
    elif m["status"] == "lineup":
        pk = PICK.get((t["id"], m["no"]))
        age = now - (m.get("lineup_ts") or now)
        if not m.get("lineup_ts"):
            m["lineup_ts"] = now
            changed = True
        elif pk is None and age > 300 and m["venue"] not in B.tgames:  # nothing is running for this lineup any more: put it back in the schedule
            print(f"[tournament] M{m['no']} of {t.get('id')} was stuck in lineup, rescheduling it")
            m["status"] = "scheduled"
            changed = True
        elif pk is not None and not pk.get("starting") and age > 2 * m["cfg"]["pick_secs"] + 180 + 420:
            side = pk.get("turn") or "a"  # the pick timer was lost: the team that was picking forfeits
            print(f"[tournament] M{m['no']} of {t.get('id')} lineup timer lost, forfeiting {side}")
            await _forfeit(ctx, t, m, side)
            changed = True
    elif m["status"] == "scheduled" and m["ts"] > now:
        if await _remind(ctx, t, m, now):
            changed = True
    elif m["status"] == "scheduled" and m["ts"] <= now:
        short = _short_team(t, m)
        if short:
            m["why"] = f"{short} had fewer than {B.MIN_TEAM} players"
            if not m.get("short"):
                m["short"] = True
                changed = True
                await _tell(ctx, t, f"⏳ <b>M{m['no']}</b> is due but <b>{esc(short)}</b> has fewer than "
                            f"{B.MIN_TEAM} players. Add players with /addsquad; the match starts "
                            "automatically once both squads are ready.", also=[m["venue"]])
            return changed
        m.pop("short", None)
        if _venue_busy(t, m["venue"]):
            m["why"] = "the venue was busy with another game"
            if not m.get("late"):
                m["late"] = True
                changed = True
                await _tell(ctx, t, f"⏳ <b>M{m['no']}</b> is due but its venue is busy. "
                            "It starts automatically as soon as the venue is free.", also=[m["venue"]])
            return changed
        m.pop("late", None)
        if _team_busy(t, m["a"]) or _team_busy(t, m["b"]):  # a team can't play two matches at once
            m["why"] = "a team was still in another match"
            if not m.get("tbusy"):
                m["tbusy"] = True
                changed = True
                await _tell(ctx, t, f"⏳ <b>M{m['no']}</b> is due but a team is still in another match. "
                            "It starts automatically when that match ends.", also=[m["venue"]])
            return changed
        m.pop("tbusy", None)
        late_by = now - m["ts"]
        if late_by > 15:
            print(f"[tournament] M{m['no']} of {t.get('id')} started {late_by:.0f}s after its time")
        m["status"] = "lineup"  # claimed right now, so no other tick can start it twice
        _spawn(_lineup_task(ctx, t, m))
        changed = True
    return changed


async def _tell(ctx, t, text, also=()):
    for chat in {t["home"], t["host_id"], *[c for c in also if c]}:
        try:
            await B.say(ctx, chat, text)
        except TelegramError:
            pass


def _cap_idx(tm):
    """Index of the player who must be in the XI: the captain (else the vice captain, else the first)."""
    for who in (tm.get("cap"), tm.get("vc")):
        for i, pl in enumerate(tm["players"]):
            if pl["uid"] == who and pl["uid"] > 0:  # a fake-id captain can never send /bowling
                return i
    for i, pl in enumerate(tm["players"]):
        if pl["uid"] > 0:
            return i
    return 0


def _pick_job(tid, no, side):
    return f"txi:{tid}:{no}:{side}"


async def _lineup_task(ctx, t, m):
    try:
        await _begin_lineup(ctx, t, m)
    except Exception as e:  # e.g. the bot was removed from the venue group
        print("[tournament] could not start match:", e)
        m["status"], m["venue"] = "pending", None
        PICK.pop((t["id"], m["no"]), None)
        _save()
        await _tell(ctx, t, f"⚠️ <b>M{m['no']}</b> could not start (venue unreachable). "
                    "Pick another venue in /hpanel → Schedule.")


def _used_mids():
    return {mm.get("mid") for tt in DB["items"].values() for mm in tt["matches"] if mm.get("mid")}


def match_id(t, m):
    """The 4-digit Match ID (1000-9999) for /resumematch. Made once per match, unique across all tournaments."""
    if not m.get("mid"):
        used = _used_mids()
        free = [n for n in range(1000, 10000) if n not in used]
        m["mid"] = random.choice(free) if free else random.randint(1000, 9999)
        _save()
    return str(m["mid"])


def find_match(mid):
    """4-digit Match ID -> (tournament, match) or (None, None)."""
    for tt in DB["items"].values():
        for mm in tt["matches"]:
            if str(mm.get("mid")) == str(mid):
                return tt, mm
    return None, None


def _tour_by_code(key, update):
    """Tournament from its initials (MCL), its full name or its number. -> (tournament, error)."""
    initials = lambda name: "".join(w[0] for w in re.findall(r"\w+", name)).lower()
    key = _tnorm(key)
    hit = [tt for tt in DB["items"].values() if key in (_tnorm(tt["name"]), initials(tt["name"]), str(tt["id"]))]
    if len(hit) > 1:
        here = [tt for tt in hit if tt in _here(update)]
        hit = here if len(here) == 1 else hit
    if _in_group(update):
        hit = [tt for tt in hit if tt in _here(update)]
    if not hit:
        return None, f"I couldn't find a tournament called {key.upper()}. Use its initials, e.g. MCL."
    if len(hit) > 1:
        return None, "More than one tournament matches that: " + ", ".join(f"{tt['name']} (code {tt['id']})" for tt in hit)
    return hit[0], None


async def matchid_cmd(update, ctx):
    """/matchid [TourCode][MatchNumber] - e.g. /matchid MCL15: shows the Match ID before the match starts."""
    msg, user = update.message, update.effective_user
    raw = " ".join(ctx.args).strip()
    mt = re.fullmatch(r"(\d{1,5})[\s\-_:]+(\d{1,4})", raw) or re.fullmatch(r"(\D+?)[\s\-_#]*(\d{1,4})", raw)
    if not mt:
        await _reply(msg, "Usage: <code>/matchid [TourCode][MatchNumber]</code>\nExample: <code>/matchid MCL15</code>")
        return
    t, err = _tour_by_code(mt.group(1), update)
    if err:
        await msg.reply_text(err)
        return
    if not _can_edit(t, user.id):
        await msg.reply_text("Only the bot owner, a sudo user or the tournament host can use this.")
        return
    m = _match(t, mt.group(2))
    if not m:
        await msg.reply_text(f"{t['name']} has no match number {int(mt.group(2))}.")
        return
    mid = match_id(t, m)  # made now if the match has none yet; the DM at match start shows the same ID
    when = fmt_ts(m["ts"], t["rules"]["tz"]) if m.get("ts") else "not scheduled"
    await msg.reply_text(
        f"🏆 <b>Tournament Match</b>\n{esc(_tname(t, m['a']))} Vs {esc(_tname(t, m['b']))}\n"
        f"Match No- <b>M{m['no']}</b> · {esc(t['name'])}\n"
        f"Venue- {_vlink(t, m.get('venue'))}\nTime- {esc(when)} · {m['status']}\n"
        f"Match ID- <code>{mid}</code>\n\nIf the match stops: <code>/resumematch {mid}</code>",
        parse_mode=B.HTML, disable_web_page_preview=True)


async def _dm_match_id(ctx, t, m):
    """Before a match: tells the bot owner(s) and the tournament host(s) which match is starting and its Match ID."""
    vid = m.get("venue")
    v = next((v for v in t["venues"] if v["id"] == vid), None)
    venue = esc(v["title"]) if v else "-"
    url = (v or {}).get("link") if v else None
    if v and not (url and url.startswith("https://")):
        url = await _group_link(ctx, vid)
    if v and url and url.startswith("https://"):
        venue = f'<a href="{html.escape(url, quote=True)}">{esc(v["title"])}</a>'
    mid = match_id(t, m)
    text = (f"🏆 <b>Tournament Match</b>\n"
            f"{esc(_tname(t, m['a']))} Vs {esc(_tname(t, m['b']))}\n"
            f"Match No- <b>M{m['no']}</b>\n"
            f"Venue- {venue}\n"
            f"Match ID- <code>{mid}</code>\n\n"
            f"If the match stops: <code>/resumematch {mid}</code>")
    who = []
    for uid in [*sorted(B.OWNER_IDS), t.get("host_id"), *t.get("cohosts", ())]:
        if uid and uid not in who:
            who.append(uid)
    for uid in who:
        try:
            await ctx.bot.send_message(uid, text, parse_mode=B.HTML, disable_web_page_preview=True)
        except Exception:  # they have not started the bot in DM, or blocked it
            pass


FINAL_HYPE = [
    "⏳ <b>{wait}</b>\n🏁 <b>{race}</b>\n\n"
    "Months of grind, every win, every heartbreak, all of it comes down to ONE match. "
    "{a} 🆚 {b}: only one name goes on the <b>{tour}</b> trophy. Stay calm, back your team and play like champions!",
    "🔥 <b>{wait}</b>\n🏁 <b>{race}</b>\n\n"
    "The crowd is in, the lights are on and the trophy of <b>{tour}</b> is waiting. "
    "{a} and {b} have fought their way here and now there is nowhere left to hide. Let the best team win!",
]


async def _final_hype(ctx, t, m, chat, a, b):
    """\"The wait ends\" post at the start of the final (uses the /addfile tourfinal media if there is one)."""
    text = random.choice(FINAL_HYPE).format(
        wait=fancy("THE WAIT ENDS"), race=fancy("THE FINAL RACE TO GLORY BEGINS"),
        a=f"<b>{esc(a['name'])}</b>", b=f"<b>{esc(b['name'])}</b>", tour=esc(t["name"]))
    cap = f"🏆 <b>{esc(t['name']).upper()} · {fancy('GRAND FINAL')}</b>\n🔴 {esc(a['name'])}  🆚  🔵 {esc(b['name'])}\n\n{text}"
    if getattr(B, "MEDIA", {}).get("tour_final") and _vis_len(cap) <= 1024:
        await _banner(ctx, chat, "tour_final", cap)
    else:
        await B.say_long(ctx, chat, cap)


# ------------------------------------------------------------------ match poster (first message of a tour match)
POSTER_BG = "match_poster_bg.jpg"  # added with /addpng


async def _poster_logo(ctx, tm):
    """The team's logo as bytes, or None (no logo, a GIF/video logo, or the download failed)."""
    kind, _, fid = (tm.get("logo") or "").partition(":")
    if kind != "photo" or not fid:
        return None

    async def fetch():
        f = await ctx.bot.get_file(fid)
        return bytes(await f.download_as_bytearray())

    try:
        return await asyncio.wait_for(fetch(), 10)
    except Exception:
        logging.getLogger("cricket").exception("logo download failed")
        return None


def _poster_lines(name, count=2):
    """A team name on up to `count` lines, split where the longest line is shortest."""
    words = name.split()
    if count < 2 or len(words) < 2:
        return [name]
    cuts = [[" ".join(words[:i])] + _poster_lines(" ".join(words[i:]), count - 1) for i in range(1, len(words))]
    return min(cuts, key=lambda c: (max(map(len, c)), len(c)))


def _poster_font(size, text):
    """Poppins Bold Italic (added with /addpng) if it can draw every letter of `text`, else None."""
    from PIL import ImageFont
    here = os.path.dirname(os.path.abspath(__file__))
    name = "Poppins-BoldItalic.ttf"
    for d in (B.ASSET_DIR, os.path.join(here, "assets"), here, "/usr/share/fonts/truetype/google-fonts"):
        path = os.path.join(d, name)
        if os.path.isfile(path):
            font = ImageFont.truetype(path, size)
            return font if all(c.isspace() or B._has_glyph(font, c) for c in text) else None
    return None


def _poster_name(img, cx, cy, name, size, maxw, maxh, accent, count=2):
    """Heavy outlined team name (white first line, bigger team-colour last line), centred on (cx, cy)."""
    from PIL import Image, ImageDraw, ImageFilter
    clean = " ".join(unicodedata.normalize("NFKC", str(name)).split()).upper() or "TEAM"  # fancy letters -> plain
    if _poster_font(40, clean) is None:  # leave out emoji / symbols so the name keeps the heavy font
        words = " ".join("".join(c for c in clean if _poster_font(40, c) is not None).split())
        if words and not any(c.isalnum() and _poster_font(40, c) is None for c in clean):
            clean = words
    lines = _poster_lines(clean, count)
    scale = [1.0] * len(lines)
    if len(lines) > 1:
        scale[-1] = 1.18
    special = _poster_font(40, clean) is None  # emoji / other scripts: the fallback-font drawer handles them

    def width(text, px):
        return B._mixed_width(text, px) if special else _poster_font(px, clean).getlength(text)

    def sizes(px):
        return [int(px * k) for k in scale]

    while size > 24 and (max(width(x, s) for x, s in zip(lines, sizes(size))) > maxw
                         or sum(sizes(size)) * 0.98 > maxh):
        size -= 2
    px = sizes(size)
    for i, x in enumerate(lines):  # a very long single word: cut it rather than overflow
        while len(x) > 3 and width(x, px[i]) > maxw:
            x = x[:-1]
        lines[i] = x

    y = cy - sum(px) * 0.98 / 2
    for i, (text, s) in enumerate(zip(lines, px)):
        mid = int(y + s * 0.49)
        y += s * 0.98
        edge = max(3, s // 14)
        colour = accent if i and i == len(lines) - 1 else (255, 255, 255)
        if special:
            B._draw_mixed(img, (cx, mid), text, s, True, colour, "m", stroke=(edge, (0, 0, 0)))
            continue
        font = _poster_font(s, clean)
        shadow = Image.new("L", img.size, 0)
        ImageDraw.Draw(shadow).text((cx + 5, mid + 7), text, font=font, fill=230, anchor="mm",
                                    stroke_width=edge, stroke_fill=230)
        img.paste((0, 0, 0), (0, 0), shadow.filter(ImageFilter.GaussianBlur(4)))
        ImageDraw.Draw(img).text((cx, mid), text, font=font, fill=(3, 5, 14), anchor="mm",
                                 stroke_width=edge + 1, stroke_fill=(3, 5, 14))
        # letters filled top-to-bottom: white -> silver, or light -> deep team colour
        mask = Image.new("L", img.size, 0)
        ImageDraw.Draw(mask).text((cx, mid), text, font=font, fill=255, anchor="mm",
                                  stroke_width=1, stroke_fill=255)
        box = mask.getbbox()
        if not box:
            continue
        low = (185, 200, 225) if colour == (255, 255, 255) else tuple(int(c * 0.72) for c in colour)
        h = box[3] - box[1]
        ramp = Image.linear_gradient("L").resize((box[2] - box[0], h))
        fill = Image.composite(Image.new("RGB", ramp.size, low), Image.new("RGB", ramp.size, colour), ramp)
        img.paste(fill, box[:2], mask.crop(box))


def _poster_glow(img, pts, colour, width=8, fill=None):
    """A closed shape with a neon edge in the team colour (drawn smooth, with a soft glow around it)."""
    from PIL import Image, ImageDraw, ImageFilter
    halo = Image.new("L", img.size, 0)
    ImageDraw.Draw(halo).line(pts + pts[:2], fill=255, width=width * 4, joint="curve")
    img.paste(colour, (0, 0), halo.filter(ImageFilter.GaussianBlur(width * 2)))
    big = Image.new("RGBA", (img.width * 2, img.height * 2), (0, 0, 0, 0))
    d = ImageDraw.Draw(big)
    double = [(x * 2, y * 2) for x, y in pts]
    if fill:
        d.polygon(double, fill=fill)
    d.line(double + double[:2], fill=colour, width=width * 2, joint="curve")
    d.line(double + double[:2], fill=(255, 255, 255), width=4, joint="curve")
    small = big.resize(img.size, Image.Resampling.LANCZOS)
    img.paste(small, (0, 0), small)


def _poster_banner(img, cx, cy, half_h, colour):
    """The pointed name plate under a team logo, with a small star at the bottom."""
    w, h = 292, half_h
    shape = [(-w + 45, -h), (w - 45, -h), (w + 12, -h - 14), (w - 14, -10), (w + 8, 4), (w - 85, h - 16),
             (60, h), (0, h + 14), (-60, h), (-w + 85, h - 16), (-w - 8, 4), (-w + 14, -10), (-w - 12, -h - 14)]
    _poster_glow(img, [(cx + x, cy + y) for x, y in shape], colour, 7, fill=(9, 10, 20))
    star = [(0, -26), (7, -8), (27, -8), (11, 4), (17, 23), (0, 11), (-17, 23), (-11, 4), (-27, -8), (-7, -8)]
    _poster_glow(img, [(cx + x, cy + h + 14 + y) for x, y in star], colour, 3, fill=(225, 232, 245))


def _match_poster_png(name_a, logo_a, name_b, logo_b) -> bytes:
    """Logo ring + name banner for each team; a team without a logo gets its name banner only."""
    import io
    import math
    from PIL import Image, ImageDraw, ImageOps
    here = os.path.dirname(os.path.abspath(__file__))
    paths = [os.path.join(d, POSTER_BG) for d in (B.ASSET_DIR, here, os.path.join(here, "assets"))]
    img = Image.open(next((p for p in paths if os.path.isfile(p)), paths[1])).convert("RGB")
    for cx, name, raw, colour, accent in ((328, name_a, logo_a, (30, 140, 255), (90, 200, 255)),
                                          (1352, name_b, logo_b, (255, 35, 50), (255, 65, 65))):
        logo = None
        if raw:
            try:
                logo = ImageOps.exif_transpose(Image.open(io.BytesIO(raw))).convert("RGB")
            except Exception:
                logging.getLogger("cricket").exception("bad logo picture")
        if logo is None:
            _poster_banner(img, cx, 545, 135, colour)
            _poster_name(img, cx, 545, name, 112, 500, 235, accent)
            continue
        cy, r = 450, 212
        ring = [(cx + r * math.cos(i / 90 * math.pi), cy + r * math.sin(i / 90 * math.pi)) for i in range(180)]
        _poster_glow(img, ring, colour, 11, fill=(9, 10, 20))
        size = (2 * r - 20, 2 * r - 20)
        mask = Image.new("L", (size[0] * 3, size[1] * 3), 0)
        ImageDraw.Draw(mask).ellipse((0, 0, size[0] * 3 - 1, size[1] * 3 - 1), fill=255)
        img.paste(ImageOps.fit(logo, size), (cx - r + 10, cy - r + 10), mask.resize(size, Image.Resampling.LANCZOS))
        _poster_banner(img, cx, 738, 98, colour)
        _poster_name(img, cx, 738, name, 86, 490, 188, accent)
    out = io.BytesIO()
    img.save(out, "JPEG", quality=93)
    return out.getvalue()


async def _send_match_intro(ctx, chat, a, b, text, poster_only=False):
    """Sends the poster with `text` under it; plain text if the poster cannot be made or sent."""
    try:
        logo_a, logo_b = await asyncio.gather(_poster_logo(ctx, a), _poster_logo(ctx, b))
        png = await asyncio.to_thread(_match_poster_png, a["name"], logo_a, b["name"], logo_b)
        fits = _plain_len(text) <= 1000 and not poster_only
        await B._retry(ctx.bot.send_photo, chat, png, caption=text if fits else None,
                       parse_mode=B.HTML, **UPLOAD_WAIT)
        if fits:
            return
    except Exception:
        logging.getLogger("cricket").exception("match poster failed")
    if not poster_only:
        await B.say(ctx, chat, text)


async def _begin_lineup(ctx, t, m):
    m["status"] = "lineup"
    _auto_sync(t)  # the squads the captains pick from match the saved auction squads
    for key in ("a", "b"):  # link players who have since started the bot (before the XI numbers are fixed)
        _order_squad(t["teams"][m[key]])
    await _clear_notice(ctx, m)  # the reminder and "group reserved" messages have done their job
    _spawn(_dm_match_id(ctx, t, m))  # DM the owner + host(s) the Match ID (does not delay the match)
    tid, no, r = t["id"], m["no"], t["rules"]
    m["status"], m["cfg"] = "lineup", dict(r)
    m["lineup_ts"] = time.time()
    late_by = time.time() - (m.get("ts") or time.time())
    why = m.pop("why", None)
    late_note = ""
    if late_by > 120:
        mins = int(late_by // 60)
        span = f"{mins // 60} h {mins % 60} min" if mins >= 60 else f"{mins} min"
        late_note = f"\n⏱ Started {span} late ({why or 'the bot was offline or restarting at the scheduled time'})."
    _save()
    pk = {"sel": {"a": [], "b": []}, "need": {}, "ok": {}, "done": {"a": False, "b": False}, "turn": None}
    PICK[(tid, no)] = pk
    chat = m["venue"]
    a, b = t["teams"][m["a"]], t["teams"][m["b"]]
    mins, secs = divmod(r["pick_secs"], 60)
    wait = f"{mins} min{f' {secs}s' if secs else ''}"
    if m.get("stage") == "playoff" and m.get("key") == "final":  # the big one: a hype post before the XI picker opens
        await _send_match_intro(ctx, chat, a, b, "", poster_only=True)  # the final: poster comes before the hype
        try:
            await _final_hype(ctx, t, m, chat, a, b)
        except Exception:
            logging.getLogger("cricket").exception("final hype post failed")
    intro = (head(f"🏆 {esc(t['name']).upper()}") + f"<b>MATCH {no} · {mtitle(m)}</b>\n"
                f"🔴 {esc(a['name'])}  vs  🔵 {esc(b['name'])}\n{B.LINE}\n"
                f"🏏 {_ov_txt(r)} · 👥 {r['playing']} playing{late_note}\n"
                + quote(f"✅ 1) Captain / VC of both teams confirm presence (5 min)\n"
                        f"🪙 2) Toss between the captains (Team A calls, the winner chooses bat / bowl)\n"
                        f"📝 3) Playing XI — {esc(a['name'])} first, then {esc(b['name'])} ({wait} each).\n"
                        f"🧢 The captain must play. A team that doesn't show up loses by walkover."))
    if m.get("stage") == "playoff" and m.get("key") == "final":  # poster already sent above
        await B.say(ctx, chat, intro)
    else:
        await _send_match_intro(ctx, chat, a, b, intro)
    for side in ("a", "b"):
        tm = t["teams"][m[side]]
        # Every registered squad member is eligible for the Playing XI.
        # A player does not need to have started the bot in a private DM to be selected.
        usable = list(range(len(tm["players"])))
        pk["ok"][side] = usable
        pk["need"][side] = min(r["playing"], len(usable))
        if len(usable) <= r["playing"]:  # whole usable squad plays, nothing to pick
            pk["sel"][side] = list(usable)
            pk["done"][side] = True
        else:
            pk["sel"][side] = [_cap_idx(tm)]
    await _begin_presence(ctx, t, m)


# ------------------------------------------------------------------ presence check -> toss -> XI
PRESENCE_SECS = 300   # captain / vice captain of each team must press their team's button within 5 minutes
TOSS_SECS = 60        # the toss winner has 1 minute to choose bat / bowl (else the bot picks for them)


def _pc_job(tid, no):
    return f"tpc:{tid}:{no}"


def _tc_job(tid, no):
    return f"ttc:{tid}:{no}"


def _presence_view(t, m, pk):
    a, b = t["teams"][m["a"]], t["teams"][m["b"]]
    here = pk["here"]
    mark = lambda s: "✅ Present" if here[s] else "⏳ Waiting"
    text = (head("✅ CONFIRM PRESENCE") + f"🏏 <b>MATCH {m['no']} · {mtitle(m)}</b>\n{B.LINE}\n"
            f"🔴 <b>{esc(a['name'])}</b> — {mark('a')}\n🔵 <b>{esc(b['name'])}</b> — {mark('b')}\n{B.LINE}\n"
            f"🧢 Both Captains / Vice-Captains, press the button below for your presence to confirm "
            f"(within <b>{PRESENCE_SECS // 60} minutes</b>).\n⚠️ A team that doesn't show up loses by walkover.")
    rows = []
    if not here["a"]:
        rows.append([btn(f"🔴 {a['name'][:24]} — I'm here", f"tour:pc:{t['id']}:{m['no']}:a")])
    if not here["b"]:
        rows.append([btn(f"🔵 {b['name'][:24]} — I'm here", f"tour:pc:{t['id']}:{m['no']}:b")])
    return text, (kb(rows) if rows else None)


async def _begin_presence(ctx, t, m):
    pk = PICK.get((t["id"], m["no"]))
    if not pk:
        return
    pk["stage"], pk["here"] = "presence", {"a": False, "b": False}
    text, markup = _presence_view(t, m, pk)
    sent = None
    if getattr(B, "MEDIA", {}).get("tour_presence") and _vis_len(text) <= 1024:
        try:  # /addfile presence : picture / GIF / video above the buttons
            sent = await B.say_media(ctx, m["venue"], "tour_presence", text, markup)
        except TelegramError:
            logging.getLogger("cricket").exception("could not send the presence picture")
    if sent is None:
        sent = await B.say(ctx, m["venue"], text, markup)
    pk["pmsg"] = sent
    pk.setdefault("msgs", []).append(sent.message_id)
    ctx.job_queue.run_once(_presence_timeout, PRESENCE_SECS, data=(t["id"], m["no"]), name=_pc_job(t["id"], m["no"]))


async def _presence_cb(q, ctx, p):
    tid, no, side = p[2], int(p[3]), p[4]
    t = _tour(tid)
    m = _match(t, no) if t else None
    pk = PICK.get((int(tid), no))
    if not t or not m or not pk or m["status"] != "lineup" or pk.get("stage") != "presence":
        await q.answer("This confirmation is closed.", show_alert=True)
        return
    tm = t["teams"][m[side]]
    if q.from_user.id not in (tm["cap"], tm["vc"]):  # only the captain / vice captain of THAT team
        await q.answer("Only this team's captain or vice captain can confirm.", show_alert=True)
        return
    if pk["here"][side]:
        await q.answer("Already confirmed ✅", show_alert=True)
        return
    pk["here"][side] = True
    await q.answer("Presence confirmed ✅")
    if all(pk["here"].values()):
        for j in ctx.job_queue.get_jobs_by_name(_pc_job(int(tid), no)):
            j.schedule_removal()
        await B.edit_any(q.message, head("✅ BOTH TEAMS PRESENT") + f"🏏 <b>MATCH {no} · {mtitle(m)}</b>\n"
                         f"🔴 <b>{esc(t['teams'][m['a']]['name'])}</b> ✅\n🔵 <b>{esc(t['teams'][m['b']]['name'])}</b> ✅")
        pk["stage"] = "toss"
        _spawn(_do_toss(ctx, t, m))
    else:
        await B.edit_any(q.message, *_presence_view(t, m, pk))


async def _presence_timeout(ctx):
    tid, no = ctx.job.data
    t = _tour(tid)
    m = _match(t, no) if t else None
    pk = PICK.get((tid, no))
    if not m or not pk or m["status"] != "lineup" or pk.get("stage") != "presence":
        return
    absent = [s for s in ("a", "b") if not pk["here"][s]]
    if not absent:
        return
    if len(absent) == 2:  # nobody came: the match is not played, it goes back to the schedule
        _clear_pick(ctx, t, m)
        m["status"], m["ts"] = "pending", None
        m.pop("rem", None)
        _save()
        await _tell(ctx, t, f"⚠️ <b>M{no}</b>: neither team confirmed presence in time, so the match was cancelled. "
                    f"👑 {B.link(t['host_id'], t['host_name'])}: set a new date & time in /hpanel.", also=[m["venue"]])
        return
    loser, winner = m[absent[0]], m["b" if absent[0] == "a" else "a"]
    ln, wn = _tname(t, loser), _tname(t, winner)
    await _award(ctx, t, m, winner, f"{wn} won by walkover ({ln} didn't confirm presence)",
                 f"⏱ <b>{esc(ln)}</b> didn't confirm presence in time.", [m["venue"], t["home"]])


def _toss_view(t, m, pk):
    w = pk["toss_winner"]
    tm = t["teams"][m[w]]
    text = (f"🪙 <b>Toss won by {'🔴' if w == 'a' else '🔵'} {esc(tm['name'])}!</b>\n"
            f"🧢 Captain / VC: choose what to do first ({TOSS_SECS}s).")
    return text, kb([[btn("🏏 Bat first", f"tour:tc:{t['id']}:{m['no']}:bat"),
                      btn("🎯 Bowl first", f"tour:tc:{t['id']}:{m['no']}:bowl")]])


def _call_view(t, m):
    a, b = t["teams"][m["a"]], t["teams"][m["b"]]
    text = (f"🪙 <b>TOSS TIME</b>\n🔴 {esc(a['name'])}  vs  🔵 {esc(b['name'])}\n{B.LINE}\n"
            f"🧢 <b>{esc(a['name'])}</b> Captain / VC: call the toss ({TOSS_SECS}s).")
    return text, kb([[btn("🪙 Heads", f"tour:tk:{t['id']}:{m['no']}:h"),
                      btn("🪙 Tails", f"tour:tk:{t['id']}:{m['no']}:t")]])


async def _do_toss(ctx, t, m):
    """Step 1: Team A's captain / vice captain calls heads or tails (no coin is flipped yet)."""
    try:
        pk = PICK.get((t["id"], m["no"]))
        if not pk:
            return
        pk["stage"] = "toss_call"
        text, markup = _call_view(t, m)
        sent = await B.say_media(ctx, m["venue"], "toss_call", text, markup)  # /addfile toss; plain text if none
        pk.setdefault("msgs", []).append(sent.message_id)
        ctx.job_queue.run_once(_toss_call_timeout, TOSS_SECS, data=(t["id"], m["no"]), name=_tc_job(t["id"], m["no"]))
    except Exception as e:
        print("[tournament] toss failed:", repr(e))
        await _tell(ctx, t, f"⚠️ <b>M{m['no']}</b>: the toss failed ({esc(str(e)[:80])}).")


async def _flip_coin(ctx, t, m, pk, call, auto=False):
    """Step 2: the coin is flipped against the captain's call; whoever is right wins the toss and chooses."""
    try:
        a = t["teams"][m["a"]]
        word = "HEADS" if call == "h" else "TAILS"
        flip = await B.say(ctx, m["venue"], f"🪙 <b>{esc(a['name'])}</b> "
                           f"{'did not call in time, the bot called' if auto else 'called'} <b>{word}</b>.\n"
                           "The coin is in the air…")
        pk.setdefault("msgs", []).append(flip.message_id)
        await asyncio.sleep(2)
        coin = random.choice(("h", "t"))
        pk["toss_winner"] = "a" if coin == call else "b"
        pk["stage"] = "toss_choice"
        wt = "HEADS" if coin == "h" else "TAILS"
        text, markup = _toss_view(t, m, pk)
        sent = await B.say(ctx, m["venue"], f"🪙 It's <b>{wt}</b>!\n" + text, markup)
        pk["msgs"].append(sent.message_id)
        ctx.job_queue.run_once(_toss_timeout, TOSS_SECS, data=(t["id"], m["no"]), name=_tc_job(t["id"], m["no"]))
    except Exception as e:
        print("[tournament] toss failed:", repr(e))
        await _tell(ctx, t, f"⚠️ <b>M{m['no']}</b>: the toss failed ({esc(str(e)[:80])}).")


async def _toss_call_cb(q, ctx, p):
    tid, no, call = p[2], int(p[3]), p[4]
    t = _tour(tid)
    m = _match(t, no) if t else None
    pk = PICK.get((int(tid), no))
    if not t or not m or not pk or m["status"] != "lineup" or pk.get("stage") != "toss_call":
        await q.answer("This toss call is closed.", show_alert=True)
        return
    tm = t["teams"][m["a"]]
    if q.from_user.id not in (tm["cap"], tm["vc"]):
        await q.answer(f"Only {tm['name']}'s captain or vice captain can call the toss.", show_alert=True)
        return
    pk["stage"] = "toss_flip"  # claimed: a second tap (or the timeout) does nothing
    for j in ctx.job_queue.get_jobs_by_name(_tc_job(int(tid), no)):
        j.schedule_removal()
    await q.answer("Called ✅")
    try:
        await q.message.edit_reply_markup(reply_markup=None)
    except TelegramError:
        pass
    await _flip_coin(ctx, t, m, pk, "h" if call == "h" else "t")


async def _toss_call_timeout(ctx):
    tid, no = ctx.job.data
    t = _tour(tid)
    m = _match(t, no) if t else None
    pk = PICK.get((tid, no))
    if not m or not pk or m["status"] != "lineup" or pk.get("stage") != "toss_call":
        return
    pk["stage"] = "toss_flip"
    await _flip_coin(ctx, t, m, pk, random.choice(("h", "t")), auto=True)


async def _finish_toss(ctx, t, m, pk, elect, auto=False):
    w = pk["toss_winner"]
    other = "b" if w == "a" else "a"
    bat_first = w if elect == "bat" else other
    m["toss"] = {"winner": w, "elect": elect, "bat_first": bat_first}
    m["lineup_ts"] = time.time()  # the watchdog counts the XI picking from here
    _save()
    for j in ctx.job_queue.get_jobs_by_name(_tc_job(t["id"], m["no"])):
        j.schedule_removal()
    wn = t["teams"][m[w]]["name"]
    pk["stage"] = "xi"
    await B.say(ctx, m["venue"], f"🪙 <b>{esc(wn)}</b> won the toss and {'was put to' if auto else 'chose to'} "
                f"<b>{'bat' if elect == 'bat' else 'bowl'}</b> first.\n"
                f"🏏 <b>{esc(t['teams'][m[bat_first]]['name'])}</b> will bat first.\n📝 Now the Playing XI selection…")
    await _next_pick(ctx, t, m)


async def _toss_cb(q, ctx, p):
    tid, no, elect = p[2], int(p[3]), p[4]
    t = _tour(tid)
    m = _match(t, no) if t else None
    pk = PICK.get((int(tid), no))
    if not t or not m or not pk or m["status"] != "lineup" or pk.get("stage") != "toss_choice":
        await q.answer("This toss is closed.", show_alert=True)
        return
    tm = t["teams"][m[pk["toss_winner"]]]
    if q.from_user.id not in (tm["cap"], tm["vc"]):
        await q.answer("Only the toss winner's captain or vice captain can choose.", show_alert=True)
        return
    pk["stage"] = "toss_done"  # claimed: a second tap (or the timeout) does nothing
    await q.answer("Done ✅")
    try:
        await q.message.edit_reply_markup(reply_markup=None)
    except TelegramError:
        pass
    await _finish_toss(ctx, t, m, pk, "bat" if elect == "bat" else "bowl")


async def _toss_timeout(ctx):
    tid, no = ctx.job.data
    t = _tour(tid)
    m = _match(t, no) if t else None
    pk = PICK.get((tid, no))
    if not m or not pk or m["status"] != "lineup" or pk.get("stage") != "toss_choice":
        return
    await _finish_toss(ctx, t, m, pk, random.choice(("bat", "bowl")), auto=True)


async def _next_pick(ctx, t, m):
    """Opens the picker of the first team that hasn't locked its XI; starts the match when both have."""
    tid, no = t["id"], m["no"]
    pk = PICK.get((tid, no))
    if not pk:
        return
    side = next((x for x in ("a", "b") if not pk["done"][x]), None)
    if side is None:
        if not pk.get("starting"):  # both XIs are locked: start in the background, the picker callback returns at once
            pk["starting"] = True
            _spawn(_engine_task(ctx, t, m))
        return
    pk["turn"] = side
    text, markup = _xi_view(t, m, side)
    sent = await B.say(ctx, m["venue"], text, markup)
    pk.setdefault("msgs", []).append(sent.message_id)
    ctx.job_queue.run_once(_xi_timeout, m["cfg"]["pick_secs"], data=(tid, no, side), name=_pick_job(tid, no, side))


def _xi_view(t, m, side):
    pk = PICK[(t["id"], m["no"])]
    tm = t["teams"][m[side]]
    need, sel = pk["need"][side], pk["sel"][side]
    cap_i = _cap_idx(tm)
    rows = []
    for i, pl in enumerate(tm["players"]):  # one player per row
        tag = "🧢 " if i == cap_i else ""
        if pl.get("ghost") or pl["uid"] < 0:
            tag += "👻 "  # selectable, but not yet linked to a Telegram account
        rows.append([btn(("✅ " if i in sel else "⬜ ") + tag + pl["name"][:30], f"tour:xi:{t['id']}:{m['no']}:{side}:{i}")])
    rows.append([btn(f"✔️ Confirm XI ({len(sel)}/{need})", f"tour:xo:{t['id']}:{m['no']}:{side}")])
    cap = next((p["name"] for p in tm["players"] if p["uid"] == tm["cap"]), None)
    vc = next((p["name"] for p in tm["players"] if p["uid"] == tm["vc"]), None)
    mins, secs = divmod(m["cfg"]["pick_secs"], 60)
    text = (f"{'🔴' if side == 'a' else '🔵'} <b>{esc(tm['name'])}</b> — pick <b>{need}</b> players "
            f"({len(sel)}/{need})\n" + (f"🧢 {esc(cap)} (must play)" if cap else "")
            + (f"  ·  🏅 VC {esc(vc)}" if vc else "")
            + f"\n⏳ {mins} min{f' {secs}s' if secs else ''} to confirm")
    if any(pl.get("ghost") or pl["uid"] < 0 for pl in tm["players"]):
        text += "\n👻 = selectable player not yet linked to a Telegram account"
    return text, kb(rows)


def _may_pick(t, tm, uid):
    return uid in (tm["cap"], tm["vc"]) or _is_host(t, uid)


async def _xi_cb(q, ctx, p):
    act, tid, no, side = p[1], p[2], int(p[3]), p[4]
    t = _tour(tid)
    m = _match(t, no) if t else None
    pk = PICK.get((int(tid), no))
    if not t or not m or not pk or m["status"] != "lineup":
        await q.answer("This lineup is closed.", show_alert=True)
        return
    tm = t["teams"][m[side]]
    if not _may_pick(t, tm, q.from_user.id):
        await q.answer("Only the captain or vice captain can pick the XI.", show_alert=True)
        return
    if pk["done"][side]:
        await q.answer("This XI is already locked.", show_alert=True)
        return
    if pk.get("turn") != side:
        await q.answer("The other team is picking first. Wait for your turn.", show_alert=True)
        return
    sel, need = pk["sel"][side], pk["need"][side]
    if act == "xi":
        i = int(p[5])
        if i == _cap_idx(tm):
            await q.answer("The captain must play 🧢", show_alert=True)
            return
        if i in sel:
            sel.remove(i)
        elif len(sel) >= need:
            await q.answer(f"Already {need} selected — untick someone first.", show_alert=True)
            return
        else:
            sel.append(i)
        await q.answer()
        await B.edit_any(q.message, *_xi_view(t, m, side))
        return
    if len(sel) != need:
        await q.answer(f"Select exactly {need} players ({len(sel)} so far).", show_alert=True)
        return
    await q.answer("XI locked ✅")
    pk["done"][side] = True
    for j in ctx.job_queue.get_jobs_by_name(_pick_job(int(tid), no, side)):
        j.schedule_removal()
    await B.edit_any(q.message, f"🔒 <b>{esc(tm['name'])}</b> — Playing XI submitted.\nWaiting for both teams to lock their squads…")
    await _next_pick(ctx, t, m)


def _xi_locked(tm, sel):
    names = [f"{n}. {esc(tm['players'][i]['name'])}" + (" 🧢" if tm['players'][i]['uid'] == tm.get('cap') else "")
             for n, i in enumerate(sorted(sel), 1)]
    return f"✅ <b>{esc(tm['name'])}</b> — Playing XI locked\n" + "\n".join(names)


async def _xi_timeout(ctx):
    tid, no, side = ctx.job.data
    t = _tour(tid)
    m = _match(t, no) if t else None
    pk = PICK.get((tid, no))
    if not m or not pk or m["status"] != "lineup" or pk["done"][side] or pk.get("turn") != side:
        return
    await _forfeit(ctx, t, m, side)


def _award_res(t, m, winner, text):
    cfg = m.get("cfg") or t["rules"]
    blank = {"score": 0, "wkts": 0, "balls": 0, "faced": 0, "n": 0}
    m["res"], m["card"], m["status"] = ({"winner": winner, "overs": cfg["overs"], "walkover": True, "text": text,
                                         "a": dict(blank), "b": dict(blank)}, None, "done")
    m.pop("rem", None)
    m.pop("late", None)
    m.pop("short", None)


def _after_text(t, m):
    """Group table / stage-complete notes that follow a decided match."""
    stage, text = m.get("stage", "group"), ""
    if stage == "group":
        text += f"📊 <b>GROUP {m['group']}</b>\n" + table_text(t, "group", only=m["group"])
    elif stage == "super":
        text += table_text(t, "super", only=str(m.get("group", "S")))
    if stage == "group" and _group_stage_over(t):
        text += (f"\n{B.LINE}\n🏆 <b>Group stage complete!</b>\n" + table_all(t) +
                 f"\n👑 {B.link(t['host_id'], t['host_name'])}: send <b>/endgroupstage</b> to choose who qualifies.")
    elif stage == "super" and all(x["status"] == "done" for x in t["matches"] if x.get("stage") == "super"):
        text += _super_done_text(t)
    return text


async def _award(ctx, t, m, winner, res_text, why, chats):
    """Gives a match to one team without it being played (walkover / free win) and announces it."""
    _clear_pick(ctx, t, m)
    for sd in ("a", "b"):
        for j in ctx.job_queue.get_jobs_by_name(_pick_job(t["id"], m["no"], sd)):
            j.schedule_removal()
    _award_res(t, m, winner, res_text)
    _save()
    text = (head(f"🏁 MATCH {m['no']} RESULT") + quote(why) + f"\n🏆 <b>{esc(res_text)}</b>\n{B.LINE}\n" + _after_text(t, m))
    for chat in dict.fromkeys(chats):
        try:
            await B.say_long(ctx, chat, text)
        except TelegramError:
            pass
    await _settle_bets(ctx, t, m)
    if m.get("stage") == "playoff":
        await _progress_playoffs(ctx, t, m)


def _clear_pick(ctx, t, m):
    """Cancel the presence check / toss / Playing-XI picker of a match that is being decided without being played."""
    PICK.pop((t["id"], m["no"]), None)
    for name in (_pc_job(t["id"], m["no"]), _tc_job(t["id"], m["no"])):
        for j in ctx.job_queue.get_jobs_by_name(name):
            j.schedule_removal()
    for sd in ("a", "b"):
        for j in ctx.job_queue.get_jobs_by_name(_pick_job(t["id"], m["no"], sd)):
            j.schedule_removal()


async def _stop_live(ctx, t, m, winner_side):
    """Stop a live engine match. Legacy unspent stakes are refunded by cleanup_team."""
    g = B.tgames.get(m.get("venue"))
    if not g or g.tour != (t["id"], m["no"]):
        return ""
    B.cleanup_team(ctx, g)
    return ""


async def _forfeit(ctx, t, m, side):
    """A team didn't lock its XI in time: the other team wins by walkover."""
    loser, winner = m[side], m["b" if side == "a" else "a"]
    ln, wn = _tname(t, loser), _tname(t, winner)
    await _award(ctx, t, m, winner, f"{wn} won by walkover ({ln} didn't submit their Playing XI)",
                 f"⏱ <b>{esc(ln)}</b> didn't confirm their Playing XI in time.", [m["venue"], t["home"]])


async def _engine_task(ctx, t, m):
    try:
        await _start_engine(ctx, t, m)
    except Exception as e:
        print("[tournament] could not start the engine:", e)
        B.tgames.pop(m.get("venue"), None)
        PICK.pop((t["id"], m["no"]), None)
        m["status"], m["ts"] = "pending", None
        _save()
        await _tell(ctx, t, f"⚠️ <b>M{m['no']}</b> failed to start ({esc(str(e)[:80])}). "
                    "Set a new date & time in /hpanel to replay it.")


async def _start_engine(ctx, t, m):
    tid, no = t["id"], m["no"]
    for sd in ("a", "b"):
        for j in ctx.job_queue.get_jobs_by_name(_pick_job(tid, no, sd)):
            j.schedule_removal()
    pk = PICK.pop((tid, no), None)
    if not pk:
        return
    cfg, chat = m.get("cfg") or t["rules"], m["venue"]
    for key in ("a", "b"):  # a player may have started the bot while the XI was being picked
        _link_ghosts(t["teams"][m[key]])
    # One premium Playing-XI lock announcement, only after BOTH teams have locked.
    a_team, b_team = t["teams"][m["a"]], t["teams"][m["b"]]
    def _locked_list(tm, side):
        selected = [tm["players"][i] for i in sorted(pk["sel"][side])]
        lines = [f"{i}. {esc(pl['name'])}" + (" 🧢" if pl["uid"] == tm.get("cap") else "")
                 for i, pl in enumerate(selected, 1)]
        return f"<b>{esc(tm['name'])} ({len(selected)})</b>\n" + "\n".join(lines)
    for mid in pk.get("msgs", []):  # the pick prompts / "XI submitted" notes are done
        try:
            await ctx.bot.delete_message(chat, mid)
        except Exception:
            pass
    locked_text = (head(f"🔒 {fancy('BOTH TEAMS PLAYING XI LOCKED')}") +
                   f"🏏 <b>MATCH {no} · {mtitle(m)}</b>\n{B.LINE}\n" +
                   f"🔴 { _locked_list(a_team, 'a') }\n\n🔵 { _locked_list(b_team, 'b') }\n{B.LINE}\n")
    try:
        title = (await ctx.bot.get_chat(chat)).title or ""
    except TelegramError:
        title = _vtitle(t, chat)
    g = B.TeamGame(chat_id=chat, host_id=t["host_id"], host_name=t["host_name"],
                   spam_free=cfg["spam_free"], chat_title=title, state="overs")
    g.test = bool(cfg.get("test"))
    g.overs, g.tour = (0 if g.test else cfg["overs"]), (tid, no)
    g.bowl_rules = {"max": int(cfg.get("max_bowl", 0) or 0), "full": int(cfg.get("max_full", 0) or 0)}
    try:  # Impact / Rebat rules of this match, for the game engine to enforce
        g.impact_rules = {"impact": bool(cfg.get("impact")), "who": cfg.get("impact_who", "any"),
                          "max": int(cfg.get("impact_max", 1)), "rebat": bool(cfg.get("rebat")),
                          "rebat_who": "out", "either_or": bool(cfg.get("either_or"))}
    except AttributeError:
        pass
    clash = []
    for side, key in (("A", "a"), ("B", "b")):
        tm = t["teams"][m[key]]
        xi = [tm["players"][i] for i in sorted(pk["sel"][key])]
        for pl in xi:
            g.players[pl["uid"]] = B.Player(pl["uid"], pl["name"], batted=False,
                                            dm_ok=pl["uid"] in B.known_users)  # already pressed Start before
            if pl["uid"] > 0:
                # user_game maps uid -> SET of chat ids (bot.py: ug_add / ug_chats), never a bare chat id
                if any(c != chat and (c in B.tgames or c in B.games) for c in B.ug_chats(pl["uid"])):
                    clash.append(pl["name"])  # already playing in another live match
                B.ug_add(pl["uid"], chat)
        g.teams[side] = [pl["uid"] for pl in xi]
        uids = g.teams[side]
        real = [u for u in uids if u > 0] or uids  # the captain must be a real Telegram user
        g.captains[side] = next((c for c in (tm["cap"], tm["vc"]) if c in real), real[0])
        vc = tm.get("vc")
        if vc and vc in uids and vc != g.captains[side]:
            g.vcs[side] = vc  # the vice-captain may also pick batter/bowler and use /impact, /rebat
    tz = m.get("toss")  # toss done before the XI picker: begin_toss uses it and skips a second toss
    if tz:
        g.toss_preset = {"winner": tz["winner"].upper(), "elect": tz["elect"],
                         "bat_first": tz["bat_first"].upper()}
    B.tgames[chat] = g
    m["status"] = "live"
    _save()
    B.persist_live_team_matches()
    players = list(g.players.items())

    async def _dm(uid, p):
        if uid < 0:
            return False
        if p.dm_ok:  # already started the bot: no need to DM again, never ask them to Start twice
            return True
        try:
            return bool(await B.dm_ready(ctx, uid, f"🏆 You're in the Playing XI · {t['name']} · Match {no}"))
        except Exception:
            return False
    for i in range(0, len(players), 12):  # all players are checked at the same time, not one by one
        part = players[i:i + 12]
        res = await asyncio.gather(*(_dm(uid, p) for uid, p in part))
        for (uid, p), ok in zip(part, res):
            p.dm_ok = ok
    failed = [p for _u, p in players if not p.dm_ok]
    a, b = t["teams"][m["a"]], t["teams"][m["b"]]
    await _banner(ctx, chat, "tour_start", f"🏟 <b>{fancy('MATCH ' + str(no))}</b> · {esc(t['teams'][m['a']]['name'])} 🆚 {esc(t['teams'][m['b']]['name'])}")
    text = (locked_text + f"🔴 Team A = <b>{esc(a['name'])}</b>  ·  🔵 Team B = <b>{esc(b['name'])}</b>\n"
            + ("🏏 TEST MATCH · 2 innings a side · no over limit" if g.test else f"🎯 {g.overs} over(s) a side"))
    markup = None
    if clash:
        text += ("\n⚠️ Also playing in another live match right now (their DM can serve only one): "
                 + ", ".join(esc(n) for n in clash))
    ghosts = [p for p in g.players.values() if p.uid < 0]
    if ghosts:
        text += ("\n👻 Not linked to a Telegram account yet (they must open the bot and press Start, "
                 "then the host re-adds them with /addsquad): " + ", ".join(esc(p.name) for p in ghosts))
    failed = [p for p in failed if p.uid > 0]
    if failed:
        text += "\n⚠️ These players must press <b>Start</b> in my DM to bowl: " + ", ".join(B.nm(p) for p in failed)
        markup = B.start_dm_kb(ctx)
    await B.say(ctx, chat, text, markup)
    if chat != t["home"]:
        await B.say(ctx, t["home"], f"▶️ <b>M{no}</b> {esc(a['name'])} vs {esc(b['name'])} has started in "
                    f"<b>{esc(title or _vtitle(t, chat))}</b>.")
    await B.begin_toss(ctx, g)


# ------------------------------------------------------------------ team codes, lookups, permissions
SQUAD_MAX = 25


def _smax(t):
    """Squad limit of this tournament (Rules -> Squad limit); 25 unless the host changed it."""
    try:
        return int(t["rules"].get("squad_max") or SQUAD_MAX)
    except (TypeError, ValueError):
        return SQUAD_MAX
MEDALS = ["🥇", "🥈", "🥉", "4️⃣", "5️⃣"]


def _code_for(t, name):
    """Soul Strikers -> SS, Shadow Strikers -> SS2, a third one -> SS3 ...; a one-word name uses its first 3 letters."""
    words = re.findall(r"\w+", name)
    if len(words) > 1:
        base = "".join(w[0] for w in words)[:4].upper()
    elif words:
        base = words[0][:3].upper()
    else:
        base = "T"
    used = {(x.get("code") or "").lower() for x in t["teams"].values()}
    code, n = base, 1  # first team keeps the plain code (PR); the next ones get PR2, PR3, ...
    while code.lower() in used:
        n += 1
        code = f"{base}{n}"
    return code


def _find_team(t, text):
    s = " ".join(text.split()).lower()
    if not s:
        return None
    for tm in t["teams"].values():
        if (tm.get("code") or "").lower() == s:
            return tm
    for tm in t["teams"].values():
        if tm["name"].lower() == s:
            return tm
    return None


def _split_team(t, args):
    """['Soul', 'Strikers', '@bob'] -> (team, ['@bob']); the longest leading words that name a team win."""
    for i in range(len(args), 0, -1):
        tm = _find_team(t, " ".join(args[:i]))
        if tm:
            return tm, list(args[i:])
    return None, list(args)


def _is_sudo(uid):
    if uid in B.OWNER_IDS:
        return True
    try:
        am = getattr(B, "auction_mode", None)
        return bool(am and am.is_sudo(uid))
    except Exception:
        return False


def _can_edit(t, uid):
    """Host, sudo user or owner (the owner can do everything)."""
    return _is_host(t, uid) or _is_sudo(uid)


async def tourhost_cmd(update, ctx):
    """/tourhost [Tour_Code] [@Username]  - or reply to the person's message with /tourhost [Tour_Code].
    Adds another host to the tournament; a co-host can use every host command (/hpanel and the rest)."""
    msg, user = update.message, update.effective_user
    usage = ("Usage: <code>/tourhost [Tour_Code] @username</code>\n"
             "Or reply to the person's message with <code>/tourhost [Tour_Code]</code>.")
    args = list(ctx.args)
    t = None
    if args and args[0].isdigit() and len(args[0]) < 6:      # the tournament's code is its number
        t = _tour(int(args[0]))
        args = args[1:]
        if not t:
            await _reply(msg, f"There's no tournament with the code <b>{esc(ctx.args[0])}</b>.")
            return
    else:
        t = _host_tour(update)
        if not t:
            await _reply(msg, "Tell me which tournament: use its code.\n" + usage)
            return
    if not _can_edit(t, user.id):
        await msg.reply_text("Only the tournament's host can add another host.")
        return
    found, errs = await _players_from(ctx, msg, args)
    if errs:
        await _reply(msg, "\n".join(errs))
        return
    if not found:
        await _reply(msg, usage)
        return
    uid, name = found[0]
    if _is_host(t, uid) and uid not in B.OWNER_IDS:
        await msg.reply_text(f"{name} is already a host of {t['name']}.")
        return
    t.setdefault("cohosts", []).append(uid)
    t.setdefault("cohost_names", {})[str(uid)] = name
    _save()
    await B.say(ctx, msg.chat_id, head(f"👑 NEW TOURNAMENT HOST") +
                f"🏆 <b>{esc(t['name'])}</b> (code <code>{t['id']}</code>)\n"
                f"👤 {B.link(uid, name)} is now a host and can use every host command, including /hpanel.\n"
                f"➕ Added by {B.link(user.id, user.full_name)}")


def _is_lead(tm, uid):
    return uid in (tm.get("cap"), tm.get("vc"))


def _in_group(update):
    return update.effective_chat.type in ("group", "supergroup")


def _venue_only(fn):
    async def run(update, ctx):
        team_gc = (fn in (schedule_cmd, orangecap_cmd, purplecap_cmd, mvprace_cmd)
                   and _linked(update.effective_chat.id))
        if _in_group(update) and not _here(update) and not team_gc:
            if update.effective_message:
                await update.effective_message.reply_text("🏟 This command works only in a tournament's venue group.")
            return
        return await fn(update, ctx)
    return run


def _here(update):
    """Tournaments that use this chat as a venue: running ones first, newest first."""
    chat = update.effective_chat.id
    return sorted((t for t in DB["items"].values() if not t.get("dummy")
                   and any(v["id"] == chat for v in t["venues"])),
                  key=lambda t: (t.get("phase") == "done", -t["id"]))


def _candidates(update):
    uid, here = update.effective_user.id, _here(update)
    if _in_group(update):
        return here  # never reach into another venue's tournament
    seen = {t["id"] for t in here}
    mine = [t for t in DB["items"].values() if t["id"] not in seen and not t.get("dummy") and _can_edit(t, uid)]
    seen |= {t["id"] for t in mine}
    return here + mine + [t for t in DB["items"].values() if t["id"] not in seen and not t.get("dummy")]


def _locate(update, args):
    """-> (tournament, team, remaining args, error)."""
    if not args:
        return None, None, [], "Tell me which team: use its name or code."
    cands = _candidates(update)
    if not cands:
        return None, None, [], "There is no tournament yet."
    for t in cands:
        tm, rest = _split_team(t, args)
        if tm:
            return t, tm, rest, None
    return None, None, [], "I couldn't find that team. Use its exact name or code."


def _read_tour(update):
    here = _here(update)
    if here or _in_group(update):
        return here[0] if here else None
    allt = list(DB["items"].values())
    if len(allt) == 1:
        return allt[0]
    mine = [t for t in allt if _is_host(t, update.effective_user.id)]
    return mine[0] if len(mine) == 1 else None


def _running_tour(update):
    """Like _read_tour, but a tournament that has finished (or was ended) no longer counts: None."""
    t = _read_tour(update)
    if t and t.get("phase") != "done":
        return t
    return next((x for x in _here(update) if x.get("phase") != "done"), None)


NO_TOUR = "🏁 No tournament is running right now."


def _host_tour(update):
    """The tournament the sender hosts (the one of this group if there are several)."""
    uid = update.effective_user.id
    mine = [t for t in DB["items"].values() if _is_host(t, uid)]
    here = [t for t in _here(update) if t in mine]
    return (here or mine or [None])[0] if (len(here) == 1 or len(mine) == 1) else None


def _team_busy(t, tid):
    return any(m["status"] in ("lineup", "live") and tid in (m["a"], m["b"]) for m in t["matches"])


def _team_of_uid(t, uid):
    return next((tm for tm in t["teams"].values() if any(p["uid"] == uid for p in tm["players"])), None)


def _short_team(t, m):
    for key in ("a", "b"):
        tm = t["teams"][m[key]]
        if len(tm["players"]) < B.MIN_TEAM:
            return tm["name"]
    return None


def _pname(tm, uid):
    return next((p["name"] for p in tm["players"] if p["uid"] == uid), None)


def _pool_find(pool, key):
    """A player in `pool` (a squad) that a username points at: stored name 'Name' / '@name',
    or an id the bot knows under that @username. `key` has no @ and is lower-case."""
    key = key.strip().lstrip("@").lower()
    if not key or not pool:
        return None
    hit = B.known_unames.get(key)
    if hit:
        pl = next((p for p in pool if p["uid"] == hit[0]), None)
        if pl:
            return pl
    return next((p for p in pool if str(p["name"]).strip().lstrip("@").lower() == key), None)


async def _players_from(ctx, msg, rest, pool=None, ghost=False):
    """Who the command points at: reply > tapped mentions > @username / numeric id > exact name.
    ghost=True: a @username / name the bot has never seen is still accepted (as a placeholder player that is
    linked to the real account automatically once the bot sees them) instead of being refused."""
    found, errs, seen, names = [], [], set(), []

    def add(uid, name):
        if uid not in seen:
            seen.add(uid)
            found.append((uid, name))

    rep = msg.reply_to_message
    if rep and rep.from_user and not rep.from_user.is_bot:
        add(rep.from_user.id, rep.from_user.full_name)
    for e in msg.entities or []:
        if e.type == "text_mention" and e.user:
            add(e.user.id, e.user.full_name)
    for tok in rest:
        if tok.startswith("@"):
            hit = B.known_unames.get(tok[1:].lower())
            pl = _pool_find(pool, tok[1:])
            if pl:
                add(pl["uid"], pl["name"])
            elif hit:
                add(hit[0], hit[1])
            elif ghost and _ghost(tok):
                gp = _ghost(tok)
                add(gp["uid"], gp["name"])
            else:
                errs.append(f"{esc(tok)} hasn't messaged the bot yet. Reply to their message instead.")
        elif tok.isdigit() and len(tok) >= 6:
            uid = int(tok)
            pl = next((p for p in (pool or []) if p["uid"] == uid), None)
            try:
                nm_ = pl["name"] if pl else ((await ctx.bot.get_chat(uid)).full_name or f"Player {uid}")
            except TelegramError:
                nm_ = f"Player {uid}"
            add(uid, nm_)
        else:
            names.append(tok)
    if names and not found:
        text = " ".join(names).lower()
        hits = [(p["uid"], p["name"]) for p in (pool or []) if p["name"].lower() == text]
        if not hits and len(names) == 1:  # a bare username without the @
            pl = _pool_find(pool, names[0])
            if pl:
                hits = [(pl["uid"], pl["name"])]
        if not hits and len(names) == 1 and B.known_unames.get(names[0].lower()):  # username without the @
            hits = [tuple(B.known_unames[names[0].lower()][:2])]
        if not hits:
            hits = list({v[0]: v for v in B.known_unames.values() if v[1].lower() == text}.values())
        if len(hits) == 1:
            add(*hits[0])
        elif hits:
            errs.append(f"More than one player is called {esc(' '.join(names))}. Use @username or reply.")
        elif ghost and _ghost(" ".join(names)):
            gp = _ghost(" ".join(names))
            add(gp["uid"], gp["name"])
        else:
            errs.append(f"I don't know a player called {esc(' '.join(names))}. Use @username or reply.")
    return found, errs


def _lk(uid, name):
    """Tappable name for a real player; plain bold name for a placeholder (negative id) player."""
    return B.link(uid, name) if uid > 0 else f"<b>{esc(name)}</b>"


async def _reply(msg, text):
    await msg.reply_text(text, parse_mode=B.HTML)


async def _reply_kb(msg, text, markup):
    """One message that carries both the warning and its Yes/No buttons."""
    await msg.reply_text(text, parse_mode=B.HTML, reply_markup=markup)


async def _drop(msg):
    """Delete a confirmation message once it has been answered (the result is posted separately)."""
    try:
        await msg.delete()
    except Exception:
        pass


# ------------------------------------------------------------------ /addteam /addcap /addvc /squadcap /squadvc
async def addteam_cmd(update, ctx):
    msg, user = update.message, update.effective_user
    name = " ".join(ctx.args).strip()[:30]
    if not name:
        await _reply(msg, "Usage: <code>/addteam [Team Name]</code>")
        return
    cands = [t for t in _candidates(update) if t.get("phase") == "setup" and _can_edit(t, user.id)]
    if not cands:
        await msg.reply_text("There's no tournament of yours that is still collecting teams.")
        return
    t = cands[0]
    if any(x["name"].lower() == name.lower() for x in t["teams"].values()):
        await msg.reply_text("A team with that name already exists.")
        return
    tid = str(max((int(x) for x in t["teams"]), default=0) + 1)
    code = _code_for(t, name)
    t["teams"][tid] = {"id": tid, "name": name, "code": code, "cap": None, "vc": None,
                       "players": [], "group": ""}
    _save()
    await _reply(msg, f"✅ <b>{esc(name)}</b> added · code <code>{esc(code)}</code> · "
                      f"{len(t['teams'])}/{t['n']} teams\n"
                      f"Next: <code>/addcap {esc(code)}</code> (reply to the captain), "
                      f"<code>/addvc {esc(code)}</code>, <code>/addsquad {esc(code)} @player</code>")
    if len(t["teams"]) >= t["n"]:
        _build_fixtures(t)
        _save()
        await _announce(ctx, t)


async def _role_cmd(update, ctx, role, mode):
    """role: cap | vc.  mode: add (host/sudo/owner) | change (also the team's captain)."""
    msg, user = update.message, update.effective_user
    cmd = {"cap": "captain", "vc": "vice-captain"}[role]
    name_cmd = ("/addcap" if role == "cap" else "/addvc") if mode == "add" else \
               ("/squadcap" if role == "cap" else "/squadvc")
    usage = (f"Usage: <code>{name_cmd} [Team Name or Code] @username</code>\n"
             f"Or reply to the player's message: <code>{name_cmd} [Team Name or Code]</code>")
    t, tm, rest, err = _locate(update, ctx.args)
    if err:
        await _reply(msg, err + "\n\n" + usage)
        return
    can_edit = _can_edit(t, user.id)
    if not (can_edit or (mode == "change" and user.id == tm.get("cap"))):
        await msg.reply_text("Only the tournament host, a sudo user or the owner"
                             + (" or this team's captain" if mode == "change" else "")
                             + f" can change the {cmd}.")
        return
    players, errs = await _players_from(ctx, msg, rest, tm["players"], ghost=True)
    if not players:
        await _reply(msg, "\n".join(errs + [usage]))
        return
    uid, name = players[0]
    added = ""
    if not any(p["uid"] == uid for p in tm["players"]):
        if not can_edit:
            await msg.reply_text("That player must be in the squad first (the host can add them).")
            return
        if _team_busy(t, tm["id"]):
            await msg.reply_text("This team is in a match right now. Try again when it ends.")
            return
        e = _squad_add(t, tm, uid, name)
        if e:
            await _reply(msg, "❌ " + e)
            return
        added = " (added to the squad)"
    name = _pname(tm, uid) or name
    other = "vc" if role == "cap" else "cap"
    if tm.get(role) == uid:
        await msg.reply_text(f"{name} is already the {cmd} of {tm['name']}.")
        return
    if role == "vc" and tm.get("cap") == uid:
        await msg.reply_text(f"{name} is the captain. Make someone else captain first with /squadcap.")
        return
    swapped = ""
    if role == "cap" and tm.get(other) == uid:  # the vice-captain becomes captain: the old captain takes the VC seat
        tm["vc"] = tm.get("cap")
        swapped = f"\n🎖 {esc(_pname(tm, tm['vc']) or '—')} is now the vice-captain."
    tm[role] = uid
    busy = _team_busy(t, tm["id"])
    if not busy:  # re-sorting the squad while the XI picker is open would shift the picked players
        _order_squad(tm)
    name = _pname(tm, uid) or name
    _save()
    live = " For the match in progress use /changecap." if busy else ""
    await _reply(msg, f"{'🎖' if role == 'cap' else '🎗'} <b>{cmd.upper()}</b> · {esc(tm['name'])} "
                      f"<code>{esc(tm['code'])}</code>\n{_lk(uid, name)}{added}{swapped}{live}")


async def addcap_cmd(update, ctx):
    await _role_cmd(update, ctx, "cap", "add")


async def addvc_cmd(update, ctx):
    await _role_cmd(update, ctx, "vc", "add")


async def squadcap_cmd(update, ctx):
    await _role_cmd(update, ctx, "cap", "change")


async def squadvc_cmd(update, ctx):
    await _role_cmd(update, ctx, "vc", "change")


class _TourGame(filters.MessageFilter):
    """True while a tournament match is being played in this chat."""

    def filter(self, message):
        g = B.tgames.get(message.chat_id)
        return bool(g and g.tour)


async def changecap_live(update, ctx):
    """/changecap [A|B or Team] @user  (or reply) - swaps the captain for the match in progress."""
    chat, user, msg = update.effective_chat, update.effective_user, update.message
    g = B.tgames.get(chat.id)
    t = _tour(g.tour[0]) if g and g.tour else None
    m = _match(t, g.tour[1]) if t else None
    if not m:
        await msg.reply_text("This tournament match no longer exists.")
        return
    usage = ("Usage: <code>/changecap [A or B or Team Name] @username</code>\n"
             "Or reply to the player's message: <code>/changecap A</code>\n"
             "The new captain must be in the Playing XI.")
    args, side, rest = list(ctx.args), None, []
    if args and args[0].upper() in ("A", "B"):
        side, rest = args[0].upper(), args[1:]
    else:
        tm, rest = _split_team(t, args)
        if tm and tm["id"] in (m["a"], m["b"]):
            side = "A" if tm["id"] == m["a"] else "B"
    if not side:
        await _reply(msg, usage)
        return
    if not (_can_edit(t, user.id) or user.id == g.host_id or user.id == g.captains.get(side)):
        await msg.reply_text("Only the tournament host, the owner or that team's captain can change the captain.")
        return
    players, errs = await _players_from(ctx, msg, rest)
    if not players:
        await _reply(msg, "\n".join(errs + [usage]))
        return
    uid, _ = players[0]
    tm = t["teams"][m["a" if side == "A" else "b"]]
    if uid not in g.teams[side]:
        await msg.reply_text(f"That player isn't in {tm['name']}'s Playing XI.")
        return
    old = g.captains.get(side)
    if old == uid:
        await msg.reply_text("They are already the captain.")
        return
    g.captains[side] = uid
    was = f"{B.nm(g.players[old])} → " if old in g.players else ""
    await B.say(ctx, chat.id, f"🎖 <b>CAPTAIN CHANGED</b> · {esc(tm['name'])}\n{was}{B.nm(g.players[uid])}")


# ------------------------------------------------------------------ /addsquad /removesquad
def _link_ghosts(tm):
    """Links saved players that had a fake (negative) id to their real Telegram id, once the bot has
    seen them. Never reorders the squad, so it is safe while a Playing-XI pick is open."""
    for p in tm["players"]:
        if p.get("ghost") or p["uid"] < 0:
            hit = B.known_unames.get(str(p["name"]).lstrip("@").lower())
            if hit:
                for k in ("cap", "vc"):
                    if tm.get(k) == p["uid"]:
                        tm[k] = hit[0]
                p["uid"], p["name"] = hit[0], hit[1]
                p.pop("ghost", None)


def _order_squad(tm):
    """Captain 1st, vice-captain 2nd, everyone else keeps their order.
    Also swaps a placeholder name (e.g. @Usernamenotfound2456, Player 123) for the real
    @username once the bot has seen that person."""
    _link_ghosts(tm)
    for p in tm["players"]:
        nm = str(p["name"]).lstrip("@").lower()
        if nm.startswith("usernamenotfound") or nm.startswith("player "):
            for un, v in B.known_unames.items():
                if v[0] == p["uid"]:
                    p["name"] = "@" + un
                    break
    cap, vc = tm.get("cap"), tm.get("vc")
    tm["players"].sort(key=lambda p: 0 if p["uid"] == cap else (1 if p["uid"] == vc else 2))


def _squad_add(t, tm, uid, name):
    # Squad uniqueness is scoped to THIS tournament only. A player may represent
    # another team in a different tournament, but only one team in this t.
    if any(p["uid"] == uid for p in tm["players"]):
        return f"{esc(name)} is already in {esc(tm['name'])}."
    other = next((team for team in t["teams"].values()
                  if team["id"] != tm["id"]
                  and any(p["uid"] == uid for p in team["players"])), None)
    if other:
        return f"{esc(name)} is already in {esc(other['name'])} in this tournament."
    if len(tm["players"]) >= _smax(t):
        return f"{esc(tm['name'])} already has {_smax(t)} players (the squad limit)."
    tm["players"].append({"uid": uid, "name": name})
    return None


async def addsquad_cmd(update, ctx):
    msg, user = update.message, update.effective_user
    usage = ("Usage: <code>/addsquad [Team Name or Code] @player</code>\n"
             "Or reply to the player's message: <code>/addsquad SS</code>")
    t, tm, rest, err = _locate(update, ctx.args)
    if err:
        await _reply(msg, err + "\n\n" + usage)
        return
    if not (_can_edit(t, user.id) or _is_lead(tm, user.id)):
        await msg.reply_text("Only the host, a sudo user, the owner or this team's captain / "
                             "vice-captain can add players.")
        return
    if _team_busy(t, tm["id"]):
        await msg.reply_text("This team is in a match right now. Squad changes wait until it ends.")
        return
    players, errs = await _players_from(ctx, msg, rest, ghost=True)
    if not players and not errs:
        await _reply(msg, usage)
        return
    out = [f"❌ {e}" for e in errs]
    for uid, name in players:
        e = _squad_add(t, tm, uid, name)
        out.append(f"❌ {e}" if e else f"✅ {_lk(uid, name)} added" + (" (hasn't started the bot yet - that is fine)" if uid < 0 else ""))
    _save()
    await _reply(msg, "\n".join(out) + f"\n\n👥 {esc(tm['name'])} <code>{esc(tm['code'])}</code> · "
                                       f"{len(tm['players'])} players")


async def removesquad_cmd(update, ctx):
    msg, user = update.message, update.effective_user
    usage = ("Usage: <code>/rmsquad [Team Name or Code] @username</code>, a user id, or the player's number "
             "in the squad (as /squad shows it): <code>/rmsquad DSG 10</code>\n"
             "Or reply to the player's message: <code>/rmsquad DSG</code>")
    t, tm, rest, err = _locate(update, ctx.args)
    if err:
        await _reply(msg, err + "\n\n" + usage)
        return
    if not _can_edit(t, user.id):
        await msg.reply_text("Only the tournament host, a sudo user or the owner can remove players.")
        return
    if _team_busy(t, tm["id"]):
        await msg.reply_text("This team is in a match right now. Squad changes wait until it ends.")
        return
    _auto_sync(t)
    _order_squad(tm)  # the same order /squad shows: captain, vice-captain, the rest
    positions = [x for x in rest if x.isdigit() and len(x) <= 3]  # 6+ digits stay a Telegram user id
    rest = [x for x in rest if x not in positions]
    players, errs = await _players_from(ctx, msg, rest, tm["players"])
    snap = list(tm["players"])  # every number refers to the squad as it is now, before anything is removed
    for x in positions:
        n = int(x)
        if 1 <= n <= len(snap):
            if snap[n - 1]["uid"] not in [u for u, _ in players]:
                players.append((snap[n - 1]["uid"], snap[n - 1]["name"]))
        else:
            errs.append(f"{esc(tm['name'])} has no player number {n} (1-{len(snap)}).")
    if not players and not errs:
        await _reply(msg, usage)
        return
    out = [f"❌ {e}" for e in errs]
    for uid, name in players:
        pl = next((p for p in tm["players"] if p["uid"] == uid), None)
        if not pl:
            out.append(f"❌ {esc(name)} isn't in {esc(tm['name'])}.")
        elif len(tm["players"]) <= B.MIN_TEAM:
            out.append(f"❌ {esc(tm['name'])} needs at least {B.MIN_TEAM} players.")
        else:
            tm["players"].remove(pl)
            note = ""
            if tm.get("cap") == uid:
                tm["cap"], tm["vc"] = tm.get("vc"), None
                note = " · captain slot passed to the vice-captain; set a new VC with /addvc"
            elif tm.get("vc") == uid:
                tm["vc"] = None
                note = " · set a new vice-captain with /addvc"
            out.append(f"🗑 {esc(_shown(pl))} removed{note}")
    _order_squad(tm)
    _save()
    await _reply(msg, "\n".join(out) + f"\n\n👥 {esc(tm['name'])} <code>{esc(tm['code'])}</code> · "
                                       f"{len(tm['players'])} players")


# ------------------------------------------------------------------ match-time lock, reminders, /schedule
LOCK_SECS = 300                    # normal play is locked 5 minutes before a scheduled match
REMIND_MARKS = (30, 15, 10, 5)     # minutes before the match: every squad player gets a DM
TEAM_MARK = 720                    # one extra reminder, 12 hours before, in the team groups only
GROUP_DOT = {"A": "🔵", "B": "🟢", "C": "🟡", "D": "🔴", "E": "🟣", "F": "🟠", "G": "⚪", "H": "🟤"}


def _left(secs):
    secs = max(0, int(secs))
    d, rem = divmod(secs, 86400)
    h, rem = divmod(rem, 3600)
    mi = rem // 60
    if d:
        return f"{d}d {h}h {mi}m"
    if h:
        return f"{h}h {mi}m"
    return f"{mi}m" if mi else "less than a minute"


def lock_info(chat_id):
    """-> (tournament, match, kind) when this chat is reserved for a tournament match, else None.
    kind: 'soon' (scheduled, due within 5 minutes or waiting to start), 'lineup' or 'live'."""
    now, best = time.time(), None
    for t in DB["items"].values():
        for m in t["matches"]:
            if m.get("venue") != chat_id:
                continue
            if m["status"] in ("lineup", "live"):
                return t, m, m["status"]
            if m["status"] == "scheduled" and m.get("ts") and -1800 < m["ts"] - now <= LOCK_SECS:
                if best is None or m["ts"] < best[1]["ts"]:
                    best = (t, m, "soon")
    return best


def _lock_text(t, m, kind):
    a, b = _tname(t, m["a"]), _tname(t, m["b"])
    if kind == "soon":
        left = m["ts"] - time.time()
        when = f"starts in <b>{_left(left)}</b>" if left > 0 else "is about to start"
        why = f"<b>M{m['no']}</b> · {esc(a)} 🆚 {esc(b)} {when}."
    else:
        why = f"<b>M{m['no']}</b> · {esc(a)} 🆚 {esc(b)} is on in this group."
    return f"🔒 <b>Locked</b> — nobody can start a match here right now.\n{why}"


async def _lock_cmd(update, ctx):
    info = lock_info(update.effective_chat.id)
    if info:
        await update.message.reply_text(_lock_text(*info), parse_mode=B.HTML)
        raise ApplicationHandlerStop


async def _lock_join_cmd(update, ctx):
    info = lock_info(update.effective_chat.id)
    if info and info[2] != "live":  # joining is only blocked until the tournament match begins
        await update.message.reply_text(_lock_text(*info), parse_mode=B.HTML)
        raise ApplicationHandlerStop


async def _lock_cb(update, ctx):
    q = update.callback_query
    info = lock_info(q.message.chat_id)
    if info:
        t, m, kind = info
        left = m["ts"] - time.time() if kind == "soon" else 0
        txt = (f"🔒 Locked: M{m['no']} starts in {_left(left)}." if kind == "soon" and left > 0
               else f"🔒 Locked: M{m['no']} is about to be played here.")
        await q.answer(txt, show_alert=True)
        raise ApplicationHandlerStop


async def _free_venue(ctx, t, m):
    """5 minutes before a tournament match: ends every NON-tournament game still running in the venue
    group (solo / team / 1v1 / AI lobby or match, and auctions) so the fixture can start on time.
    A tournament match that is still live there is never touched. -> True if something was ended."""
    chat = m.get("venue")
    if not chat:
        return False
    ended = []
    g = B.games.get(chat)  # solo / 1v1 / AI
    if g is not None and not getattr(g, "tour", None):
        try:
            if getattr(g, "duel", None) and g.state == "lobby" and getattr(g, "duel_msg", None):
                await B.edit_any(g.duel_msg, "🛑 <b>1v1 challenge cancelled.</b>")
        except Exception:
            pass
        B.cleanup(ctx, g)
        ended.append("solo / 1v1")
    g = B.tgames.get(chat)  # team match (cleanup_team also refunds any /bet stakes)
    if g is not None and not getattr(g, "tour", None):
        try:
            await B.unpin_reg(ctx, g)
        except Exception:
            pass
        B.cleanup_team(ctx, g)
        ended.append("team")
    am = B.auction_mode
    if am and am.active_auction(chat):
        for n in ("lot", "next", "reg"):
            B.cancel_jobs(ctx, f"{n}-{chat}")
        am.AUCTIONS.pop(chat, None)
        ended.append("auction")
    if not ended:
        return False
    try:
        await B.say(ctx, chat, f"🛑 <b>Game ended.</b> This group is reserved for "
                    f"<b>M{m['no']}</b> · {esc(_tname(t, m['a']))} 🆚 {esc(_tname(t, m['b']))}, "
                    "which starts in under 5 minutes.\n⛔ Nobody can start a new game here until it is over.")
    except TelegramError:
        pass
    return True


async def _clear_notice(ctx, m):
    """Delete the group's 5-minute reminder and 'group reserved' messages (the match is starting or moved)."""
    for chat, mid in m.pop("rem_gc", {}).items():  # reminders in the team groups
        try:
            await ctx.bot.delete_message(int(chat), mid)
        except TelegramError:
            pass
    info = m.pop("rem_msgs", None)
    if not info:
        return
    for mid in info.get("ids", []):
        try:
            await ctx.bot.delete_message(info["chat"], mid)  # deleting a pinned message also unpins it
        except TelegramError:
            pass


async def _captain_tag(ctx, tm):
    """The captain as a blue, tappable @username (it pings them in a group); their name if they have none."""
    pl = next((p for p in tm["players"] if p["uid"] == tm.get("cap")), None)
    if not pl:
        return "not set"
    uid = pl["uid"]
    if uid <= 0:  # placeholder roster entry, no Telegram account yet
        name = str(pl["name"])
        if re.fullmatch(r"@\w+", name):  # saved by username only: still blue and tappable
            return f'<a href="https://t.me/{name[1:]}">{name}</a>'
        return esc(name)
    try:
        uname = (await ctx.bot.get_chat(uid)).username
    except TelegramError:
        uname = None
    if not uname:  # fall back to the usernames the bot has already seen
        uname = next((u for u, v in B.known_unames.items() if v[0] == uid), None)
    return B.link(uid, f"@{uname}" if uname else pl["name"])


def _short_code(tm):
    return (tm.get("code") or "".join(w[0] for w in re.findall(r"\w+", tm["name"]))[:4] or "T").upper()


def _in_text(mins):
    if mins < 60:
        return f"{mins} min"
    h, rest = divmod(mins, 60)
    return f"{h} hours" + (f" {rest} min" if rest else "")


def _reminder_text(t, m, a, b, cap_a, cap_b, venue, when, mins, locked=False):
    """The short match reminder card (DMs, venue group and /testreminder). `venue` is ready-made HTML."""
    ca, cb = esc(_short_code(a)), esc(_short_code(b))
    return (f"⏰ <b>{fancy('MATCH REMINDER')}</b>\n"
            f"<b>{fancy(ca)} vs {fancy(cb)}</b> · {mtitle(m).title()} · M{m['no']} "
            f"starts in <b>{_in_text(mins)}</b>.\n"
            + quote(f"🏆 <b>{esc(t['name'])}</b>\n"
                    f"⏰️ <b>Time:</b> {when}\n"
                    f"🏟 <b>Venue:</b> {venue}")
            + f"👑 <b>{ca}</b> · {cap_a}\n"
              f"👑 <b>{cb}</b> · {cap_b}"
            + ("\n\n🔒 Group reserved for this match" if locked else ""))


def _venue_kb(url):
    """The button that opens the venue group (no button when no join link is known)."""
    return B.Markup([[B.Btn("🏏 Open Match", url=url)]]) if url else None


def _venue_url(t, vid):
    url = next((v.get("link") for v in t["venues"] if v["id"] == vid), None)
    return url if url and url.startswith("https://") else None


def _when_text(t, ts):
    when = datetime.fromtimestamp(ts, _tz(t["rules"]["tz"]))
    return f"{when.strftime('%d %b %Y, %I:%M %p')} {when.tzname()}"


async def _group_notice(ctx, t, m, text, mins):
    """Posts the reminder in the venue group and pins it; the previous one is removed so only one stays."""
    chat = m.get("venue")
    if not chat:
        return
    await _clear_notice(ctx, m)
    try:
        sent = await B.say(ctx, chat, text, _venue_kb(_venue_url(t, chat)))
    except (TelegramError, AttributeError):
        return
    m["rem_msgs"] = {"chat": chat, "ids": [sent.message_id]}
    try:
        await ctx.bot.pin_chat_message(chat, sent.message_id)  # needs the "pin messages" admin right
    except TelegramError:
        pass


async def _team_notices(ctx, t, m, a, b, mins):
    """Posts the reminder in both teams' linked groups, replacing the previous one."""
    teams = [tm for tm in (a, b) if tm.get("gc")]
    if not teams:
        return
    await _fill_links(ctx, t)
    vid = m.get("venue")
    text = _reminder_text(t, m, a, b, await _captain_tag(ctx, a), await _captain_tag(ctx, b),
                          _vlink(t, vid), _when_text(t, m["ts"]), mins)
    for tm in teams:
        old = m.get("rem_gc", {}).pop(str(tm["gc"]), None)
        if old:
            try:
                await ctx.bot.delete_message(tm["gc"], old)
            except TelegramError:
                pass
        try:
            sent = await B.say(ctx, tm["gc"], text, _venue_kb(_venue_url(t, vid)))
            m.setdefault("rem_gc", {})[str(tm["gc"])] = sent.message_id
        except (TelegramError, AttributeError):
            continue  # bot removed from that group
        try:
            await ctx.bot.pin_chat_message(tm["gc"], sent.message_id)  # needs the "pin messages" admin right
        except TelegramError:
            pass


async def _remind(ctx, t, m, now):
    """Reminds every squad player (DM) and the venue group at 30 / 15 / 10 / 5 minutes. -> True if state changed."""
    st = m.get("rem")
    if not st or st.get("ts") != m["ts"]:  # a new date/time starts the countdown again
        await _clear_notice(ctx, m)
        st = m["rem"] = {"ts": m["ts"], "sent": []}
    mins_left = (m["ts"] - now) / 60
    early = mins_left <= TEAM_MARK and TEAM_MARK not in st["sent"]
    if early:
        st["sent"].append(TEAM_MARK)
        if mins_left > TEAM_MARK - 60:  # skipped when the match was scheduled at much shorter notice
            a, b = t["teams"][m["a"]], t["teams"][m["b"]]
            _spawn(_team_notices(ctx, t, m, a, b, int(mins_left + 0.999)))
    due = [k for k in REMIND_MARKS if mins_left <= k and k not in st["sent"]]
    if not due:
        return early
    st["sent"] += due
    mark = min(due)  # after a long downtime only the closest reminder goes out
    mins = max(1, int(mins_left + 0.999))
    mins = min(mins, mark)
    a, b = t["teams"][m["a"]], t["teams"][m["b"]]
    # DMing every squad player takes seconds; it runs in the background so the tick (and match starts) never waits for it
    _spawn(_remind_send(ctx, t, m, a, b, mins, 5 in due))
    return True


async def _remind_send(ctx, t, m, a, b, mins, group):
    try:
        await _remind_send_inner(ctx, t, m, a, b, mins, group)
    except Exception as e:
        print("[tournament] reminder failed:", repr(e))
    _save()


async def _remind_send_inner(ctx, t, m, a, b, mins, group):
    await _fill_links(ctx, t)  # the venue name (blue) and the button need the group's join link
    vid = m["venue"]
    venue, url = _vlink(t, vid), _venue_url(t, vid)
    cap_a, cap_b = await _captain_tag(ctx, a), await _captain_tag(ctx, b)
    when_default = _when_text(t, m["ts"])
    await _group_notice(ctx, t, m, _reminder_text(t, m, a, b, cap_a, cap_b, venue, when_default,
                                                  mins, locked=group), mins)
    await _team_notices(ctx, t, m, a, b, mins)
    _save()
    text = _reminder_text(t, m, a, b, cap_a, cap_b, venue, "{WHEN}", mins)
    try:
        import miniapp as PM
    except Exception:
        PM = None
    failed, seen = [], set()
    for tm in (a, b):
        for pl in tm["players"]:
            if pl["uid"] in seen:
                continue
            seen.add(pl["uid"])
            if pl["uid"] <= 0:  # placeholder roster entry, no Telegram account yet
                failed.append(pl)
                continue
            # dm_ready retries flood limits and only reports "not started" for a real Forbidden, so a
            # player who pressed Start is no longer blamed for a timeout / flood error
            own = PM.tz_of(pl["uid"]) if PM else None  # the player's own /mytimezone, if set
            try:
                when_s = PM.fmt_when(m["ts"], own) if own else when_default
            except Exception:
                when_s = when_default
            if not await B.dm_ready(ctx, pl["uid"], text.replace("{WHEN}", when_s), _venue_kb(url)):
                failed.append(pl)
            await asyncio.sleep(0.08)  # gentle pacing: DMing a whole squad at once trips Telegram's flood limit
    if failed and not m.get("rem_told"):  # one note in the group for players the bot can't DM yet
        m["rem_told"] = True
        names = ", ".join(B.link(p["uid"], p["name"]) for p in failed[:20])
        try:
            await B.say(ctx, t["home"], f"📣 <b>M{m['no']}</b> {esc(a['name'])} vs {esc(b['name'])} is coming up. "
                        f"I couldn't DM: {names}. Press <b>Start</b> in my DM to get match reminders.")
        except TelegramError:
            pass
    return True


SCHED_PER_PAGE = 8                 # matches per /schedule page
FIX_PER_PAGE = 12                  # matches per fixtures page


def _nav_row(prefix, tid, page, pages):
    nav = []
    if page > 0:
        nav.append(btn("◀️ Previous", f"{prefix}:{tid}:{page - 1}"))
    nav.append(btn(f"{page + 1}/{pages}", f"{prefix}:{tid}:{page}"))
    if page + 1 < pages:
        nav.append(btn("Next ▶️", f"{prefix}:{tid}:{page + 1}"))
    return nav


def _schedule_screen(t, page=0, mytz=None):
    """(text, markup) for one page of /schedule. Returns (None, None) when nothing is upcoming.
    mytz: a viewer's own timezone - then times are shown in it and the page buttons keep it."""
    now, tz = time.time(), (mytz or t["rules"]["tz"])
    # matches that already have a date, time & venue (plus live / picking XI); the ones still waiting
    # for a slot are listed by /fixtures
    rows = [m for m in t["matches"] if m["status"] in ("lineup", "live", "scheduled")]
    pos = {m["no"]: i for i, m in enumerate(_mixed(t["matches"]))}
    rows.sort(key=lambda m: (m["status"] not in ("lineup", "live"), m.get("ts") or 0, pos.get(m["no"], 0)))
    if not rows:
        return None, None
    pages = max(1, (len(rows) + SCHED_PER_PAGE - 1) // SCHED_PER_PAGE)
    page = max(0, min(page, pages - 1))
    base = page * SCHED_PER_PAGE
    unset = sum(1 for m in t["matches"] if m["status"] == "pending")
    out = [f"📅 <b>{esc(t['name'])}</b> — <b>UPCOMING MATCHES</b>"
           + (f" · Page {page + 1}/{pages}" if pages > 1 else ""), ""]
    for n, m in enumerate(rows[base:base + SCHED_PER_PAGE], base + 1):
        a, b = _tname(t, m["a"]), _tname(t, m["b"])
        stage = m.get("stage", "group")
        if stage == "group":
            label = f"{GROUP_DOT.get(str(m['group']), '🔹')} <b>G{esc(m['group'])}:</b>"
        else:
            label = f"🏆 <b>{esc(mtitle(m).title())}:</b>"
        out.append(f"{n}. {label} {esc(a)} 🆚 {esc(b)}")
        if m["status"] in ("lineup", "live"):
            out.append("🔴 <b>LIVE NOW</b>" if m["status"] == "live" else "📝 <b>Picking Playing XI</b>")
        elif m.get("ts"):
            when = datetime.fromtimestamp(m["ts"], _tz(tz))
            out.append(f"⏰ {when.strftime('%a %d %b, %I:%M %p')} ({when.tzname()})")
            out.append(f"⏳ {_left(m['ts'] - now) if m['ts'] > now else 'starting soon'}")
        else:
            out.append("⏰ Time: <i>not set yet</i>")
        if m["status"] in ("lineup", "live") or m.get("venue"):
            out.append(f"🏟 Venue: {_vlink(t, m['venue'])}")
        else:
            out.append("🏟 Venue: <i>not set yet</i>")
        out.append("")
    if unset and page + 1 == pages:
        out.append(f"🗓 {unset} more match(es) are waiting for a date, time & venue — see /fixtures.")
    rows = [_nav_row("tour:spm" if mytz else "tour:sp", t["id"], page, pages)] if pages > 1 else []
    if mytz:
        out.append(f"🕒 <i>Shown in your timezone: {esc(mytz)} · change it with /mytimezone</i>")
    else:
        rows.append([btn("🕒 My Time", f"tour:spm:{t['id']}:{page}")])
    markup = kb(rows) if rows else None
    return "\n".join(out).rstrip(), markup


def _public_tour(update):
    """Tournament for read-only public commands (/schedule), usable in ANY group: the tournament of this
    group if it is the home / a venue, else the one the sender hosts, else the newest running tournament."""
    t = _running_tour(update)
    if t:
        return t
    allt = sorted(DB["items"].values(), key=lambda x: -x["id"])
    live = [x for x in allt if x.get("phase") != "done"]
    return (live or [None])[0]  # a finished tournament is not shown any more


async def schedule_cmd(update, ctx):
    """/schedule - matches that have a date, time & venue (paged): teams, time, countdown, venue.
    Works in a venue group of a tournament or in a linked team group."""
    chat = update.effective_chat.id
    venue_tours = sorted((x for x in DB["items"].values() if any(v["id"] == chat for v in x["venues"])),
                         key=lambda x: -x["id"])
    t = next((x for x in venue_tours if x.get("phase") != "done"), None)
    t = t or next((x for x, _ in _linked(chat)), None)
    if not t:
        await update.message.reply_text(NO_TOUR if venue_tours
                                        else "🏟 /schedule works only in a tournament's venue group.")
        return
    await _fill_links(ctx, t)
    text, markup = _schedule_screen(t, 0)
    if text is None:
        await update.message.reply_text("No match is scheduled yet. Use /fixtures to see the matches waiting for a slot.")
        return
    await update.message.reply_text(text, parse_mode=B.HTML, reply_markup=markup,
                                    disable_web_page_preview=True)


# ------------------------------------------------------------------ /timezone [Country]
COUNTRY_TZ = {
    "india": "Asia/Kolkata", "pakistan": "Asia/Karachi", "bangladesh": "Asia/Dhaka", "nepal": "Asia/Kathmandu",
    "sri lanka": "Asia/Colombo", "srilanka": "Asia/Colombo", "bhutan": "Asia/Thimphu", "maldives": "Indian/Maldives",
    "afghanistan": "Asia/Kabul", "uae": "Asia/Dubai", "united arab emirates": "Asia/Dubai", "dubai": "Asia/Dubai",
    "saudi arabia": "Asia/Riyadh", "saudi": "Asia/Riyadh", "qatar": "Asia/Qatar", "kuwait": "Asia/Kuwait",
    "oman": "Asia/Muscat", "bahrain": "Asia/Bahrain", "iran": "Asia/Tehran", "iraq": "Asia/Baghdad",
    "turkey": "Europe/Istanbul", "israel": "Asia/Jerusalem", "jordan": "Asia/Amman", "lebanon": "Asia/Beirut",
    "singapore": "Asia/Singapore", "malaysia": "Asia/Kuala_Lumpur", "indonesia": "Asia/Jakarta",
    "thailand": "Asia/Bangkok", "vietnam": "Asia/Ho_Chi_Minh", "philippines": "Asia/Manila",
    "myanmar": "Asia/Yangon", "cambodia": "Asia/Phnom_Penh", "china": "Asia/Shanghai", "hong kong": "Asia/Hong_Kong",
    "taiwan": "Asia/Taipei", "japan": "Asia/Tokyo", "south korea": "Asia/Seoul", "korea": "Asia/Seoul",
    "mongolia": "Asia/Ulaanbaatar", "kazakhstan": "Asia/Almaty", "uzbekistan": "Asia/Tashkent",
    "australia": "Australia/Sydney", "sydney": "Australia/Sydney", "melbourne": "Australia/Melbourne",
    "perth": "Australia/Perth", "brisbane": "Australia/Brisbane", "adelaide": "Australia/Adelaide",
    "new zealand": "Pacific/Auckland", "nz": "Pacific/Auckland", "fiji": "Pacific/Fiji",
    "uk": "Europe/London", "united kingdom": "Europe/London", "england": "Europe/London", "britain": "Europe/London",
    "scotland": "Europe/London", "wales": "Europe/London", "ireland": "Europe/Dublin", "france": "Europe/Paris",
    "germany": "Europe/Berlin", "spain": "Europe/Madrid", "portugal": "Europe/Lisbon", "italy": "Europe/Rome",
    "netherlands": "Europe/Amsterdam", "belgium": "Europe/Brussels", "switzerland": "Europe/Zurich",
    "austria": "Europe/Vienna", "sweden": "Europe/Stockholm", "norway": "Europe/Oslo", "denmark": "Europe/Copenhagen",
    "finland": "Europe/Helsinki", "poland": "Europe/Warsaw", "greece": "Europe/Athens", "romania": "Europe/Bucharest",
    "ukraine": "Europe/Kyiv", "russia": "Europe/Moscow", "moscow": "Europe/Moscow",
    "egypt": "Africa/Cairo", "south africa": "Africa/Johannesburg", "nigeria": "Africa/Lagos", "kenya": "Africa/Nairobi",
    "ghana": "Africa/Accra", "ethiopia": "Africa/Addis_Ababa", "morocco": "Africa/Casablanca", "algeria": "Africa/Algiers",
    "zimbabwe": "Africa/Harare", "tanzania": "Africa/Dar_es_Salaam", "uganda": "Africa/Kampala",
    "usa": "America/New_York", "us": "America/New_York", "united states": "America/New_York", "america": "America/New_York",
    "usa eastern": "America/New_York", "usa central": "America/Chicago", "usa mountain": "America/Denver",
    "usa pacific": "America/Los_Angeles", "california": "America/Los_Angeles", "new york": "America/New_York",
    "canada": "America/Toronto", "toronto": "America/Toronto", "vancouver": "America/Vancouver",
    "mexico": "America/Mexico_City", "brazil": "America/Sao_Paulo", "argentina": "America/Argentina/Buenos_Aires",
    "chile": "America/Santiago", "colombia": "America/Bogota", "peru": "America/Lima", "venezuela": "America/Caracas",
    "jamaica": "America/Jamaica", "trinidad": "America/Port_of_Spain", "west indies": "America/Port_of_Spain",
    "barbados": "America/Barbados", "guyana": "America/Guyana",
}
TZ_ABBR = {"ist": "Asia/Kolkata", "pkt": "Asia/Karachi", "gst": "Asia/Dubai", "utc": "UTC", "gmt": "UTC",
           "bst": "Europe/London", "cet": "Europe/Paris", "est": "America/New_York", "pst": "America/Los_Angeles",
           "aest": "Australia/Sydney", "sast": "Africa/Johannesburg", "nzst": "Pacific/Auckland"}


def resolve_tz(text):
    """'India' -> 'Asia/Kolkata'; also an IANA name, a UTC offset, an abbreviation (IST) or a city."""
    raw = " ".join(text.split())
    low = raw.lower().strip(" .")
    if not low:
        return None
    if re.fullmatch(r"(?:utc|gmt)?\s*([+-])(\d{1,2})(?::?(\d{2}))?", low):
        return re.sub(r"^(?:utc|gmt)\s*", "", low).replace(" ", "")
    if low in COUNTRY_TZ:
        return COUNTRY_TZ[low]
    if low in TZ_ABBR:
        return TZ_ABBR[low]
    if "/" in raw and _zone_exists(raw):
        return raw
    try:
        from zoneinfo import available_timezones
        zones = available_timezones()
    except Exception:
        zones = set()
    key = low.replace(" ", "_")
    for z in sorted(zones):  # a city name: 'Dubai', 'Karachi', 'New York'
        if z.lower().rsplit("/", 1)[-1] == key:
            return z
    return None


async def timezone_cmd(update, ctx):
    """/timezone [Country] - sets the timezone the tournament schedule is read and shown in."""
    msg, user = update.message, update.effective_user
    t = _read_tour(update)
    if not t:
        await msg.reply_text("I couldn't tell which tournament. Use this in the tournament group.")
        return
    cur = t["rules"]["tz"]
    if not ctx.args:
        now = datetime.now(_tz(cur))
        await _reply(msg, f"🌍 Tournament timezone: <b>{esc(cur)}</b> ({esc(now.tzname())}) · now "
                          f"{now.strftime('%d %b, %I:%M %p')}\nChange it: <code>/timezone [Country]</code>, "
                          "e.g. <code>/timezone India</code>")
        return
    if not _can_edit(t, user.id):
        await msg.reply_text("Only the tournament host or a sudo user can change the timezone.")
        return
    zone = resolve_tz(" ".join(ctx.args))
    if not zone or not _tz_ok(zone):
        await _reply(msg, "I don't know that place. Send a country or city, e.g. <code>/timezone India</code>, "
                          "<code>/timezone Dubai</code>, an IANA name like <code>Asia/Kolkata</code> or an "
                          "offset like <code>+05:30</code>.")
        return
    t["rules"]["tz"] = zone
    _save()
    now = datetime.now(_tz(zone))
    off = now.strftime("%z")
    await _reply(msg, f"🌍 <b>Timezone set</b> · <b>{esc(zone)}</b> ({esc(now.tzname())}, UTC{off[:3]}:{off[3:]})\n"
                      f"🕒 Time there now: {now.strftime('%a %d %b, %I:%M %p')}\n"
                      "📅 Times you set from now on are read in this zone; matches already scheduled keep "
                      "their exact moment and are just shown in the new zone.")


def _ord(n):
    return f"{n}{'th' if 10 <= n % 100 <= 20 else {1: 'st', 2: 'nd', 3: 'rd'}.get(n % 10, 'th')}"


def _form(t, tid, stage, last=5):
    """Last results of a team in the order they were played: 'W-L-W-W-W'."""
    ms = [m for m in t["matches"] if m["status"] == "done" and m.get("res") and m.get("stage", "group") == stage
          and tid in (m["a"], m["b"])]
    ms.sort(key=lambda m: (m.get("ts") or 0, m["no"]))
    out = ["T" if m["res"]["winner"] is None else ("W" if m["res"]["winner"] == tid else "L") for m in ms]
    return "-".join(out[-last:]) or "—"


def _qual_count(t, size):
    q = t.get("qual_per_group")
    if q:
        return q
    n = max(1, len(t["groups"]))
    return min(size, max(1, -(-4 // n)))


def table_fancy(t, stage="group", only=None):
    """Points table with rank, team (code), P/W/L/Points, last-5 form and net run rate."""
    if stage == "super":
        groups = _super_groups(t)
    else:
        groups = t["groups"]
    out = []
    for gname, tids in groups.items():
        if only is not None and str(gname) != str(only):
            continue
        dot = GROUP_DOT.get(str(gname), "🔹") if stage != "super" else "⚡"
        title = _sg_title(t, gname, tids) if stage == "super" else f"GROUP {esc(gname)}"
        qn = _super_adv(t) if stage == "super" else _qual_count(t, len(tids))
        lines = [f"{dot} <b>{title}</b>"]
        for pos, r in enumerate(ranked(t, tids, stage), 1):
            tm = t["teams"][r["tid"]]
            medal = "🏅 " if pos <= qn else ""
            tie = f" | T: {r['t']}" if r["t"] else ""
            lines.append(f"{medal}<b>{_ord(pos)}</b> · <b>{esc(tm['name'])}</b> ({esc(tm['code'])})\n"
                         f"   ┣ P {r['p']} · W {r['w']} · L {r['l']}{tie} · <b>{r['pts']} pts</b>\n"
                         f"   ┗ Form {_form(t, r['tid'], stage)} · NRR {r['nrr']:+.3f}")
        out.append(lines[0] + "\n" + "\n\n".join(lines[1:]))
    return "\n\n".join(out)


def _pt_pages(t):
    pages = [("group", g) for g in t["groups"]]
    if t.get("super"):
        pages += [("super", g) for g in _super_groups(t)]
    return pages


def _pt_screen(t, idx=0):
    """(text, markup): the points table of ONE group (or the Super stage); buttons switch between them."""
    pages = _pt_pages(t)
    idx = max(0, min(idx, len(pages) - 1))
    stage, g = pages[idx]
    body = table_fancy(t, "super", only=g) if stage == "super" else table_fancy(t, "group", only=g)
    text = (f"📊 <b>{fancy('POINTS TABLE')}</b> · {esc(t['name'])}\n{B.LINE}\n{body}\n\n" +
            quote("🏅 qualifying places · Form = last 5 results"))
    markup = None
    if len(pages) > 1:
        row, many = [], len(_super_groups(t)) > 1
        for i, (st, gg) in enumerate(pages):
            label = (f"⚡ Super {str(gg).lstrip('S')}" if many else "⚡ Super") if st == "super" \
                else f"{GROUP_DOT.get(str(gg), '🔹')} Group {gg}"
            row.append(btn(f"【{label}】" if i == idx else label, f"tour:pt:{t['id']}:{i}"))
        markup = kb([row[i:i + 4] for i in range(0, len(row), 4)])
    return text, markup


def _plain_len(text):
    return len(html.unescape(re.sub(r"<[^>]+>", "", text)))


async def _send_points(ctx, t, chat):
    """Banner image/GIF + table in ONE message (the table is its caption); plain text when it is too long."""
    text, markup = _pt_screen(t, 0)
    val = getattr(B, "MEDIA", {}).get("tour_table")
    if isinstance(val, str) and ":" in val and _plain_len(text) <= 1024:
        kind, fid = val.split(":", 1)
        send = {"photo": ctx.bot.send_photo, "video": ctx.bot.send_video,
                "animation": ctx.bot.send_animation}.get(kind)
        if send:
            try:
                await send(chat, fid, caption=text, parse_mode=B.HTML, reply_markup=markup)
                return
            except Exception:
                pass
    await B.say(ctx, chat, text, markup)


async def _edit_view(q, text, markup):
    """Edit the pressed message, whether it is a plain text message or a picture with a caption."""
    msg = q.message
    try:
        if msg.photo or msg.video or msg.animation or msg.document:
            if _plain_len(text) > 1024:
                text = text[:900] + "…"
            await q.edit_message_caption(caption=text, parse_mode=B.HTML, reply_markup=markup)
        else:
            await q.edit_message_text(text, parse_mode=B.HTML, reply_markup=markup, disable_web_page_preview=True)
    except TelegramError:
        pass  # same page pressed again ("message is not modified")


async def pointstable_cmd(update, ctx):
    """/pointstable - the points table, one group per page with buttons (plus the Super stage when there is one)."""
    t = _running_tour(update)
    if not t:
        await update.message.reply_text(NO_TOUR)
        return
    if not t["groups"]:
        await update.message.reply_text("There is no points table yet — the groups haven't been made.")
        return
    await _send_points(ctx, t, update.effective_chat.id)


# ------------------------------------------------------------------ /endtour
async def endtour_cmd(update, ctx):
    """/endtour [code or #number] - the host or a sudo user ends the tournament (unplayed matches are cancelled)."""
    msg, user = update.message, update.effective_user
    key = " ".join(ctx.args or []).strip()
    if key:
        num = re.search(r"#\s*(\d+)", key)
        if num:
            found = [x for x in _all_tours() if x["id"] == int(num.group(1))]
        else:
            found = _match_tours(key, _all_tours())
        if len(found) != 1:
            await _reply(msg, "More than one tournament has that code, use its <code>#number</code>." if found
                         else "No tournament matches that. Check the code in /tours.")
            return
        t = found[0]
    else:
        t = _read_tour(update)
    if not t:
        await msg.reply_text("I couldn't tell which tournament. Use /endtour #number (see /tours).")
        return
    if not _can_edit(t, user.id):
        await msg.reply_text("Only the tournament host or a sudo user can end the tournament.")
        return
    if t.get("phase") == "done":
        await msg.reply_text("This tournament has already ended.")
        return
    busy = [m for m in t["matches"] if m["status"] in ("lineup", "live")]
    if busy:
        await _reply(msg, f"🔴 <b>M{busy[0]['no']}</b> is being played right now. Let it finish "
                          "(or stop it with /endgame) before ending the tournament.")
        return
    left = sum(1 for m in t["matches"] if m["status"] in ("pending", "scheduled"))
    await _reply_kb(msg, f"⚠️ <b>End {esc(t['name'])}?</b>\n{B.LINE}\n"
                      f"🗓 <b>{left}</b> unplayed match(es) will be cancelled.\n"
                      "📊 Results, points table and records stay and can still be viewed.\n"
                      "This can't be undone.", kb([[btn("✅ Yes, end it", f"tour:et:{t['id']}"),
                                                             btn("❌ No", f"tour:etn:{t['id']}")]]))


async def _endtour_cb(q, ctx, p):
    act, t = p[1], _tour(p[2]) if len(p) > 2 else None
    if not t:
        await q.answer("This tournament no longer exists.", show_alert=True)
        return
    if not _can_edit(t, q.from_user.id):
        await q.answer("Only the tournament host or a sudo user can do this.", show_alert=True)
        return
    if act == "etn":
        await q.answer()
        await B.edit_any(q.message, "👍 Cancelled — the tournament continues.")
        return
    if t.get("phase") == "done":
        await q.answer("Already ended.", show_alert=True)
        return
    if any(m["status"] in ("lineup", "live") for m in t["matches"]):
        await q.answer("A match is being played right now. Let it finish first.", show_alert=True)
        return
    await q.answer("Tournament ended 🏁")
    cancelled = 0
    for m in t["matches"]:
        if m["status"] in ("pending", "scheduled"):
            m["status"], m["ts"], m["venue"] = "pending", None, None
            m.pop("rem", None)
            _refund_bets(t, m)
            cancelled += 1
    t["phase_before"] = t.get("phase", "group")
    t["phase"], t["ended_early"] = "done", True
    _save()
    await _drop(q.message)
    parts = [head(f"🏁 {esc(t['name']).upper()} · ENDED"),
             f"🗓 {cancelled} unplayed match(es) cancelled."]
    if t["groups"] and any(m["status"] == "done" for m in t["matches"]):
        parts += [B.LINE, f"🏆 <b>Final Points Table</b>\n\n" + table_fancy(t, "group")]
    for title, fn in (("🟠 ORANGE CAP", orange_text), ("🟣 PURPLE CAP", purple_text),
                      ("🏅 MAN OF THE TOURNAMENT", mvp_text)):
        body = fn(t, 1)
        if body:
            parts.append(f"<b>{title}</b>\n{body}")
    await B.say_long(ctx, t["home"], "\n".join(parts))


# ------------------------------------------------------------------ /deltour
def _del_warning(t):
    played = sum(1 for m in t["matches"] if m["status"] == "done")
    return (f"⚠️ <b>Delete {esc(t['name'])}?</b>\n{B.LINE}\n"
            f"👥 <b>{len(t['teams'])}</b> team(s) with their squads and logos\n"
            f"📅 <b>{len(t['matches'])}</b> fixture(s) · <b>{played}</b> result(s)\n"
            "📊 Points table, records, caps and scorecards\n\n"
            "The host or a sudo user can bring it back with /restoredeltour.")


def _wipe_tour(t):
    """Remove a tournament and everything that belongs to it: its teams, squads, logos,
    fixtures, results, points table and records, plus the temporary data kept for it."""
    tid = t["id"]
    DB.setdefault("trash", {})[str(tid)] = t  # kept for /restoredeltour
    DB["items"].pop(str(tid), None)  # the teams, fixtures and results live inside the tournament
    for k in [k for k in PICK if k[0] == tid]:
        PICK.pop(k, None)
    try:  # the mini app keeps a small cache of team logos
        import miniapp
        for k in [k for k in miniapp._LOGOS if str(k[0]) == str(tid)]:
            miniapp._LOGOS.pop(k, None)
    except Exception:
        pass
    _save()


async def deltour_cmd(update, ctx):
    """/deltour <code or #number> - the host or a sudo user deletes an ENDED tournament (see /restoredeltour)."""
    msg, user = update.message, update.effective_user
    key = " ".join(ctx.args).strip()
    num = re.search(r"#\s*(\d+)", key)  # "#12" or "DPS · #12" always means that number
    if num:
        t = _tour(int(num.group(1)))
        found = [t] if t else []
    else:
        found = _match_tours(key, _all_tours()) if key else []
    if len(found) != 1:
        if found:
            text = "More than one tournament has that code. Use the number: " + \
                   ", ".join(f"<code>/deltour #{x['id']}</code> ({esc(x['name'])})" for x in found)
        else:
            text = "Usage: <code>/deltour [code]</code> or <code>/deltour #12</code>, as shown in /tours."
        await _reply(msg, text)
        return
    t = found[0]
    if not _can_edit(t, user.id):
        await msg.reply_text("Only the tournament host or a sudo user can delete the tournament.")
        return
    if t.get("phase") != "done":
        await _reply(msg, f"🚫 <b>{esc(t['name'])}</b> hasn't ended yet, so it can't be deleted.\n"
                          "Only an ended tournament can be deleted, which keeps its records safe while it runs. "
                          "End it first with /endtour.")
        return
    await _reply_kb(msg, _del_warning(t), kb([[btn("✅ Yes, delete", f"tour:dx:{t['id']}"),
                                                             btn("❌ No", f"tour:dxn:{t['id']}")]]))


async def _deltour_cb(q, ctx, p):
    act, t = p[1], _tour(p[2]) if len(p) > 2 else None
    if not t:
        await q.answer("This tournament no longer exists.", show_alert=True)
        return
    if not _can_edit(t, q.from_user.id):
        await q.answer("Only the tournament host or a sudo user can do this.", show_alert=True)
        return
    if act == "dxn":
        await q.answer()
        await B.edit_any(q.message, "👍 Cancelled — nothing was deleted.")
        return
    if t.get("phase") != "done":
        await q.answer("Only an ended tournament can be deleted.", show_alert=True)
        return
    name, n = t["name"], len(t["teams"])
    _wipe_tour(t)
    await q.answer("Deleted.")
    await B.edit_any(q.message, f"🗑 <b>{esc(name)}</b> and its {n} team(s) were deleted.")


# ------------------------------------------------------------------ /restoredeltour
async def restoredeltour_cmd(update, ctx):
    """/restoredeltour - buttons for the deleted tournaments of this group (in DM: the ones you can edit)."""
    msg, uid, chat = update.message, update.effective_user.id, update.effective_chat.id
    found = [t for t in DB.get("trash", {}).values() if _can_edit(t, uid)
             and (not _in_group(update) or t.get("home") == chat or any(v["id"] == chat for v in t["venues"]))]
    if not found:
        await msg.reply_text("No deleted tournament that you can restore was found here.")
        return
    rows = [[btn(f"♻️ #{t['id']} {t['name']}", f"rdt:{t['id']}")]
            for t in sorted(found, key=lambda x: -x["id"])[:50]]
    await _reply_kb(msg, f"🗑 <b>{len(found)}</b> deleted tournament(s). Choose one to restore:", kb(rows))


async def _restoredel_cb(update, ctx):
    q = update.callback_query
    key = q.data.split(":")[1]
    t = DB.get("trash", {}).get(key)
    if not t:
        await q.answer("Already restored.", show_alert=True)
        return
    if not _can_edit(t, q.from_user.id):
        await q.answer("Only the tournament host or a sudo user can do this.", show_alert=True)
        return
    DB["trash"].pop(key)
    if str(t["id"]) in DB["items"]:  # the number was taken meanwhile
        DB["seq"] += 1
        t["id"] = DB["seq"]
    reopened = bool(t.get("ended_early") and t.get("phase_before"))
    if reopened:  # it was stopped with /endtour: carry on from where it was
        t["phase"], t["ended_early"] = t.pop("phase_before"), False
    for m in t["matches"]:  # a match that was being played when it was deleted goes back to the schedule
        if m["status"] in ("lineup", "live"):
            m["status"] = "scheduled" if (m.get("ts") and m.get("venue")) else "pending"
    DB["items"][str(t["id"])] = t
    _save()
    await q.answer("Restored.")
    state = ("It is running again. Set match times in /hpanel." if reopened
             else "It is restored as an ended tournament.")
    await B.edit_any(q.message, f"♻️ <b>{esc(t['name'])}</b> (#{t['id']}) is back. {state}")


# ------------------------------------------------------------------ /freewin  /forfeit
def _staff_tour(update):
    """-> (tournament, error) for host / sudo only commands."""
    t = _read_tour(update)
    if not t:
        return None, "I couldn't tell which tournament. Use this in the tournament group."
    if not _can_edit(t, update.effective_user.id):
        return None, "Only the tournament host or a sudo user can use this."
    if t.get("phase") == "done":
        return None, "This tournament has already ended."
    return t, None


def _reset_blocker(t, m):
    """-> a reason the match can't be reset, or '' when it can (only free wins / walkovers of the running group or Super stage)."""
    r = m.get("res") or {}
    if m["status"] != "done" or not r.get("walkover"):
        return "Only a match that ended by free win / walkover can be reset."
    stage, phase = m.get("stage", "group"), t.get("phase")
    if stage == "playoff":
        return "Playoff results can't be reset."
    if phase == "playoffs":
        return "Too late: the playoffs have already started."
    if stage != phase:  # a group match after /endgroupstage: the qualifiers are already fixed
        return "Too late: the group stage has already ended."
    if t["teams"][m["a"]].get("out") or t["teams"][m["b"]].get("out"):
        return "A team in this match forfeited the tournament, so its walkover can't be undone."
    return ""


async def _cancel_running(ctx, t, m):
    """Stops a match that is in the Playing-XI stage or being played, and makes it a fresh unscheduled match."""
    _clear_pick(ctx, t, m)
    g = B.tgames.get(m.get("venue"))
    if g and g.tour == (t["id"], m["no"]):
        try:
            B.cleanup_team(ctx, g)
        except Exception as e:
            print("[tournament] cleanup failed:", e)
            B.tgames.pop(m.get("venue"), None)
    try:
        await _clear_notice(ctx, m)
    except Exception:
        pass
    m["res"] = m["card"] = None
    m["ts"] = m["venue"] = None
    m["status"] = "pending"
    for k in [k for k in m if k.startswith("rem")] + ["late", "short", "cfg", "gone", "tbusy"]:
        m.pop(k, None)
    _save()


def _reset_match(t, m):
    """Back to a fresh, unscheduled match; the table recounts from the matches, so it fixes itself."""
    m["res"] = m["card"] = None
    m["ts"] = m["venue"] = None
    m["status"] = "pending"
    for k in [k for k in m if k.startswith("rem")] + ["late", "short", "cfg"]:
        m.pop(k, None)
    _save()


async def resetmatch_cmd(update, ctx):
    """/resetmatch [Match_Number] - host / sudo: undoes a free win or walkover (a wrongly scheduled match)."""
    msg = update.message
    t, err = _staff_tour(update)
    if err:
        await msg.reply_text(err)
        return
    if not ctx.args or not ctx.args[0].lstrip("mM#").isdigit():
        await _reply(msg, "Usage: <code>/resetmatch [Match_Number]</code>\nExample: <code>/resetmatch 5</code>\n"
                          "Undoes a free win / walkover so the match can be scheduled and played again.")
        return
    m = _match(t, ctx.args[0].lstrip("mM#"))
    if not m:
        await msg.reply_text("There is no such match number.")
        return
    if m["status"] in ("lineup", "live"):
        await _reply_kb(msg, head(f"🛑 CANCEL MATCH {m['no']}") +
                        f"{esc(_tname(t, m['a']))} vs {esc(_tname(t, m['b']))} is {m['status']} right now.\n"
                        "It will be stopped, nothing is counted, and it goes back to <b>no date, time or venue</b>.",
                        kb([[btn("🛑 Yes, cancel it", f"tour:cx:{t['id']}:{m['no']}:y")],
                            [btn("❌ No", f"tour:cx:{t['id']}:{m['no']}:x")]]))
        return
    why = _reset_blocker(t, m)
    if why:
        await msg.reply_text(f"❌ M{m['no']}: {why}")
        return
    await _reply_kb(msg, head(f"♻️ RESET MATCH {m['no']}") +
                    f"{esc(_tname(t, m['a']))} vs {esc(_tname(t, m['b']))}\n"
                    f"Current result: <b>{esc(m['res']['text'])}</b>\n\n"
                    "The free win is removed from the points table and the match goes back to "
                    "<b>no date, time or venue</b>.",
                    kb([[btn("♻️ Yes, reset", f"tour:rsm:{t['id']}:{m['no']}:y")],
                        [btn("✖️ Cancel", f"tour:rsm:{t['id']}:{m['no']}:x")]]))


async def freewin_cmd(update, ctx):
    """/freewin [Match_Number] [Winning_Team_Code] - gives that match to a team without playing it."""
    msg = update.message
    t, err = _staff_tour(update)
    if err:
        await msg.reply_text(err)
        return
    args = list(ctx.args)
    if len(args) < 2 or not args[0].lstrip("mM#").isdigit():
        await _reply(msg, "Usage: <code>/freewin [Match_Number] [Winning_Team_Code]</code>\n"
                          "Example: <code>/freewin 5 SS</code>")
        return
    m = _match(t, args[0].lstrip("mM#"))
    if not m:
        await msg.reply_text("There is no such match number.")
        return
    if m["status"] == "done":
        await msg.reply_text(f"M{m['no']} has already been completed.")
        return
    if m["status"] in ("lineup", "live"):
        await _reply(msg, f"🔴 <b>M{m['no']}</b> is being played right now. Let it finish or stop it with /endgame first.")
        return
    tm = _find_team(t, " ".join(args[1:]))
    if not tm or tm["id"] not in (m["a"], m["b"]):
        await _reply(msg, f"That team isn't in M{m['no']}: <b>{esc(_tname(t, m['a']))}</b> "
                          f"(<code>{esc(t['teams'][m['a']]['code'])}</code>) vs <b>{esc(_tname(t, m['b']))}</b> "
                          f"(<code>{esc(t['teams'][m['b']]['code'])}</code>).")
        return
    other = m["b"] if tm["id"] == m["a"] else m["a"]
    await _award(ctx, t, m, tm["id"], f"{tm['name']} won by free win",
                 f"🎁 Free win given to <b>{esc(tm['name'])}</b> over <b>{esc(_tname(t, other))}</b>.",
                 [update.effective_chat.id, t["home"]])


async def forfeit_cmd(update, ctx):
    """/forfeit [Team_Code] - the team leaves the tournament; every team it had a match with gets a free win."""
    msg, user = update.message, update.effective_user
    g = B.tgames.get(update.effective_chat.id)
    lt = _tour(g.tour[0]) if g and g.tour else None
    lm = _match(lt, g.tour[1]) if lt else None
    if lm and not _can_edit(lt, user.id):  # inside a live tournament match: a captain forfeits THIS match
        await _captain_forfeit(update, g, lt, lm)
        return
    if lm and not ctx.args:  # the host must name the team: that team leaves the whole tournament
        a, b = lt["teams"][lm["a"]], lt["teams"][lm["b"]]
        await _reply(msg, "👑 <b>Host forfeit</b> removes a team from the <b>whole tournament</b>.\n"
                          f"Use <code>/forfeit [Team_Code]</code>: 🔴 <code>{esc(a['code'])}</code> ({esc(a['name'])}) "
                          f"or 🔵 <code>{esc(b['code'])}</code> ({esc(b['name'])}).\n"
                          "A captain can send plain /forfeit to give up only this match.")
        return
    t, err = _staff_tour(update)
    if err:
        await msg.reply_text(err)
        return
    if not ctx.args:
        await _reply(msg, "Usage: <code>/forfeit [Team_Code]</code>\nSee the codes with /toursquad.")
        return
    tm = _find_team(t, " ".join(ctx.args))
    if not tm:
        await msg.reply_text("I couldn't find that team. Use its code (see /toursquad).")
        return
    if tm.get("out"):
        await msg.reply_text(f"{tm['name']} has already forfeited.")
        return
    left = [m for m in t["matches"] if m["status"] in ("pending", "scheduled", "lineup", "live")
            and tm["id"] in (m["a"], m["b"])]
    await _reply_kb(msg, f"⚠️ <b>{esc(tm['name'])}</b> will forfeit <b>{esc(t['name'])}</b>.\n{B.LINE}\n"
                      f"🎁 <b>{len(left)}</b> unplayed or running match(es) become wins for their opponents "
                      "(a match in progress ends right now).\n"
                      "Matches already played keep their results. The host can undo this with /unforfeit until that stage ends.", kb([[btn("✅ Yes, forfeit", f"tour:ff:{t['id']}:{tm['id']}"),
                                                             btn("❌ No", f"tour:ffn:{t['id']}:{tm['id']}")]]))


async def unforfeit_cmd(update, ctx):
    """/unforfeit [Team_Code] - host / sudo: brings a forfeited team back; its free wins against it are removed."""
    msg = update.message
    t, err = _staff_tour(update)
    if err:
        await msg.reply_text(err)
        return
    if not ctx.args:
        await _reply(msg, "Usage: <code>/unforfeit [Team_Code]</code>\nSee the codes with /toursquad.")
        return
    tm = _find_team(t, " ".join(ctx.args))
    if not tm:
        await msg.reply_text("I couldn't find that team. Use its code (see /toursquad).")
        return
    if not tm.get("out"):
        await msg.reply_text(f"{tm['name']} hasn't forfeited.")
        return
    phase = t.get("phase")
    if phase in ("playoffs", "done"):
        await msg.reply_text("Too late: the playoffs have started or the tournament is over.")
        return
    wins = []
    for m in t["matches"]:
        r = m.get("res") or {}
        if (m["status"] == "done" and tm["id"] in (m["a"], m["b"]) and r.get("walkover")
                and r.get("winner") != tm["id"] and "forfeited the tournament)" in r.get("text", "")):
            wins.append(m)
    if any(m.get("stage", "group") != phase for m in wins):
        await msg.reply_text("Too late: the stage in which this team forfeited has already ended.")
        return
    tm.pop("out", None)
    for m in wins:
        _reset_match(t, m)
    _save()
    nos = ", ".join(f"M{m['no']}" for m in wins) or "none"
    await _reply(msg, f"✅ <b>{esc(tm['name'])}</b> is back in <b>{esc(t['name'])}</b>.\n"
                      f"Matches reopened: <b>{nos}</b>. Schedule them again with /schedule.")


async def _forfeit_cb(q, ctx, p):
    act, t = p[1], _tour(p[2]) if len(p) > 3 else None
    tm = t["teams"].get(p[3]) if t else None
    if not t or not tm:
        await q.answer("This tournament no longer exists.", show_alert=True)
        return
    if not _can_edit(t, q.from_user.id):
        await q.answer("Only the tournament host or a sudo user can do this.", show_alert=True)
        return
    if act == "ffn":
        await q.answer()
        await B.edit_any(q.message, "👍 Cancelled.")
        return
    if tm.get("out") or t.get("phase") == "done":
        await q.answer("Already done.", show_alert=True)
        return
    await q.answer("Forfeit recorded.")
    tm["out"] = True
    await _drop(q.message)
    lines, groups_hit, playoff, venues = [], [], [], []
    for m in t["matches"]:
        if m["status"] in ("pending", "scheduled", "lineup", "live") and tm["id"] in (m["a"], m["b"]):
            win = m["b"] if tm["id"] == m["a"] else m["a"]
            was = m["status"]
            if was == "live":  # a match in progress ends now; the opponent is the winner
                await _stop_live(ctx, t, m, "A" if win == m["a"] else "B")
            if was in ("lineup", "live"):
                _clear_pick(ctx, t, m)
                venues.append(m["venue"])
            _award_res(t, m, win, f"{_tname(t, win)} won by walkover ({tm['name']} forfeited the tournament)")
            lines.append(f"🎁 <b>M{m['no']}</b> · {esc(_tname(t, win))} beat {esc(tm['name'])} "
                         f"({'match stopped, ' if was in ('lineup', 'live') else ''}free win)")
            if m.get("stage", "group") == "playoff":
                playoff.append(m)
            elif m.get("stage", "group") == "group" and m.get("group") not in groups_hit:
                groups_hit.append(m["group"])
    _save()
    text = (head(f"🚫 {esc(tm['name']).upper()} · FORFEIT") +
            f"{esc(tm['name'])} <code>{esc(tm['code'])}</code> has left <b>{esc(t['name'])}</b>.\n{B.LINE}\n" +
            ("\n".join(lines) if lines else "No unplayed matches were left."))
    for g in groups_hit:
        text += f"\n\n📊 <b>GROUP {esc(g)}</b>\n" + table_text(t, "group", only=g)
    last = next((m for m in reversed(t["matches"]) if m["status"] == "done" and m.get("stage", "group") == "group"), None)
    if _group_stage_over(t) and last:
        text += (f"\n{B.LINE}\n🏆 <b>Group stage complete!</b>\n" +
                 f"👑 {B.link(t['host_id'], t['host_name'])}: send <b>/endgroupstage</b> to choose who qualifies.")
    for chat in dict.fromkeys([t["home"], q.message.chat_id] + venues):
        try:
            await B.say_long(ctx, chat, text)
        except TelegramError:
            pass
    for m in playoff:
        await _progress_playoffs(ctx, t, m)


# ------------------------------------------------------------------ captain forfeit (one match) and /declare
def _side_of_leader(t, m, g, uid):
    """'A' / 'B' when this user is that team's captain in the running match (or its tournament captain)."""
    for s, key in (("A", "a"), ("B", "b")):
        if uid == g.captains.get(s) or uid == t["teams"][m[key]].get("cap"):
            return s
    return None


async def _captain_forfeit(update, g, t, m):
    msg, user = update.message, update.effective_user
    side = _side_of_leader(t, m, g, user.id)
    if not side:
        await msg.reply_text("Only a team's captain can forfeit this match. "
                             "(The tournament host removes a team from the whole tournament with /forfeit [Team_Code].)")
        return
    mine, opp = t["teams"][m["a" if side == "A" else "b"]], t["teams"][m["b" if side == "A" else "a"]]
    await _reply_kb(msg, f"⚠️ <b>{esc(user.full_name)}</b>, forfeit <b>M{m['no']}</b> for <b>{esc(mine['name'])}</b>?\n"
                         f"{B.LINE}\n🏆 <b>{esc(opp['name'])}</b> will win by walkover and {esc(mine['name'])} lose this match.\n"
                         "This can't be undone.",
                    kb([[btn("✅ Yes, forfeit", f"mf:yes:{m['no']}:{side}"), btn("❌ No", f"mf:no:{m['no']}:{side}")]]))


async def _mf_cb(update, ctx):
    q = update.callback_query
    _, ans, no, side = q.data.split(":")
    g = B.tgames.get(q.message.chat_id)
    t = _tour(g.tour[0]) if g and g.tour else None
    m = _match(t, g.tour[1]) if t else None
    if not m or m["no"] != int(no) or m["status"] not in ("live", "lineup"):
        await q.answer("This match is already over.", show_alert=True)
        await _drop(q.message)
        return
    if _side_of_leader(t, m, g, q.from_user.id) != side:
        await q.answer("Only that team's captain can do this.", show_alert=True)
        return
    if ans == "no":
        await q.answer()
        await B.edit_any(q.message, "▶️ <b>Cancelled.</b> The match goes on!")
        return
    await q.answer("Forfeit recorded.")
    await _drop(q.message)
    lk, wk = ("a", "b") if side == "A" else ("b", "a")
    loser, winner = m[lk], m[wk]
    ln, wn = _tname(t, loser), _tname(t, winner)
    bets = await _stop_live(ctx, t, m, "B" if side == "A" else "A")
    why = f"🏳️ <b>{esc(q.from_user.full_name)}</b> forfeited the match for <b>{esc(ln)}</b>." + (f"\n\n{bets}" if bets else "")
    await _award(ctx, t, m, winner, f"{wn} won by walkover ({ln} forfeited the match)", why,
                 [m["venue"], t["home"]])


async def declare_cmd(update, ctx):
    """/declare - the batting side closes its innings on the current score (tournament matches only)."""
    msg, user = update.message, update.effective_user
    g = B.tgames.get(msg.chat_id)
    t = _tour(g.tour[0]) if g and g.tour else None
    m = _match(t, g.tour[1]) if t else None
    if not m:
        return
    if g.state not in B.WAIT_STATES or g.state == "followon":
        await msg.reply_text("There is no innings to declare right now (wait for the ball to finish, or the toss to end).")
        return
    side = g.bat
    tm = t["teams"][m["a" if side == "A" else "b"]]
    if not (user.id == g.captains.get(side) or user.id == tm.get("cap") or _can_edit(t, user.id)):
        await msg.reply_text(f"Only the batting captain, the tournament host or a sudo user can declare for {tm['name']}.")
        return
    await _reply_kb(msg, f"🏳️ Declare <b>{esc(tm['name'])}</b>'s innings?\n{B.LINE}\n"
                         f"📊 {B.score_line(g)}{B.chase_line(g)}\n"
                         "The innings ends <b>right now</b> on this score. Batters who haven't batted will not bat.",
                    kb([[btn("✅ Declare", f"dcl:yes:{m['no']}:{g.innings}"), btn("✖️ Cancel", f"dcl:no:{m['no']}:{g.innings}")]]))


async def _declare_cb(update, ctx):
    q = update.callback_query
    _, ans, no, inn = q.data.split(":")
    g = B.tgames.get(q.message.chat_id)
    t = _tour(g.tour[0]) if g and g.tour else None
    m = _match(t, g.tour[1]) if t else None
    if not m or m["no"] != int(no) or g.innings != int(inn) or g.state not in B.WAIT_STATES or g.state == "followon":
        await q.answer("This is no longer possible.", show_alert=True)
        await _drop(q.message)
        return
    tm = t["teams"][m["a" if g.bat == "A" else "b"]]
    uid = q.from_user.id
    if not (uid == g.captains.get(g.bat) or uid == tm.get("cap") or _can_edit(t, uid)):
        await q.answer("Only the batting captain, the host or a sudo user can do this.", show_alert=True)
        return
    if ans == "no":
        await q.answer()
        await B.edit_any(q.message, "▶️ <b>Cancelled.</b> The innings goes on!")
        return
    await q.answer("Innings declared.")
    B.cancel_jobs(ctx, f"tmove:{g.chat_id}")  # stop the clock; a late tick must not touch the match
    g.seq += 1
    B._drop_warn(ctx, g)
    g.state = "busy"
    await B.sweep(ctx, g.chat_id)
    await _drop(q.message)
    await B.say(ctx, g.chat_id, f"🏳️ <b>INNINGS DECLARED</b>\n{B.LINE}\n"
                                f"{B.team_label(g, g.bat)} closed their innings on <b>{g.score}/{g.wkts}</b> "
                                f"({g.balls // 6}.{g.balls % 6} ov), declared by {esc(q.from_user.full_name)}.")
    await B.end_innings(ctx, g)


# ------------------------------------------------------------------ /delteam
def _delteam_block(t, tm):
    """Why this team can't be deleted (None = it can)."""
    if t.get("phase") not in ("setup", "group"):
        return "The group stage is over, so a team can't be deleted now. Use /forfeit to take it out instead."
    if _team_busy(t, tm["id"]):
        return f"🔴 <b>{esc(tm['name'])}</b> are in a match right now. Let it finish (or stop it with /endgame) first."
    if any(m["status"] == "done" and tm["id"] in (m["a"], m["b"]) for m in t["matches"]):
        return (f"<b>{esc(tm['name'])}</b> have already played. Deleting them would wipe real results from the "
                "points table. Use <code>/forfeit</code> to remove them and give their opponents free wins.")
    return None


async def delteam_cmd(update, ctx):
    """/delteam [Team Name or Code] - deletes a team and its unplayed fixtures (host / sudo only)."""
    msg = update.message
    usage = "Usage: <code>/delteam [Team Name or Code]</code>"
    t, tm, rest, err = _locate(update, ctx.args)
    if err:
        await _reply(msg, err + "\n\n" + usage)
        return
    if not _can_edit(t, update.effective_user.id):
        await msg.reply_text("Only the tournament host, a sudo user or the owner can delete a team.")
        return
    why = _delteam_block(t, tm)
    if why:
        await _reply(msg, why)
        return
    n = sum(1 for m in t["matches"] if tm["id"] in (m["a"], m["b"]))
    await _reply_kb(msg, f"⚠️ Delete <b>{esc(tm['name'])}</b> <code>{esc(tm['code'])}</code> from <b>{esc(t['name'])}</b>?\n{B.LINE}\n"
                      f"👥 Its {len(tm['players'])} squad players are removed from the team.\n"
                      f"📅 <b>{n}</b> unplayed fixture(s) with this team are deleted (match numbers keep their gaps).\n"
                      "This can't be undone.", kb([[btn("✅ Yes, delete", f"tour:dt:{t['id']}:{tm['id']}"),
                                                             btn("❌ No", f"tour:dtn:{t['id']}:{tm['id']}")]]))


async def _delteam_cb(q, ctx, p):
    t = _tour(p[2]) if len(p) > 3 else None
    tm = t["teams"].get(p[3]) if t else None
    if not t or not tm:
        await q.answer("That team no longer exists.", show_alert=True)
        return
    if not _can_edit(t, q.from_user.id):
        await q.answer("Only the tournament host or a sudo user can do this.", show_alert=True)
        return
    if p[1] == "dtn":
        await q.answer()
        await B.edit_any(q.message, "👍 Cancelled.")
        return
    why = _delteam_block(t, tm)
    if why:
        await q.answer(re.sub(r"<[^>]+>", "", why)[:190], show_alert=True)
        return
    await q.answer("Team deleted.")
    tid = tm["id"]
    gone = {m["no"] for m in t["matches"] if tid in (m["a"], m["b"])}
    t["matches"] = [m for m in t["matches"] if m["no"] not in gone]
    for k in [k for k in PICK if k[0] == t["id"] and k[1] in gone]:
        PICK.pop(k, None)
    for ids in t.get("groups", {}).values():
        if tid in ids:
            ids.remove(tid)
    t["groups"] = {g: ids for g, ids in t.get("groups", {}).items() if ids}
    t["teams"].pop(tid, None)
    if t.get("phase") == "group":
        t["n"] = len(t["teams"])
    _save()
    text = (f"🗑 <b>{esc(tm['name'])}</b> <code>{esc(tm['code'])}</code> was deleted from <b>{esc(t['name'])}</b>.\n"
            f"📅 {len(gone)} fixture(s) removed · {len(t['teams'])} teams left.")
    if t.get("phase") == "setup":
        text += f"\nAdd a replacement with <code>/addteam [Team Name]</code> ({len(t['teams'])}/{t['n']} teams)."
    elif _group_stage_over(t):
        text += f"\n🏆 Group stage complete! {B.link(t['host_id'], t['host_name'])}: send <b>/endgroupstage</b>."
    await B.edit_any(q.message, text)
    if q.message.chat_id != t["home"]:
        await B.say_long(ctx, t["home"], text)


async def _squadsize_hook(update, ctx):
    """/squadsize [Tournament Name or Code] [number]. The auction module also owns this command and
    only knows auctions, so when the name or code belongs to a tournament it is handled here and the
    auction module is stopped (no more "NO SAVED TOURNAMENT" reply). Anything else is left to it."""
    msg, user = update.effective_message, update.effective_user
    if not msg or not user or not ctx.args or not ctx.args[-1].isdigit():
        return
    key = " ".join(ctx.args[:-1]).strip()
    cands = _candidates(update)
    if key:
        if _match_tours(key, _all_tours()):  # any tournament, whichever group this is sent in
            try:
                await setsquadsize_cmd(update, ctx)
            except Exception:
                logging.exception("[tournament] /squadsize failed")
            raise ApplicationHandlerStop  # always keep the auction module from answering a tournament name
        return
    if len(cands) == 1:  # no name given: quietly copy the number to the only tournament of this group
        t, n = cands[0], int(ctx.args[-1])
        if _can_edit(t, user.id) and max(2, t["rules"]["playing"]) <= n <= 50:
            t["rules"]["squad_max"] = n
            _save()


async def setsquadsize_cmd(update, ctx):
    """/setsquadsize [Tournament Name or Initials] [number] - the most players one team may have."""
    msg, user = update.message, update.effective_user
    usage = ("Usage: <code>/setsquadsize [Tournament Name or Code] [number]</code>, e.g. <code>/setsquadsize MCL 14</code>\nSee the codes with /tours.\n"
             "Captain and vice-captain count in the squad. Inside the tournament's group the name can be left out.")
    args = list(ctx.args)
    if not args or not args[-1].isdigit():
        await _reply(msg, usage)
        return
    n, key = int(args[-1]), " ".join(args[:-1]).strip()
    cands = _candidates(update)
    if key:
        hit = _match_tours(key, cands) or _match_tours(key, _all_tours())
    else:
        here = _here(update)
        hit = here[:1] if here else (cands if len(cands) == 1 else [])
    if not hit:
        await _reply(msg, "I couldn't find that tournament. Use its name or code (see /tours).\n\n" + usage)
        return
    t = hit[0]
    if not _can_edit(t, user.id):
        await msg.reply_text("Only the host, a sudo user or the owner can change the squad size.")
        return
    lo = max(2, t["rules"]["playing"])
    if not lo <= n <= 50:
        await msg.reply_text(f"Send a number between {lo} and 50 (a team needs at least its playing XI of {t['rules']['playing']}).")
        return
    t["rules"]["squad_max"] = n
    _save()
    over = [f"{tm['name']} ({len(tm['players'])})" for tm in t["teams"].values() if len(tm["players"]) > n]
    text = (head("👥 SQUAD SIZE SET") + f"🏆 <b>{esc(t['name'])}</b>\n"
            f"👥 Squad limit: <b>{n}</b> per team (captain and vice-captain included)")
    if over:
        text += "\n\n⚠️ Over the limit, remove players with /removesquad: " + esc(", ".join(over))
    await B.say_long(ctx, update.effective_chat.id, text)


# ------------------------------------------------------------------ /syncsquad
def _sync_team(t, tm, src):
    """Make tournament team `tm` match the saved auction squad `src`. Returns (error, added, removed, skipped)."""
    taken = {p["uid"]: team["name"] for team in t["teams"].values() if team is not tm for p in team["players"]}
    new, skipped = [], []
    for p in src["players"]:
        if any(q["uid"] == p["uid"] for q in new):
            continue
        if p["uid"] in taken:
            skipped.append(f"{p['name']} (in {taken[p['uid']]})")
            continue
        new.append(dict(p))
    if len(new) > _smax(t):
        return f"the auction squad has {len(new)} players but this tournament's squad limit is {_smax(t)}", [], [], []
    before = {p["uid"]: p["name"] for p in tm["players"]}
    after = {p["uid"] for p in new}
    added = [p["name"] for p in new if p["uid"] not in before]
    removed = [n for u, n in before.items() if u not in after]
    uids = [p["uid"] for p in new]
    tm["players"] = new
    tm["cap"] = src["cap"] if src["cap"] in uids else (uids[0] if uids else None)
    tm["vc"] = src["vc"] if src["vc"] in uids and src["vc"] != tm["cap"] else \
        next((u for u in uids if u != tm["cap"]), None)
    _order_squad(tm)
    tm["auc_fp"] = _fp(src)
    return None, added, removed, skipped


def _fp(src):
    """A fingerprint of a saved auction squad: captain, vice-captain and who is in it."""
    return repr((src["cap"], src["vc"], sorted(p["uid"] for p in src["players"])))


def _auto_sync(t):
    """Auction -> tournament. When a team's saved auction squad has changed since the last time the two
    matched, the auction squad is copied over (the auction wins). Squads the auction did not change keep
    whatever was done to them in the tournament. Never touches a team that is in a match."""
    try:
        squads, _raw = auction_squads()
    except Exception as e:
        print("[tournament] auto-sync could not read the auction squads:", e)
        return
    by_name = {s_["name"].lower(): s_ for s_ in squads}
    dirty = False
    for tm in t["teams"].values():
        src = by_name.get(tm["name"].lower())
        if not src:
            continue
        fp = _fp(src)
        if tm.get("auc_fp") is None:  # first look: remember the auction squad, change nothing
            tm["auc_fp"], dirty = fp, True
        elif tm["auc_fp"] != fp and not _team_busy(t, tm["id"]):
            err, _a, _r, _s = _sync_team(t, tm, src)
            if err:
                print("[tournament] auto-sync skipped", tm["name"], err)
            else:
                dirty = True
    if dirty:
        _save()


async def syncsquad_cmd(update, ctx):
    """/syncsquad [Team Name or Code | all] - copy the saved auction squad over the tournament team."""
    msg, user = update.message, update.effective_user
    usage = ("Usage: <code>/syncsquad [Team Name or Code]</code> or <code>/syncsquad all</code>\n"
             "Makes the tournament squad (captain, vice-captain and players) the same as the saved auction squad.")
    if not ctx.args:
        await _reply(msg, usage)
        return
    everyone = " ".join(ctx.args).strip().lower() == "all"
    if everyone:
        t = _read_tour(update)
        if not t:
            await msg.reply_text("I couldn't tell which tournament. Use this in its group.")
            return
        teams = list(t["teams"].values())
    else:
        t, tm, _, err = _locate(update, list(ctx.args))
        if err:
            await _reply(msg, err + "\n\n" + usage)
            return
        teams = [tm]
    if not _can_edit(t, user.id):
        await msg.reply_text("Only the host, a sudo user or the owner can sync squads.")
        return
    squads, _raw = auction_squads()
    by_name = {s_["name"].lower(): s_ for s_ in squads}
    out = []
    for tm in teams:
        src = by_name.get(tm["name"].lower())
        if not src:
            out.append(f"⚠️ <b>{esc(tm['name'])}</b>: no saved auction squad with this name")
            continue
        if _team_busy(t, tm["id"]):
            out.append(f"⏳ <b>{esc(tm['name'])}</b>: in a match right now, try again after it")
            continue
        err, added, removed, skipped = _sync_team(t, tm, src)
        if err:
            out.append(f"❌ <b>{esc(tm['name'])}</b>: {esc(err)}")
            continue
        line = f"✅ <b>{esc(tm['name'])}</b> · {len(tm['players'])}/{_smax(t)} players"
        if added:
            line += f"\n   ➕ {esc(', '.join(added))}"
        if removed:
            line += f"\n   ➖ {esc(', '.join(removed))}"
        if skipped:
            line += f"\n   ⚠️ skipped: {esc(', '.join(skipped))}"
        if not (added or removed or skipped):
            line += " · already the same"
        out.append(line)
    _save()
    await B.say_long(ctx, update.effective_chat.id, head("🔄 SQUAD SYNC") + "\n".join(out))


# ------------------------------------------------------------------ /toursquad  /squad
LIVE_NAME = {}  # uid -> (checked at, "@username" or full name), asked from Telegram itself
LIVE_TTL = 600


def _shown(p):
    """What /squad prints for a player: the @username Telegram reports now, else the newest @username
    the bot has seen for that id (a person who changed username has several), else the stored name."""
    live = LIVE_NAME.get(p["uid"])
    if live and live[1]:
        return live[1]
    newest = None
    for un, v in B.known_unames.items():  # later entries are newer
        if v[0] == p["uid"]:
            newest = un
    return "@" + newest if newest else p["name"]


async def _live_uids(ctx, uids):
    """Ask Telegram for these players' current usernames (cached 10 minutes), 25 at a time."""
    now = time.time()
    todo = [u for u in dict.fromkeys(uids)
            if u > 0 and now - LIVE_NAME.get(u, (0, None))[0] > LIVE_TTL]

    async def one(uid):
        val = None
        try:
            ch = await ctx.bot.get_chat(uid)
            val = ("@" + ch.username) if getattr(ch, "username", None) else (ch.full_name or None)
        except Exception:
            pass
        LIVE_NAME[uid] = (now, val)

    for i in range(0, len(todo), 25):
        await asyncio.gather(*(one(u) for u in todo[i:i + 25]))
        if i + 25 < len(todo):
            await asyncio.sleep(1)


async def _live_names(ctx, tm):
    await _live_uids(ctx, [p["uid"] for p in tm["players"]])


def _squad_text(t, tm):
    _order_squad(tm)
    cap, vc = tm.get("cap"), tm.get("vc")
    lines = [f"🪪 <b>SQUAD - {esc(tm['name'])} ({esc(tm['code'])})</b>",
             f"🏆 Tour: <b>{esc(t['name'])}</b>"]
    if tm.get("group"):
        lines.append(f"🧩 Group: <b>{esc(tm['group'])}</b>")
    lines += ["", f"👥 Players: <b>{len(tm['players'])}/{_smax(t)}</b>"]
    for n, p in enumerate(tm["players"], 1):
        tag = " 🧢" if p["uid"] == cap else (" 🏅" if p["uid"] == vc else "")
        lines.append(f"  {n:02d}. {_lk(p["uid"], _shown(p))}{tag}")
    if not tm["players"]:
        lines.append("  No players yet.")
    lines += ["", "🧢 Captain  ·  🏅 Vice-captain"]
    return "\n".join(lines)


def _team_block(t, tm, n):
    _order_squad(tm)
    cap, vc = tm.get("cap"), tm.get("vc")
    lines = [f"<b>{n:02d}. {esc(tm['name'])}</b> (<code>{esc(tm['code'])}</code>)"
             + (f" · Group {esc(tm['group'])}" if tm.get("group") else "")
             + f" · 👥 {len(tm['players'])}/{_smax(t)}"]
    for k, p in enumerate(tm["players"], 1):
        tag = " 🧢" if p["uid"] == cap else (" 🏅" if p["uid"] == vc else "")
        lines.append(f"  {k:02d}. {_lk(p["uid"], _shown(p))}{tag}")
    if not tm["players"]:
        lines.append("  No players yet.")
    return "\n".join(lines)


async def squad_cmd(update, ctx):
    """/squad: whatever goes wrong inside, the user gets an answer and the traceback goes to the log."""
    try:
        await _squad_cmd(update, ctx)
    except Exception:
        logging.getLogger("cricket").exception("/squad failed")
        try:
            await update.message.reply_text("⚠️ I couldn't show that squad just now. Please try /squad again.")
        except Exception:
            pass


async def _squad_cmd(update, ctx):
    """/squad [Team Name or Code] - the squad of a tournament team, with its logo.
    /squad alone shows the squads of every team in the tournament. """
    msg, chat = update.message, update.effective_chat.id
    if not DB["items"]:
        await msg.reply_text("There is no tournament yet.")
        return
    if not ctx.args:
        t = _running_tour(update)
        if not t:
            await msg.reply_text(NO_TOUR)
            return
        if not t["teams"]:
            await msg.reply_text("No teams have been added to this tournament yet.")
            return
        text, markup = _teams_screen(t)
        await msg.reply_text(text, parse_mode=B.HTML, reply_markup=markup)
        return
    t, tm, _, err = _locate(update, list(ctx.args))
    if err:
        await _reply(msg, "I couldn't find that team. Use its exact name or code (see /toursquad).")
        return
    await _send_squad(ctx, chat, t, tm)


def _my_team(update):
    """-> (tournament, the sender's team) from this venue (any tournament in a DM), or (None, None)."""
    uid = update.effective_user.id
    for t in (_here(update) if _in_group(update) else _candidates(update)):
        _auto_sync(t)
        tm = _team_of_uid(t, uid) or next((x for x in t["teams"].values() if _is_lead(x, uid)), None)
        if tm:
            return t, tm
    return None, None


async def mysquad_cmd(update, ctx):
    """/mysquad - the squad of the sender's own team."""
    t, tm = _my_team(update)
    if not tm:
        await update.message.reply_text("You are not in any team of this tournament.")
        return
    await _send_squad(ctx, update.effective_chat.id, t, tm)


async def _fresh_names(ctx, t, tm):
    """Auction sync + live @usernames for a squad. Each step is optional: if it fails or Telegram is slow
    (more than 4 s) the squad is shown with the names the bot already has instead of not at all."""
    try:
        _auto_sync(t)
    except Exception:
        logging.getLogger("cricket").exception("squad auto-sync failed")
    try:
        await asyncio.wait_for(_live_names(ctx, tm), 4)
    except Exception:
        pass


def _squad_text_safe(t, tm):
    try:
        return _squad_text(t, tm)
    except Exception:
        logging.getLogger("cricket").exception("squad text failed")
        rows = [f"  {n:02d}. {_lk(p.get('uid', 0), p.get('name', '?'))}" for n, p in enumerate(tm.get("players", []), 1)]
        return (f"🪪 <b>SQUAD - {esc(tm['name'])} ({esc(tm.get('code', ''))})</b>\n🏆 Tour: <b>{esc(t['name'])}</b>\n\n"
                + ("\n".join(rows) or "  No players yet."))


def _squad_pic(tm):
    """The team's own logo, else a picture saved with /addfile squad."""
    if tm.get("logo"):
        return tm["logo"]
    files = getattr(B, "MEDIA", {}).get("squad_default")
    return random.choice(files) if files else None


async def _send_squad(ctx, chat, t, tm, markup=None):
    await _fresh_names(ctx, t, tm)
    text = _squad_text_safe(t, tm)
    close = markup or kb([[btn("✖ Close", "tour:close")]])
    sent = False
    val = _squad_pic(tm)
    if val and ":" in val:
        kind, fid = val.split(":", 1)
        send = {"photo": ctx.bot.send_photo, "video": ctx.bot.send_video,
                "animation": ctx.bot.send_animation,
                "document": ctx.bot.send_document}.get(kind)
        if send:
            try:
                if _plain_len(text) <= 1000:  # a caption holds 1024 visible characters: the whole squad fits under the logo
                    await send(chat, fid, caption=text, parse_mode=B.HTML, reply_markup=close)
                else:
                    await send(chat, fid)
                    await ctx.bot.send_message(chat, text, parse_mode=B.HTML, reply_markup=close)
                sent = True
            except TelegramError as e:
                print("[tournament] squad logo send failed:", kind, e)
        else:
            print("[tournament] unknown logo kind:", kind)
    elif val:
        print("[tournament] bad logo value:", str(val)[:30])
    if not sent:
        await ctx.bot.send_message(chat, text, parse_mode=B.HTML, reply_markup=close)


def _teams_screen(t, back=False):
    """One full-width button per team of a tournament, with its full name; tapping it shows that squad in this same message."""
    tag = "b" if back else "n"
    buttons = [btn(f"👥 {tm['name']}", f"tsq:s:{t['id']}:{key}:{tag}") for key, tm in t["teams"].items()]
    rows = [[b] for b in buttons]  # one team per row, so long names stay readable
    if back:
        rows.append([btn("◀️ All tours", "tsq:list")])
    rows.append([btn("✖ Close", "tour:close")])
    note = "Pick a team 👇" if buttons else "No teams have been added yet."
    return (head("👥 TOURNAMENT SQUADS") + f"🏆 <b>{esc(t['name'])}</b>\n"
            f"🔑 Code: <code>{esc(_tcode_show(t))}</code>\n{note}"), kb(rows)


def _tours_screen():
    tours = sorted((t for t in DB["items"].values() if not t.get("dummy")), key=lambda t: -t["id"])
    if not tours:
        return "There is no tournament yet.", None
    rows = [[btn(f"🏆 {_tcode(t)} · {t['name'][:26]}", f"tsq:t:{t['id']}")] for t in tours[:50]]
    rows.append([btn("✖ Close", "tour:close")])
    lines = [f"🏆 <b>{esc(t['name'])}</b>\n      🔑 Code: <code>{esc(_tcode_show(t))}</code>" for t in tours[:50]]
    return (head("🏆 ALL TOURNAMENTS") + "\n".join(lines) + "\n\nPick one to see its squads 👇"), kb(rows)


async def tours_cmd(update, ctx):
    """/tours - every tournament, in any chat; buttons lead to its squads."""
    text, markup = _tours_screen()
    await update.message.reply_text(text, parse_mode=B.HTML, reply_markup=markup)


async def _tsq_cb(update, ctx):
    q = update.callback_query
    p = q.data.split(":")
    if p[1] == "list":
        await q.answer()
        await B.edit_any(q.message, *_tours_screen())
        return
    t = _tour(int(p[2]))
    tm = t["teams"].get(p[3]) if t and p[1] == "s" else None
    if not t or (p[1] == "s" and not tm):
        await q.answer("That is no longer available.", show_alert=True)
        return
    await q.answer()
    if p[1] == "t":
        await B.edit_any(q.message, *_teams_screen(t, back=True))
    elif p[1] == "b":  # back from a squad to the team buttons
        text, markup = _teams_screen(t, back=(len(p) > 3 and p[3] == "b"))
        if q.message.text is None:  # leaving a squad picture: show the list as a fresh text message
            await ctx.bot.send_message(q.message.chat.id, text, parse_mode=B.HTML, reply_markup=markup)
            await _drop(q.message)
        else:
            await B.edit_any(q.message, text, markup)
    else:  # the same message turns into the squad, with a Back button
        await _fresh_names(ctx, t, tm)
        via = p[4] if len(p) > 4 else "n"
        back = kb([[btn("◀️ Back", f"tsq:b:{t['id']}:{via}")]])
        if _squad_pic(tm):  # a text message can't simply become a picture: replace it
            await _send_squad(ctx, q.message.chat.id, t, tm, back)
            await _drop(q.message)
        else:
            await B.edit_any(q.message, _squad_text_safe(t, tm), back)


async def toursquad_cmd(update, ctx):
    """/toursquad - every team in the tournament of this group."""
    t = _running_tour(update)
    if not t:
        await update.message.reply_text(NO_TOUR)
        return
    _auto_sync(t)
    teams = list(t["teams"].values())
    if not teams:
        await update.message.reply_text("No teams have been added to this tournament yet.")
        return
    lines = [f"🏆 <b>{esc(t['name'])}</b>", f"👥 Teams: <b>{len(teams)}</b>", ""]
    for n, tm in enumerate(teams, 1):
        cap = _pname(tm, tm.get("cap"))
        lines.append(f"<b>{n:02d}. {esc(tm['name'])}</b> (<code>{esc(tm['code'])}</code>)"
                     + (f" · Group {esc(tm['group'])}" if tm.get("group") else ""))
        lines.append(f"      👤 {len(tm['players'])} players · 🧢 {esc(cap or '—')}")
    lines += ["", "Use <code>/squad [Team Name or Code]</code> for a full squad, e.g. <code>/squad "
              + esc(teams[0]["code"]) + "</code>"]
    await B.say_long(ctx, update.effective_chat.id, head("🏆 TOURNAMENT TEAMS") + "\n".join(lines))


# ------------------------------------------------------------------ records, caps, MVP
def _card_of(g, side):
    out = []
    for u in g.teams[side]:
        p = g.players[u]
        out.append({"uid": p.uid, "name": p.name, "runs": p.runs, "balls": p.balls, "fours": p.fours,
                    "sixes": p.sixes, "wkts": p.wickets, "bb": p.balls_bowled, "rc": p.runs_conceded,
                    "bat": bool(p.batted)})
    return out


def _card_line(p):
    bat = f"<b>{p['runs']}</b> ({p['balls']})" if p["bat"] else "DNB"
    bowl = f" · 🎯 {p['wkts']}/{p['rc']} ({p['bb'] // 6}.{p['bb'] % 6})" if p["bb"] else ""
    return f"• {esc(p['name'])} — {bat}{bowl}"


def scorecard_text(t, m):
    r, c = m["res"], m.get("card")
    lines = [f"<b>M{m['no']} · {mtitle(m)}</b>"]
    for key, icon in (("a", "🔴"), ("b", "🔵")):
        s = r[key]
        if r.get("test"):
            lines.append(f"{icon} <b>{esc(_tname(t, m[key]))}</b> · {s['score']} ({esc(s.get('detail', ''))})")
        else:
            lines.append(f"{icon} <b>{esc(_tname(t, m[key]))}</b> · {s['score']}/{s['wkts']} "
                         f"({s['balls'] // 6}.{s['balls'] % 6} ov)")
        if c:
            lines += [_card_line(p) for p in c[key]]
    lines.append(f"{'🏆' if r['winner'] else '🤝'} <b>{esc(r['text'])}</b>")
    if c and c.get("potm_name"):
        lines.append(f"🏅 Player of the Match: {esc(c['potm_name'])}")
    if not c:
        lines.append("<i>(walkover — the match was not played)</i>" if r.get("walkover")
                     else "<i>(no detailed scorecard was saved for this match)</i>")
    return "\n".join(lines)


def player_totals(t):
    agg = {}
    for m in t["matches"]:
        if m["status"] != "done" or not m.get("card"):
            continue
        for key in ("a", "b"):
            for p in m["card"][key]:
                a = agg.setdefault(p["uid"], {"uid": p["uid"], "name": p["name"], "tid": m[key], "m": 0,
                                              "inn": 0, "runs": 0, "balls": 0, "fours": 0, "sixes": 0,
                                              "hs": 0, "wkts": 0, "bb": 0, "rc": 0, "bw": 0, "br": 0,
                                              "potm": 0})
                a["name"], a["m"] = p["name"], a["m"] + 1
                a["inn"] += int(p["bat"])
                for k in ("runs", "balls", "fours", "sixes", "wkts", "bb", "rc"):
                    a[k] += p[k]
                a["hs"] = max(a["hs"], p["runs"])
                if p["wkts"] > a["bw"] or (p["wkts"] and p["wkts"] == a["bw"] and p["rc"] < a["br"]):
                    a["bw"], a["br"] = p["wkts"], p["rc"]
        pu = m["card"].get("potm")
        if pu in agg:
            agg[pu]["potm"] += 1
    # runs / wickets the host added by hand (/addtourruns, /addtourwicket), e.g. for a player who switched accounts
    for key, adj in (t.get("adj") or {}).items():
        try:
            uid = int(key)
        except (TypeError, ValueError):
            continue
        if not adj.get("runs") and not adj.get("wkts"):
            continue
        a = agg.setdefault(uid, {"uid": uid, "name": adj.get("name", f"Player {uid}"), "tid": adj["tid"], "m": 0,
                                "inn": 0, "runs": 0, "balls": 0, "fours": 0, "sixes": 0,
                                "hs": 0, "wkts": 0, "bb": 0, "rc": 0, "bw": 0, "br": 0,
                                "potm": 0})
        a["runs"] = max(0, a["runs"] + int(adj.get("runs", 0)))
        a["wkts"] = max(0, a["wkts"] + int(adj.get("wkts", 0)))
        a["hs"] = max(a["hs"], a["runs"] if not a["m"] else 0)
    return agg


def mvp_points(a):
    return a["runs"] + a["fours"] + 2 * a["sixes"] + 20 * a["wkts"] + 25 * a["potm"]


def _code_of(t, a):
    return esc(t["teams"][a["tid"]]["code"])


def _plink(a):
    """Blue, bold player name: tapping it opens the player's profile."""
    uid = a.get("uid")
    if isinstance(uid, int) and uid > 0:
        return f'<a href="tg://user?id={uid}"><b>{esc(a["name"])}</b></a>'
    return f'<b>{esc(a["name"])}</b>'


def orange_text(t, n=5):
    rows = sorted((a for a in player_totals(t).values() if a["runs"] > 0),
                  key=lambda a: (-a["runs"], a["balls"]))[:n]
    if not rows:
        return None
    cards = []
    for i, a in enumerate(rows):
        sr = a["runs"] * 100 / a["balls"] if a["balls"] else 0
        crown = "  👑 <i>Orange Cap</i>" if i == 0 else ""
        cards.append(quote(
            f"{MEDALS[i]} {_plink(a)}  <code>{_code_of(t, a)}</code>{crown}\n"
            f"🏏 <b>{a['runs']}</b> runs  ·  📅 {a['inn']} inn\n"
            f"🔝 HS <b>{a['hs']}</b>  ·  ⚡ SR <b>{sr:.1f}</b>"))
    return "\n".join(cards)


def purple_text(t, n=5):
    rows = sorted((a for a in player_totals(t).values() if a["wkts"] > 0),
                  key=lambda a: (-a["wkts"], a["rc"], a["bb"]))[:n]
    if not rows:
        return None
    cards = []
    for i, a in enumerate(rows):
        eco = a["rc"] * 6 / a["bb"] if a["bb"] else 0
        crown = "  👑 <i>Purple Cap</i>" if i == 0 else ""
        cards.append(quote(
            f"{MEDALS[i]} {_plink(a)}  <code>{_code_of(t, a)}</code>{crown}\n"
            f"🎯 <b>{a['wkts']}</b> wickets  ·  ⏱ {a['bb'] // 6}.{a['bb'] % 6} ov\n"
            f"💎 Eco <b>{eco:.2f}</b>  ·  ⭐ Best <b>{a['bw']}/{a['br']}</b>"))
    return "\n".join(cards)


MVP_QUOTES = [
    "Form is temporary, class is permanent.",
    "Champions are made when the pressure is highest.",
    "Every great innings starts with a single run.",
    "Numbers tell the story, legends write it.",
    "Wickets win matches, runs win hearts, MVPs win both.",
    "The crown is heavy, but the grind is heavier.",
    "Don't chase the spotlight, earn it every over.",
    "Greatness is a habit, not a moment.",
]


def mvp_text(t, n=5):
    rows = sorted((a for a in player_totals(t).values() if mvp_points(a) > 0),
                  key=lambda a: (-mvp_points(a), -a["wkts"], -a["runs"]))[:n]
    if not rows:
        return None
    cards = []
    for i, a in enumerate(rows):
        crown = "  👑 <i>MVP</i>" if i == 0 else ""
        cards.append(quote(
            f"{MEDALS[i]} {_plink(a)}  <code>{_code_of(t, a)}</code>{crown}\n"
            f"⭐ <b>{mvp_points(a)}</b> points\n"
            f"🏏 <b>{a['runs']}</b> runs  ·  🎯 <b>{a['wkts']}</b> wkts  ·  🏅 <b>{a['potm']}</b> POTM"))
    return "\n".join(cards)


def _board_rows(t, kind, n=10):
    """Top-n rows for the Purple Cap / Orange Cap / Best Players posters (graphics.py)."""
    tot = player_totals(t).values()
    if kind == "orange":
        top = sorted((a for a in tot if a["runs"] > 0), key=lambda a: (-a["runs"], a["balls"]))[:n]
        mk = lambda a: [a["m"], a["hs"], f"{a['runs'] * 100 / a['balls']:.1f}" if a["balls"] else "0.0", a["runs"]]
    elif kind == "purple":
        top = sorted((a for a in tot if a["wkts"] > 0), key=lambda a: (-a["wkts"], a["rc"], a["bb"]))[:n]
        mk = lambda a: [a["m"], f"{a['bw']}/{a['br']}", f"{a['rc'] * 6 / a['bb']:.2f}" if a["bb"] else "0.00", a["wkts"]]
    else:
        top = sorted((a for a in tot if mvp_points(a) > 0),
                     key=lambda a: (-mvp_points(a), -a["wkts"], -a["runs"]))[:n]
        mk = lambda a: [a["runs"], a["wkts"], a["potm"], mvp_points(a)]
    return [{"name": a["name"], "team": _tname(t, a["tid"]), "v": mk(a)} for a in top]


def _fit_caption(text, limit=1024):
    """Telegram captions hold 1024 visible characters: drop cards from the end of the list until it fits."""
    vis = lambda x: len(re.sub(r"<[^>]+>", "", html.unescape(x)))
    if vis(text) <= limit:
        return text
    parts = text.split("</blockquote>")
    while len(parts) > 2 and vis("</blockquote>".join(parts)) > limit:
        parts.pop(-2)  # keep the last part (the closing note / quote), drop a card before it
    out = "</blockquote>".join(parts)
    return out if vis(out) <= limit else re.sub(r"<[^>]+>", "", out)[:limit]


async def _send_board_pic(msg, t, kind, caption) -> bool:
    """Reply with the Matrix Cricket Bot leaderboard poster + the text as its caption; False if it failed."""
    try:
        import graphics as lc
        rows = _board_rows(t, kind)
        played = sum(1 for m in t["matches"] if m["status"] == "done")
        png = await asyncio.to_thread(lc.board_png, kind, t["name"], played, rows)
        await B._retry(msg.reply_photo, png, caption=_fit_caption(caption), parse_mode=B.HTML)
        return True
    except Exception:
        logging.getLogger("cricket").exception("leaderboard poster failed")
        return False


async def _stat_cmd(update, ctx, title, fn, foot="", key=None, board=None):
    t = _running_tour(update) or next((x for x, _ in _linked(update.effective_chat.id)), None)
    if not t:
        await update.message.reply_text(NO_TOUR)
        return
    body = fn(t)
    if not body:
        await update.message.reply_text("No matches have been completed yet.")
        return
    text = head(f"{title} · {esc(t['name']).upper()}") + body + foot
    # No generated poster any more: the image/GIF/video saved with /addfile (tourpurple / tourorange / tourmvp)
    # goes out with the ranking as its caption, in ONE message. No saved file: the ranking goes out as text.
    if key and getattr(B, "MEDIA", {}).get(key):
        try:
            if _plain_len(text) <= 1024:  # fits: image + ranking in one message, nothing cut
                await B.say_media(ctx, update.effective_chat.id, key, text)
            else:  # too long for a caption: the image on its own, then the full ranking (never trimmed)
                await B.say_media(ctx, update.effective_chat.id, key, f"<b>{fancy(title.split(' ', 1)[1])}</b>")
                await _reply(update.message, text)
            return
        except TelegramError:
            pass
    await _reply(update.message, text)


async def _add_tour_stat(update, ctx, field, label, cmd):
    """Shared body of /addtourruns and /addtourwicket: host adds (or, with a minus, removes) runs / wickets."""
    msg, user = update.message, update.effective_user
    usage = (f"Usage: <code>/{cmd} [{label}] @player</code>\n"
             f"Or reply to the player's message: <code>/{cmd} [{label}]</code>\n"
             f"Use a minus (<code>-3</code>) to take {label} away again.")
    t = _read_tour(update) or _host_tour(update)
    if not t:
        await msg.reply_text("I couldn't tell which tournament. Use this in its group.")
        return
    if not _can_edit(t, user.id):
        await msg.reply_text(f"Only the tournament host, a co-host, a sudo user or the owner can use /{cmd}.")
        return
    args = list(ctx.args or [])
    idx = next((i for i, a in enumerate(args) if re.fullmatch(r"[+-]?\d{1,4}", a)), None)
    if idx is None:
        await _reply(msg, usage)
        return
    amount = int(args.pop(idx))
    if amount == 0:
        await _reply(msg, usage)
        return
    pool = [p for tm in t["teams"].values() for p in tm["players"]]
    players, errs = await _players_from(ctx, msg, args, pool)
    out = [f"❌ {e}" for e in errs]
    if not players:
        await _reply(msg, ("\n".join(out) + "\n\n" if out else "") + usage)
        return
    adj = t.setdefault("adj", {})
    for uid, name in players:
        tm = _team_of_uid(t, uid)
        if not tm:
            out.append(f"❌ {esc(name)} is not in any squad of this tournament. Add them with /addsquad first.")
            continue
        row = adj.setdefault(str(uid), {"uid": uid, "name": _pname(tm, uid) or name, "tid": tm["id"],
                                        "runs": 0, "wkts": 0})
        row["name"], row["tid"] = _pname(tm, uid) or name, tm["id"]
        row[field] += amount
        tot = player_totals(t).get(uid, {})
        sign = "+" if amount > 0 else ""
        out.append(f"✅ {B.link(uid, row['name'])} <code>{esc(tm['code'])}</code> · <b>{sign}{amount}</b> {label}\n"
                   f"   Now: <b>{tot.get('runs', 0)}</b> runs · <b>{tot.get('wkts', 0)}</b> wickets "
                   f"(host adjustment: {row['runs']:+d} runs, {row['wkts']:+d} wkts)")
    _save()
    await _reply(msg, "\n".join(out))


async def addtourruns_cmd(update, ctx):
    await _add_tour_stat(update, ctx, "runs", "runs", "addtourruns")


async def addtourwicket_cmd(update, ctx):
    await _add_tour_stat(update, ctx, "wkts", "wickets", "addtourwicket")


def _rank(rows, uid):
    return next((i for i, a in enumerate(rows, 1) if a["uid"] == uid), None)


def my_tour_stats_text(t, uid, name):
    """The /mytourstats card of one player in tournament `t` (None if the player is in no team of it)."""
    tm = _team_of_uid(t, uid)
    if not tm:
        return None
    tot = player_totals(t)
    a = tot.get(uid) or {"uid": uid, "m": 0, "inn": 0, "runs": 0, "balls": 0, "fours": 0, "sixes": 0, "hs": 0,
                         "wkts": 0, "bb": 0, "rc": 0, "bw": 0, "br": 0, "potm": 0}
    rows = list(tot.values())
    r_orange = _rank(sorted((x for x in rows if x["runs"] > 0), key=lambda x: (-x["runs"], x["balls"])), uid)
    r_purple = _rank(sorted((x for x in rows if x["wkts"] > 0), key=lambda x: (-x["wkts"], x["rc"], x["bb"])), uid)
    r_mvp = _rank(sorted((x for x in rows if mvp_points(x) > 0),
                         key=lambda x: (-mvp_points(x), -x["wkts"], -x["runs"])), uid)
    tag = lambda r: f"  <i>(#{r})</i>" if r else ""
    sr = a["runs"] * 100 / a["balls"] if a["balls"] else 0.0
    avg = a["runs"] / a["inn"] if a["inn"] else 0.0
    eco = a["rc"] * 6 / a["bb"] if a["bb"] else 0.0
    note = "" if a["m"] else "\n<i>No match played yet in this tournament.</i>"
    return (f"<b>『 🏏 MY TOURNAMENT STATS 』</b>\n{B.LINE}\n"
            f"👤 {B.link(uid, _pname(tm, uid) or name)}\n"
            f"🛡 Team: <b>{esc(tm['name'])}</b> <code>{esc(tm['code'])}</code>\n"
            f"🏆 {esc(t.get('name', 'Tournament'))}\n"
            f"<blockquote>🎮 Matches: <b>{a['m']}</b> · 🌟 POTM: <b>{a['potm']}</b>\n"
            f"⭐ MVP points: <b>{mvp_points(a)}</b>{tag(r_mvp)}</blockquote>\n"
            f"🏏 <b>BATTING</b>\n"
            f"<blockquote>🏅 Runs: <b>{a['runs']}</b>{tag(r_orange)}\n"
            f"🔝 Highest: <b>{a['hs']}</b>\n"
            f"⚖️ Average: <b>{avg:.2f}</b>\n"
            f"⚡ Strike Rate: <b>{sr:.1f}</b>\n"
            f"💣 6s | 4s: <b>{a['sixes']}</b> | <b>{a['fours']}</b></blockquote>\n"
            f"⚾ <b>BOWLING</b>\n"
            f"<blockquote>🎯 Wickets: <b>{a['wkts']}</b>{tag(r_purple)}\n"
            f"🏆 Best: <b>{a['bw']}/{a['br']}</b>\n"
            f"⏱ Overs: <b>{a['bb'] // 6}.{a['bb'] % 6}</b>\n"
            f"📉 Economy: <b>{eco:.2f}</b></blockquote>{note}")


async def mytourstats_cmd(update, ctx):
    """/mytourstats - your stats in the tournament running in this group (reply to someone to see theirs)."""
    msg = update.message
    t = _running_tour(update)
    if not t:
        await msg.reply_text(NO_TOUR)
        return
    rep = msg.reply_to_message
    u = rep.from_user if rep and rep.from_user and not rep.from_user.is_bot else update.effective_user
    text = my_tour_stats_text(t, u.id, u.full_name)
    if not text:
        who = "You are" if u.id == update.effective_user.id else f"{esc(u.full_name)} is"
        await _reply(msg, f"{who} not in any team of <b>{esc(t.get('name', 'this tournament'))}</b>.")
        return
    await _reply(msg, text)


async def orangecap_cmd(update, ctx):
    await _stat_cmd(update, ctx, "🟠 ORANGE CAP", orange_text, key="tour_orange", board="orange")


async def purplecap_cmd(update, ctx):
    await _stat_cmd(update, ctx, "🟣 PURPLE CAP", purple_text, key="tour_purple", board="purple")


async def mvprace_cmd(update, ctx):
    foot = ("\n\n" + quote("1 pt per run · +1 per four · +2 per six · 20 per wicket · 25 per Player of the Match")
            + "\n" + quote(f"💬 <i>“{random.choice(MVP_QUOTES)}”</i>"))
    await _stat_cmd(update, ctx, "🏅 MAN OF THE TOURNAMENT RACE", mvp_text, foot,
                    key="tour_mvp", board="mvp")


def _records_screen(t, page=0):
    done = [m for m in t["matches"] if m["status"] == "done" and m.get("res")]
    per = 10
    pages = max(1, (len(done) + per - 1) // per)
    page = max(0, min(page, pages - 1))
    chunk = done[page * per:(page + 1) * per]
    rows = [[btn(f"M{m['no']} · {t['teams'].get(m.get('a'), {}).get('name', 'Team A')} vs {t['teams'].get(m.get('b'), {}).get('name', 'Team B')}"[:60],
                 f"tour:rc:{t['id']}:{m['no']}")] for m in chunk]
    nav = []
    if page > 0: nav.append(btn("◀️ Previous", f"tour:records:{t['id']}:{page-1}"))
    nav.append(btn(f"{page+1}/{pages}", f"tour:records:{t['id']}:{page}"))
    if page + 1 < pages: nav.append(btn("Next ▶️", f"tour:records:{t['id']}:{page+1}"))
    if nav: rows.append(nav)
    return head(f"📜 {esc(t['name']).upper()} · MATCH RECORDS") + f"Completed matches: {len(done)}\nSelect a match scorecard:", kb(rows) if rows else None

async def tourrecords_cmd(update, ctx):
    """Show completed match scorecards as buttons, 10 matches per page."""
    t = _running_tour(update)
    if not t:
        await update.message.reply_text(NO_TOUR)
        return
    arg = (ctx.args[0] if ctx.args else "").lstrip("mM#")
    if arg.isdigit():
        m = _match(t, arg)
        if not m or m["status"] != "done" or not m.get("res"):
            await update.message.reply_text("That match hasn't been completed.")
            return
        await B.say_long(ctx, update.effective_chat.id, head(f"📜 {esc(t['name']).upper()}") + scorecard_text(t, m))
        return
    done = [m for m in t["matches"] if m["status"] == "done" and m.get("res")]
    if not done:
        await update.message.reply_text("No match has been completed yet.")
        return
    text, markup = _records_screen(t, 0)
    await update.message.reply_text(text, parse_mode=B.HTML, reply_markup=markup)


# ------------------------------------------------------------------ group stage -> Super N -> playoffs
def _group_stage_over(t):
    gm = [m for m in t["matches"] if m.get("stage", "group") == "group"]
    return t.get("phase") == "group" and bool(gm) and all(m["status"] == "done" for m in gm)


def _egs_screen(t):
    sizes = [len(x) for x in t["groups"].values()]
    rows = []
    for q in range(1, (min(sizes) if sizes else 0) + 1):
        total = q * len(sizes)
        if total >= 4:
            rows.append([btn(f"{q} per group → {total} teams · " + ("Playoffs" if total == 4 else f"Super {total}"),
                             f"tour:eq:{t['id']}:{q}")])
    text = (head("🏁 END GROUP STAGE") + "All group matches are done 🎉\n\n"
            "How many teams qualify from <b>each group</b>?\n" +
            quote("4 teams in total → straight to the Playoffs; more → a Super stage first."))
    return text, (kb(rows) if rows else None)


def _qualifiers(t, q):
    qual = []
    for tids in t["groups"].values():
        for pos, r in enumerate(ranked(t, tids, "group")[:q]):
            qual.append((pos, r))
    qual.sort(key=lambda x: (x[0], -x[1]["pts"], -x[1]["nrr"], -x[1]["w"]))
    return [r["tid"] for _, r in qual]


def _qual_text(t, q, ng=1):
    ids = _qualifiers(t, q)
    nxt = ("the <b>Playoffs</b>" if len(ids) == 4 else f"<b>Super {len(ids)}</b>" +
           (f" in <b>{ng} groups</b>" if ng > 1 else ""))
    return (f"Top <b>{q}</b> from each group → <b>{len(ids)}</b> teams → {nxt}\n\n" +
            "\n".join(f"{i}. {esc(_tname(t, x))} <code>{esc(t['teams'][x]['code'])}</code>"
                      for i, x in enumerate(ids, 1)))


async def endgroupstage_cmd(update, ctx):
    msg, t = update.message, _host_tour(update)
    if not t:
        await msg.reply_text("I couldn't find a tournament you host here. Use it in the tournament's group.")
        return
    if t.get("phase") != "group":
        await msg.reply_text({"setup": "The teams aren't complete yet, so there's no group stage to end.",
                              "done": "This tournament is already complete."}.get(
            t.get("phase"), "The group stage has already been ended."))
        return
    left = [m for m in t["matches"] if m.get("stage", "group") == "group" and m["status"] != "done"]
    if left:
        await msg.reply_text(f"{len(left)} group match(es) are still to be played "
                             f"({', '.join('M' + str(m['no']) for m in left[:12])}"
                             f"{'…' if len(left) > 12 else ''}).")
        return
    text, markup = _egs_screen(t)
    if not markup:
        t["phase"] = "done"
        _save()
        await B.say_long(ctx, msg.chat_id, head(f"🏁 {esc(t['name']).upper()}") +
                         "Fewer than 4 teams can qualify, so there are no playoffs. Final standings:\n" + table_all(t))
        return
    await B.say(ctx, msg.chat_id, text, markup)


def _add_match(t, key, a, b):
    m = {"no": len(t["matches"]) + 1, "group": key.upper(), "round": 1, "a": a, "b": b, "ts": None,
         "venue": None, "status": "pending", "res": None, "stage": "playoff", "key": key}
    t["matches"].append(m)
    return m


def _valid_ng(total, ng):
    return ng if 2 <= ng <= min(4, total // 2) else 1


async def _do_qualify(ctx, t, q, ng=1, legs=1):
    ids = _qualifiers(t, q)
    t["qual_per_group"] = q
    if len(ids) == 4:
        await _start_playoffs(ctx, t, ids)
        return
    ng = _valid_ng(len(ids), ng)
    sgroups = _split_super(ids, ng) if ng > 1 else {"S": ids}
    t["phase"], t["super"] = "super", {"teams": ids, "q": q, "legs": legs}
    if ng > 1:
        t["super"]["groups"] = sgroups
    t["matches"] += build_matches(sgroups, start_no=len(t["matches"]), stage="super", legs=legs)
    _save()
    n_new = len(t["matches"]) - sum(1 for m in t["matches"] if m.get("stage", "group") == "group")
    await _banner(ctx, t["home"], "tour_super", f"⚡ <b>{fancy('SUPER ' + str(len(ids)))}</b> · {esc(t['name'])}")

    def lines(tids):
        return "\n".join(f"{i}. {esc(_tname(t, x))} <code>{esc(t['teams'][x]['code'])}</code>"
                         for i, x in enumerate(tids, 1))
    times = "twice" if legs == 2 else "once"
    if ng > 1:
        body = "\n\n".join(f"⚡ <b>SUPER GROUP {g.lstrip('S')}</b>\n{lines(tids)}" for g, tids in sgroups.items())
        what = f"everyone plays everyone in their group {times}, each group has its own fresh points table"
    else:
        body = lines(ids)
        what = f"everyone plays everyone {times}, fresh points table"
    await B.say_long(ctx, t["home"], head(f"⚡ SUPER {len(ids)}" + (f" · {ng} GROUPS" if ng > 1 else "")) + body +
                     f"\n{B.LINE}\n📅 <b>{n_new}</b> matches ({what})\n"
                     f"👑 {B.link(t['host_id'], t['host_name'])}: schedule them in /hpanel. "
                     "When the Super stage ends, send <b>/startplayoffs</b>.\n"
                     "↩️ Wrong choice? <b>/resetsuperstage</b> goes back to the group stage.")


async def _start_playoffs(ctx, t, seeds):
    t["phase"], t["po"] = "playoffs", {"seeds": seeds}
    q1 = _add_match(t, "q1", seeds[0], seeds[1])
    el = _add_match(t, "el", seeds[2], seeds[3])
    _save()
    await _banner(ctx, t["home"], "tour_playoffs", f"🔥 <b>{fancy('PLAYOFFS')}</b> · {esc(t['name'])}")
    await B.say_long(ctx, t["home"], head(f"🏆 {esc(t['name']).upper()} · PLAYOFFS") +
                     "\n".join(f"#{i} {esc(_tname(t, x))} <code>{esc(t['teams'][x]['code'])}</code>"
                               for i, x in enumerate(seeds, 1)) + f"\n{B.LINE}\n" +
                     mline(t, q1) + "\n" + mline(t, el) +
                     f"\n{B.LINE}\nQualifier 2 (loser of Q1 vs winner of the Eliminator) and the Final are "
                     f"created automatically.\n👑 {B.link(t['host_id'], t['host_name'])}: schedule M{q1['no']} and "
                     f"M{el['no']} in /hpanel.")


async def startplayoffs_cmd(update, ctx):
    msg, t = update.message, _host_tour(update)
    if not t:
        await msg.reply_text("I couldn't find a tournament you host here. Use it in the tournament's group.")
        return
    phase = t.get("phase")
    if phase == "super":
        left = [m for m in t["matches"] if m.get("stage") == "super" and m["status"] != "done"]
        if left:
            await msg.reply_text(f"{len(left)} Super stage match(es) are still to be played "
                                 f"({', '.join('M' + str(m['no']) for m in left[:12])}"
                                 f"{'…' if len(left) > 12 else ''}).")
            return
        seeds = _super_seeds(t)
        await _start_playoffs(ctx, t, seeds)
        return
    await msg.reply_text({"group": "The group stage isn't ended yet. Use /endgroupstage first.",
                          "setup": "The teams aren't complete yet.",
                          "playoffs": "The playoffs have already started.",
                          "done": "This tournament is already complete."}.get(phase, "Nothing to start."))


async def _reset_super(ctx, t):
    """Throws the whole Super stage away (matches, results, bets) and goes back to the group stage."""
    sm = [m for m in t["matches"] if m.get("stage") == "super"]
    for m in sm:
        if m["status"] in ("lineup", "live"):
            await _cancel_running(ctx, t, m)  # stops it, nothing is counted
        else:
            _clear_pick(ctx, t, m)
        _refund_bets(t, m)  # open stakes of unplayed Super matches go back to the bettors
    t["matches"] = [m for m in t["matches"] if m.get("stage") != "super"]
    t.pop("super", None)
    t.pop("qual_per_group", None)
    t["phase"] = "group"
    _save()
    return len(sm)


async def resetsuperstage_cmd(update, ctx):
    """/resetsuperstage - host / sudo: scrap the Super stage and go back to the group stage."""
    msg = update.message
    t, err = _staff_tour(update)
    if err:
        await msg.reply_text(err)
        return
    phase = t.get("phase")
    if phase != "super":
        await msg.reply_text({"group": "You are still in the group stage — there is no Super stage to reset.",
                              "setup": "The teams aren't complete yet.",
                              "playoffs": "The playoffs have already started, so the Super stage can't be reset any more."}
                             .get(phase, "There is no Super stage to reset."))
        return
    sm = [m for m in t["matches"] if m.get("stage") == "super"]
    done = sum(1 for m in sm if m["status"] == "done")
    live = sum(1 for m in sm if m["status"] in ("lineup", "live"))
    ng = len(_super_groups(t))
    await _reply_kb(msg, head("↩️ RESET SUPER STAGE") +
                    f"⚡ Super {len(t['super']['teams'])}" + (f" · {ng} groups" if ng > 1 else "") + "\n" +
                    f"📅 Matches: <b>{len(sm)}</b> · played <b>{done}</b>" + (f" · running <b>{live}</b>" if live else "") + "\n\n" +
                    "This <b>deletes every Super match with its result and points table</b> and takes you back to the "
                    "<b>group stage</b>. The group results stay. Then send <b>/endgroupstage</b> again to pick the "
                    "qualifiers (and the number of Super groups) once more.\n" +
                    ("🛑 Matches that are running are stopped and not counted.\n" if live else "") +
                    "⚠️ This can't be undone.",
                    kb([[btn("↩️ Yes, reset it", f"tour:rss:{t['id']}:y")],
                        [btn("❌ No", f"tour:rss:{t['id']}:x")]]))


def _po_match(t, key):
    return next((m for m in t["matches"] if m.get("stage") == "playoff" and m.get("key") == key), None)


def _won(m):
    return bool(m and m["status"] == "done" and m.get("res") and m["res"]["winner"])


def _loser(m):
    return m["b"] if m["res"]["winner"] == m["a"] else m["a"]


async def _progress_playoffs(ctx, t, m):
    """IPL style: Q1 winner -> Final; Q1 loser vs Eliminator winner -> Q2; Q2 winner -> Final."""
    q1, el, q2, fin = (_po_match(t, k) for k in ("q1", "el", "q2", "final"))
    host = B.link(t["host_id"], t["host_name"])
    lines = []
    w = m["res"]["winner"]
    if m["key"] == "q1":
        lines.append(f"🏅 {esc(_tname(t, w))} are in the <b>Final</b>. {esc(_tname(t, _loser(m)))} get another chance in Qualifier 2.")
    elif m["key"] == "el":
        lines.append(f"❌ {esc(_tname(t, _loser(m)))} are eliminated. {esc(_tname(t, w))} play Qualifier 2.")
    elif m["key"] == "q2":
        lines.append(f"🏅 {esc(_tname(t, w))} reach the <b>Final</b>. ❌ {esc(_tname(t, _loser(m)))} are eliminated.")
    if _won(q1) and _won(el) and not q2:
        q2 = _add_match(t, "q2", _loser(q1), el["res"]["winner"])
        lines += ["", mline(t, q2), f"👑 {host}: schedule M{q2['no']} in /hpanel."]
    if _won(q2) and _won(q1) and not fin:
        fin = _add_match(t, "final", q1["res"]["winner"], q2["res"]["winner"])
        await _banner(ctx, t["home"], "tour_final",
                      f"🏆 <b>{fancy('THE FINAL')}</b>\n{esc(_tname(t, fin['a']))} 🆚 {esc(_tname(t, fin['b']))}")
        lines += ["", mline(t, fin), f"👑 {host}: schedule M{fin['no']} in /hpanel."]
    _save()
    if lines:
        await B.say_long(ctx, t["home"], "\n".join(lines))
    if _won(fin):
        await _finish_tournament(ctx, t, fin)


# ------------------------------------------------------------------ the end of a tournament
# Order of the posts when the final is won:
#   1. the champions: the /addfile tourchampion media + the full squad + a congratulations paragraph
#   2. Purple Cap, 3. Orange Cap, 4. MVP: each one on its own poster (award_cards.py) + congratulations
#   5. the closing text with the runner-up and the top 5 of each board
DIVIDER = "━━━━━━━━━━━━━━"

CHAMP_CONGRATS = [
    "Congratulations {team}! From the first ball of the group stage to the last ball of the final you backed "
    "each other, stayed calm under pressure and rose every time it mattered. {runner} fought hard and pushed you "
    "all the way, but the trophy of <b>{tour}</b> belongs to the most complete side. Wear the crown with pride, "
    "champions! 👑",
    "What a campaign, {team}! Through the league, the playoffs and a final to remember you showed class, "
    "courage and team spirit. {runner} gave everything, yet it is your name that goes on the <b>{tour}</b> trophy. "
    "Lift it high, you have earned every bit of it! 🏆",
    "Take a bow, {team}! You are the champions of <b>{tour}</b>. Every catch, every wicket and every run led to "
    "this moment, and {runner} could not stop you in the final. A massive congratulations to the whole squad! 🎉",
]

AWARDS = {
    "purple": ("🟣", "PURPLE CAP WINNER",
               "Congratulations {name} on winning the Purple Cap of <b>{tour}</b>! {stat} for {team}, "
               "you made every batter think twice. A true match-winner with the ball, take a bow! 🎯"),
    "orange": ("🟠", "ORANGE CAP WINNER",
               "Congratulations {name} on winning the Orange Cap of <b>{tour}</b>! {stat} for {team}, "
               "you ruled the runs table from start to finish. Pure class with the bat! 🏏"),
    "mvp": ("🏅", "MOST VALUABLE PLAYER",
            "Congratulations {name}, the MVP of <b>{tour}</b>! {stat} for {team}, no one made a bigger impact "
            "this season with bat, ball and big moments. The tournament was yours! 👑"),
}


def _vis_len(text):
    return len(re.sub(r"<[^>]+>", "", html.unescape(text)))


def _champ_squad_text(t, champ):
    """Numbered squad of a team: captain first, then the vice captain, then everyone else."""
    tm = t["teams"][champ]
    cap, vc = tm.get("cap"), tm.get("vc")
    players = sorted(tm.get("players", []),
                     key=lambda p: 0 if p.get("uid") == cap else 1 if p.get("uid") == vc else 2)
    rows = []
    for i, p in enumerate(players, 1):
        icon, tag = ("👑", " <i>(C)</i>") if p.get("uid") == cap else \
                    ("⭐", " <i>(VC)</i>") if p.get("uid") == vc else ("🏏", "")
        rows.append(f"{icon} {_plink(p)}{tag}")
    return "\n".join(rows)


def _award_winner(t, kind):
    """The Purple Cap / Orange Cap / MVP of the tournament (same ordering as the /purplecap, /orangecap, /mvprace boards)."""
    tot = list(player_totals(t).values())
    if kind == "purple":
        rows = sorted((a for a in tot if a["wkts"] > 0), key=lambda a: (-a["wkts"], a["rc"], a["bb"]))
    elif kind == "orange":
        rows = sorted((a for a in tot if a["runs"] > 0), key=lambda a: (-a["runs"], a["balls"]))
    else:
        rows = sorted((a for a in tot if mvp_points(a) > 0),
                      key=lambda a: (-mvp_points(a), -a["wkts"], -a["runs"]))
    return rows[0] if rows else None


async def _send_champions_post(ctx, t, champ, runner, chat=None):
    """/addfile tourchampion media (else the team logo) with the full squad and a congratulations paragraph."""
    home, tm = chat or t["home"], t["teams"][champ]
    team, tour = esc(_tname(t, champ)), esc(t["name"])
    rname = esc(_tname(t, runner)) if runner else "the runners-up"
    top = (f"🏆 <b>{fancy('CHAMPIONS')}</b> 🏆\n👑 <b>{team}</b>\n🏟 <i>{tour}</i>")
    body = (f"✨ <b>{fancy('THE CHAMPION SQUAD')}</b> ✨\n" + _champ_squad_text(t, champ)
            + f"\n{DIVIDER}\n🎉 <i>" + random.choice(CHAMP_CONGRATS).format(
                team=f"<b>{team}</b>", runner=f"<b>{rname}</b>", tour=tour) + "</i>")
    full = quote(f"{top}\n{DIVIDER}\n{body}")
    has_media = bool(getattr(B, "MEDIA", {}).get("tour_champion"))

    async def post(caption):
        if has_media:
            await B.say_media(ctx, home, "tour_champion", caption)  # sends plain text if the media fails
        elif not await _send_logo(ctx, home, tm, caption):
            await B.say_long(ctx, home, caption)

    if _vis_len(full) <= 1024:  # a Telegram caption holds 1024 characters: everything fits on the picture
        await post(full)
    else:  # big squad: the picture carries the headline, the squad and the paragraph follow at once
        await post(quote(top))
        await B.say_long(ctx, home, quote(body))


def _award_caption(kind, who, code, tour, stat, card, team):
    icon, title, text = AWARDS[kind]
    return quote(f"{icon} <b>{fancy(title)}</b> {icon}\n👤 {who}{code}\n{DIVIDER}\n{card}\n{DIVIDER}\n🎉 <i>"
                 + text.format(name=who, tour=tour, stat=stat, team=f"<b>{team}</b>") + "</i>")


async def _send_award_post(ctx, t, kind, a):
    """One award poster (tournament name + winner name written on the template) with its congratulations."""
    home = t["home"]
    icon, title, text = AWARDS[kind]
    try:
        team = esc(_tname(t, a["tid"]))
        if kind == "purple":
            stat = f"{a['wkts']} wickets"
            card = (f"🎯 <b>{a['wkts']}</b> wickets  ·  ⏱ {a['bb'] // 6}.{a['bb'] % 6} ov\n"
                    f"💎 Eco <b>{(a['rc'] * 6 / a['bb'] if a['bb'] else 0):.2f}</b>  ·  ⭐ Best <b>{a['bw']}/{a['br']}</b>")
        elif kind == "orange":
            stat = f"{a['runs']} runs"
            card = (f"🏏 <b>{a['runs']}</b> runs  ·  📅 {a['inn']} inn\n"
                    f"🔝 HS <b>{a['hs']}</b>  ·  ⚡ SR <b>{(a['runs'] * 100 / a['balls'] if a['balls'] else 0):.1f}</b>")
        else:
            stat = f"{mvp_points(a)} points"
            card = (f"⭐ <b>{mvp_points(a)}</b> points\n"
                    f"🏏 <b>{a['runs']}</b> runs  ·  🎯 <b>{a['wkts']}</b> wkts  ·  🏅 <b>{a['potm']}</b> POTM")
        caption = _award_caption(kind, _plink(a), f"  <code>{_code_of(t, a)}</code>", esc(t["name"]), stat, card, team)
    except Exception:  # never lose the poster over its caption
        logging.getLogger("cricket").exception("award caption failed (%s)", kind)
        caption = f"{icon} <b>{fancy(title)}</b>\n<b>{esc(a.get('name', ''))}</b> · {esc(t['name'])}"
    caption = _fit_caption(caption)
    try:
        import award_cards
        png = await asyncio.to_thread(award_cards.make_award_png, kind, t["name"], a["name"],
                                      B._draw_mixed, B._mixed_width)
        await B._retry(ctx.bot.send_photo, home, png, caption=caption, parse_mode=B.HTML, **UPLOAD_WAIT)
    except Exception:
        logging.getLogger("cricket").exception("award poster failed (%s), sending the text only", kind)
        await B.say_long(ctx, home, caption)


UPLOAD_WAIT = dict(read_timeout=120, write_timeout=120, connect_timeout=30, pool_timeout=30)  # a picture upload may be slow

TEST_CMDS = {"purple": "testpurple", "orange": "testorange", "mvp": "testmvp"}


async def _test_award(update, ctx, kind):
    """/testpurple /testorange /testmvp [Tour_Name] [@Username]: makes that award poster right now, as a test."""
    msg, user = update.message, update.effective_user
    cmd = TEST_CMDS[kind]
    if not (_is_sudo(user.id) or any(_is_host(t, user.id) for t in DB["items"].values())):
        await msg.reply_text("Only the owner, sudo users and tournament hosts can use this test command.")
        return
    usage = (f"Usage: <code>/{cmd} [Tour_Name] [@Username]</code>\n"
             f"Write _ instead of a space in the tournament name, e.g. <code>/{cmd} Matrix_Premier_League @rahul</code>\n"
             f"Or reply to a player's message with <code>/{cmd} [Tour_Name]</code>.")
    args = list(ctx.args)
    if not args:
        await _reply(msg, usage)
        return
    tour = args[0].replace("_", " ").strip() or "Tournament"
    found, errs = await _players_from(ctx, msg, args[1:], ghost=True)
    if errs:
        await _reply(msg, "\n".join(errs))
        return
    if not found:
        await _reply(msg, usage)
        return
    name = str(found[0][1]).lstrip("@") or "Player"
    icon, title, text = AWARDS[kind]
    stat, card = {
        "purple": ("14 wickets", "🎯 <b>14</b> wickets  ·  ⏱ 22.3 ov\n💎 Eco <b>6.40</b>  ·  ⭐ Best <b>4/18</b>"),
        "orange": ("312 runs", "🏏 <b>312</b> runs  ·  📅 9 inn\n🔝 HS <b>86</b>  ·  ⚡ SR <b>148.5</b>"),
        "mvp": ("468 points", "⭐ <b>468</b> points\n🏏 <b>212</b> runs  ·  🎯 <b>9</b> wkts  ·  🏅 <b>3</b> POTM"),
    }[kind]
    caption = _award_caption(kind, f"<b>{esc(name)}</b>", "", esc(tour), stat, card, "Matrix Champions")
    try:
        import award_cards
        png = await asyncio.to_thread(award_cards.make_award_png, kind, tour, name, B._draw_mixed, B._mixed_width)
        await B._retry(msg.reply_photo, png, caption=_fit_caption(caption), parse_mode=B.HTML, **UPLOAD_WAIT)
    except Exception as e:
        logging.getLogger("cricket").exception("test award poster failed (%s)", kind)
        hint = ("Make sure <b>award_cards.py</b>, <b>award_purple_cap.png</b>, <b>award_orange_cap.png</b> and "
                "<b>award_mvp.png</b> are in the same folder as bot.py, then restart the bot."
                if isinstance(e, (ImportError, OSError)) else "Telegram did not accept the picture this time, please try again.")
        await _reply(msg, f"❌ The poster could not be sent:\n<code>{esc(type(e).__name__)}: {esc(str(e))[:300]}</code>\n{hint}")


async def testpurple_cmd(update, ctx):
    await _test_award(update, ctx, "purple")


async def testorange_cmd(update, ctx):
    await _test_award(update, ctx, "orange")


async def testmvp_cmd(update, ctx):
    await _test_award(update, ctx, "mvp")


async def testtourchampion_cmd(update, ctx):
    """/testtourchampion [Team_Code]: the champions post (media + squad + congratulations) for that team, as a test.
    The runner-up is the team that lost the final of that team's tournament ("the runners-up" if no final is finished yet)."""
    msg, user = update.message, update.effective_user
    mine = [t for t in DB["items"].values() if _is_sudo(user.id) or _is_host(t, user.id)]
    if not mine:
        await msg.reply_text("Only the owner, sudo users and tournament hosts can use this test command.")
        return
    usage = "Usage: <code>/testtourchampion [Team_Code]</code>, e.g. <code>/testtourchampion MM</code>"
    if not ctx.args:
        await _reply(msg, usage)
        return
    code = " ".join(ctx.args).replace("_", " ")
    hits = [(t, _find_team(t, code)) for t in mine]
    hits = [(t, tm) for t, tm in hits if tm]
    if not hits:
        await _reply(msg, f"No team with the code <b>{esc(code)}</b> in your tournaments.\n" + usage)
        return
    here = [t for t in _here(update)]
    t, tm = next(((t, tm) for t, tm in hits if t in here), hits[0])
    # the runner-up is the team that lost this tournament's final (the other side of the final if this team played it)
    fin = _po_match(t, "final")
    runner = None
    if fin and fin["status"] == "done" and fin.get("res"):
        runner = (fin["b"] if tm["id"] == fin["a"] else fin["a"]) if tm["id"] in (fin["a"], fin["b"]) else _loser(fin)
    try:
        await _send_champions_post(ctx, t, tm["id"], runner, chat=update.effective_chat.id)
    except Exception as e:
        logging.getLogger("cricket").exception("test champions post failed")
        await _reply(msg, f"❌ The champions post could not be made:\n<code>{esc(type(e).__name__)}: {esc(str(e))[:300]}</code>")


async def _finish_tournament(ctx, t, fin):
    t["phase"] = "done"
    for m in t["matches"]:  # same clean-up as /endtour: nothing stays scheduled, open bets are refunded
        if m["status"] in ("pending", "scheduled"):
            m["status"], m["ts"], m["venue"] = "pending", None, None
            m.pop("rem", None)
            try:
                _refund_bets(t, m)
            except Exception:
                pass
    _save()
    log = logging.getLogger("cricket")
    champ, runner = fin["res"]["winner"], _loser(fin)
    try:  # log the champions for /halloffame
        B.hof_add_champion(t["name"], _tname(t, champ),
                           [p.get("name", "") for p in t["teams"][champ].get("players", [])])
    except Exception:
        log.exception("could not log the champion for the Hall of Fame")
    try:  # 1. champions: media + full squad + congratulations
        await _send_champions_post(ctx, t, champ, runner)
    except Exception:
        log.exception("champions post failed")
    for kind in ("purple", "orange", "mvp"):  # 2-4. the three awards, one by one
        try:
            a = _award_winner(t, kind)
            if a:
                await asyncio.sleep(2)  # a short pause so the posts arrive one by one
                await _send_award_post(ctx, t, kind, a)
        except Exception:
            log.exception("%s award post failed", kind)
    try:  # 5. closing text: runner-up and the top 5 of every board
        parts = [head(f"🏁 {esc(t['name']).upper()} · FINAL STANDINGS"),
                 f"🥇 <b>{esc(_tname(t, champ))}</b>\n🥈 {esc(_tname(t, runner))}", B.LINE]
        for title, fn in (("🟠 ORANGE CAP", orange_text), ("🟣 PURPLE CAP", purple_text),
                          ("🏅 MAN OF THE TOURNAMENT", mvp_text)):
            body = fn(t, 5)
            if body:
                parts.append(f"<b>{title}</b>\n{body}")
        await asyncio.sleep(2)
        await B.say_long(ctx, t["home"], "\n".join(parts))
    except Exception:
        log.exception("final standings post failed")


# ------------------------------------------------------------------ result hook (called by bot.t_finish)
# ------------------------------------------------------------------ /predict (betting on today's matches)
BET_AMOUNTS = (500, 1000, 2500, 5000)
BET_MIN = 100
PBET_PICK = {}  # (chat_id, message_id) -> uid of the player a stake picker belongs to


def _mbets(t, no):
    return t.setdefault("bets", {}).setdefault(str(no), {})


def _bet_open(m):
    """Bets are open until the match starts (status leaves pending/scheduled)."""
    return m["status"] in ("pending", "scheduled") and bool(m.get("ts")) and m["ts"] > time.time()


def _today_matches(t):
    tz = _tz(t["rules"]["tz"])
    today = datetime.now(tz).date()
    return sorted((m for m in t["matches"] if m.get("ts") and datetime.fromtimestamp(m["ts"], tz).date() == today),
                  key=lambda m: m["ts"])


def _predict_screen(t):
    ms = _today_matches(t)
    parts = [head("🎯 PREDICT & BET"),
             quote("Back a team before the match starts. A win pays <b>2x</b> your stake; "
                   "a tie or a cancelled match refunds it.")]
    rows = []
    if not ms:
        parts.append("📭 No matches are scheduled for today.")
    for m in ms:
        a, b = t["teams"][m["a"]], t["teams"][m["b"]]
        bets = _mbets(t, m["no"])
        na = sum(1 for v in bets.values() if v["side"] == "a")
        nb = len(bets) - na
        state = (f"⏰ {fmt_ts(m['ts'], t['rules']['tz'])}" if _bet_open(m)
                 else "🔒 Betting closed" if m["status"] != "done" else "✅ Finished")
        parts.append(f"<b>M{m['no']}</b> · 🔴 {esc(a['name'])} vs 🔵 {esc(b['name'])}\n"
                     f"{state} · 🎯 {na} on {esc(a.get('code') or 'A')} · {nb} on {esc(b.get('code') or 'B')}")
        if _bet_open(m):
            rows.append([btn(f"M{m['no']} · 🔴 {a.get('code') or a['name'][:8]}", f"tour:pr:{t['id']}:{m['no']}:a"),
                         btn(f"M{m['no']} · 🔵 {b.get('code') or b['name'][:8]}", f"tour:pr:{t['id']}:{m['no']}:b")])
    rows.append([btn("🔄 Refresh", f"tour:pl:{t['id']}")])
    return "\n\n".join(parts), kb(rows)


async def predict_cmd(update, ctx):
    """/predict - today's matches with buttons to bet on a team."""
    msg = update.message
    t = _running_tour(update)
    if not t:
        await msg.reply_text(NO_TOUR)
        return
    if t.get("phase") == "done":
        await msg.reply_text("🏁 This tournament has ended.")
        return
    text, markup = _predict_screen(t)
    await msg.reply_text(text, parse_mode=B.HTML, reply_markup=markup, disable_web_page_preview=True)


def _bet_check(t, m, uid, side):
    """None if this player may bet on `side` of match m, else the reason."""
    if not m or not _bet_open(m):
        return "Betting for this match is closed."
    mine = _team_of_uid(t, uid)
    if mine and mine["id"] == m["b" if side == "a" else "a"]:
        return "You can't bet against your own team."
    old = _mbets(t, m["no"]).get(str(uid))
    if old and old["side"] != side:
        return "You already bet on the other team in this match."
    return None


async def _predict_cb(q, ctx, p):
    uid, act = q.from_user.id, p[1]
    t = _tour(p[2])
    if not t:
        await q.answer("Tournament not found.", show_alert=True)
        return
    if act == "pl":  # refresh the list
        await q.answer("Refreshed")
        text, markup = _predict_screen(t)
        try:
            await B.edit_any(q.message, text, markup)
        except TelegramError:
            pass
        return
    m = _match(t, p[3])
    side = p[4]
    if act == "pr":  # a team button on the list -> a private stake picker
        why = _bet_check(t, m, uid, side)
        if why:
            await q.answer(why, show_alert=True)
            return
        await q.answer()
        tm = t["teams"][m[side]]
        rows = [[btn(f"{a:,} 💵", f"tour:pa:{t['id']}:{m['no']}:{side}:{a}") for a in BET_AMOUNTS[:2]],
                [btn(f"{a:,} 💵", f"tour:pa:{t['id']}:{m['no']}:{side}:{a}") for a in BET_AMOUNTS[2:]],
                [btn("✏️ Custom", f"tour:pa:{t['id']}:{m['no']}:{side}:c")],
                [btn("✖️ Cancel", f"tour:pa:{t['id']}:{m['no']}:{side}:0")]]
        sent = await q.message.reply_text(
            f"🎯 {B.link(uid, q.from_user.full_name)} · pick your stake on <b>{esc(tm['name'])}</b> (M{m['no']})\n"
            f"💵 Your Cash: <b>{B.cash_total(uid):,}</b>", parse_mode=B.HTML, reply_markup=kb(rows))
        PBET_PICK[(sent.chat_id, sent.message_id)] = uid
        return
    if act == "pa":  # a stake button on a picker
        key = (q.message.chat_id, q.message.message_id)
        if PBET_PICK.get(key) != uid:
            await q.answer("This stake picker isn't yours - tap a team on the list.", show_alert=True)
            return
        if p[5] == "c":  # custom amount: the player types it in the chat
            why = _bet_check(t, m, uid, side)
            if why:
                await q.answer(why, show_alert=True)
                return
            await q.answer()
            INPUT[(q.message.chat_id, uid)] = {"kind": "pbet", "tid": t["id"], "no": m["no"], "side": side,
                                               "pk": key, "ts": time.time()}
            await B.edit_any(q.message, f"✏️ {B.link(uid, q.from_user.full_name)} · send your stake as a number "
                                        f"(min {BET_MIN:,}) or type <b>cancel</b>.\n"
                                        f"💵 Your Cash: <b>{B.cash_total(uid):,}</b>",
                             kb([[btn("✖️ Cancel", f"tour:pa:{t['id']}:{m['no']}:{side}:0")]]))
            return
        amt = int(p[5])
        PBET_PICK.pop(key, None)
        INPUT.pop((q.message.chat_id, uid), None)
        if amt == 0:
            await q.answer("Cancelled")
            await _drop(q.message)
            return
        ok, text = _place_bet(t, m, uid, q.from_user.full_name, side, amt)
        if not ok:
            await q.answer(text, show_alert=True)
            await _drop(q.message)
            return
        await q.answer("Bet placed!")
        await B.edit_any(q.message, text)


def _place_bet(t, m, uid, name, side, amt):
    """-> (ok, text). Cash check and deduction happen with no await in between."""
    why = _bet_check(t, m, uid, side)
    if not why and amt < BET_MIN:
        why = f"The minimum bet is {BET_MIN:,} 💵."
    if not why and B.cash_total(uid) < amt:
        why = f"Not enough Cash. You have {B.cash_total(uid):,} 💵."
    if why:
        return False, why
    B.cash_add(uid, -amt, name)
    old = _mbets(t, m["no"]).get(str(uid))
    total = amt + (old["amt"] if old else 0)
    _mbets(t, m["no"])[str(uid)] = {"side": side, "amt": total, "name": name}
    _save()
    return True, (f"✅ {B.link(uid, name)} bet <b>{total:,}</b> 💵 on <b>{esc(_tname(t, m[side]))}</b> "
                  f"(M{m['no']}) · a win pays <b>{total * 2:,}</b> 💵")


async def _i_pbet(update, ctx, st, text):
    """The player typed a custom stake after tapping Custom on the /predict picker."""
    msg, user = update.message, update.effective_user
    t = _tour(st["tid"])
    m = _match(t, st["no"]) if t else None
    raw = text.lower().replace(",", "").replace(" ", "")
    mult = 1000 if raw.endswith("k") else 1
    raw = raw[:-1] if mult == 1000 else raw
    if not raw.isdigit():
        await msg.reply_text("Send the stake as a number, e.g. 1500 (or type cancel).")
        return
    INPUT.pop((msg.chat_id, user.id), None)
    ok, out = _place_bet(t, m, user.id, user.full_name, st["side"], int(raw) * mult) if m else (False, "Match not found.")
    PBET_PICK.pop(st.get("pk"), None)
    if st.get("pk"):
        try:
            await ctx.bot.delete_message(st["pk"][0], st["pk"][1])
        except TelegramError:
            pass
    await msg.reply_text(out, parse_mode=B.HTML if ok else None)


def _refund_bets(t, m):
    """Gives every open stake of match m back (cancelled / unplayed match)."""
    for uid, v in (t.get("bets") or {}).pop(str(m["no"]), {}).items():
        B.cash_add(int(uid), v["amt"], v.get("name"))


async def _settle_bets(ctx, t, m):
    """Pays the bets of a decided match (winner x2) or refunds them (tie) and announces it."""
    bets = (t.get("bets") or {}).pop(str(m["no"]), None)
    if not bets:
        return
    win = (m.get("res") or {}).get("winner")
    wside = "a" if win == m["a"] else "b" if win == m["b"] else None
    won, lost = [], 0
    for uid, v in bets.items():
        if wside is None:
            B.cash_add(int(uid), v["amt"], v.get("name"))
        elif v["side"] == wside:
            B.cash_add(int(uid), v["amt"] * 2, v.get("name"))
            won.append(f"• {B.link(int(uid), v.get('name') or 'Player')} · +{v['amt']:,} 💵")
        else:
            lost += 1
    _save()
    if wside is None:
        body = quote("🤝 No winner - every stake was refunded.")
    else:
        shown = "\n".join(won[:15]) + (f"\n…and {len(won) - 15} more" if len(won) > 15 else "")
        body = quote(f"🏆 {esc(_tname(t, win))} won\n" + (shown or "Nobody backed the winner.")) + f"💸 {lost} bet(s) lost"
    try:
        await B.say_long(ctx, t["home"], head(f"🎰 M{m['no']} BET RESULTS") + body)
    except TelegramError:
        pass


# ------------------------------------------------------------------ /savetour and /restoretour (PDF backup)
SAVE_MARK, SAVE_END = b"%%TOURSAVE%%", b"%%END%%"


def _save_key():
    return hashlib.sha256(("toursave|" + str(getattr(B, "TOKEN", ""))).encode()).digest()


def _pdf_text(s):
    """The built-in PDF fonts only know plain ASCII: fancy letters are folded, emoji and other scripts dropped."""
    s = unicodedata.normalize("NFKD", str(s))
    return "".join(c for c in s if 32 <= ord(c) < 127)


def _pdf_esc(s):
    return s.replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")


def _make_pdf(lines, payload, footer):
    """Tiny dependency-free PDF writer. lines = [(style, text)], style h/s/t/m. payload is hidden inside the file."""
    W, H, M = 595, 842, 40
    fonts = {"h": ("F2", 15, 22, 70), "s": ("F2", 11, 17, 95), "t": ("F1", 9.5, 13, 105), "m": ("F3", 8.5, 11, 100)}
    pages, cur, y = [], [], H - M
    for style, text in lines:
        f, size, lead, width = fonts[style]
        for part in (textwrap.wrap(_pdf_text(text), width, subsequent_indent="  ") or [""]):
            if y < M + 20:
                pages.append(cur)
                cur, y = [], H - M
            cur.append(f"BT /{f} {size} Tf {M} {y} Td ({_pdf_esc(part)}) Tj ET")
            y -= lead
    pages.append(cur)
    objs = {}
    n_pages = len(pages)
    first_page = 7
    kids = " ".join(f"{first_page + 2 * i} 0 R" for i in range(n_pages))
    objs[1] = b"<< /Type /Catalog /Pages 2 0 R /TourSave 6 0 R >>"
    objs[2] = f"<< /Type /Pages /Kids [{kids}] /Count {n_pages} >>".encode()
    for i, name in enumerate(("Helvetica", "Helvetica-Bold", "Courier")):
        objs[3 + i] = f"<< /Type /Font /Subtype /Type1 /BaseFont /{name} /Encoding /WinAnsiEncoding >>".encode()
    objs[6] = b"<< /Length %d >>\nstream\n" % len(payload) + payload + b"\nendstream"
    for i, ops in enumerate(pages):
        ops = ops + [f"BT /F1 8 Tf {M} 22 Td ({_pdf_esc(_pdf_text(footer))} - page {i + 1}/{n_pages}) Tj ET"]
        body = "\n".join(ops).encode("latin-1")
        pg, ct = first_page + 2 * i, first_page + 2 * i + 1
        objs[pg] = (f"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 {W} {H}] /Contents {ct} 0 R "
                    f"/Resources << /Font << /F1 3 0 R /F2 4 0 R /F3 5 0 R >> >> >>").encode()
        objs[ct] = b"<< /Length %d >>\nstream\n" % len(body) + body + b"\nendstream"
    out = bytearray(b"%PDF-1.4\n")
    offs = {}
    for no in sorted(objs):
        offs[no] = len(out)
        out += b"%d 0 obj\n" % no + objs[no] + b"\nendobj\n"
    xref = len(out)
    out += b"xref\n0 %d\n0000000000 65535 f \n" % (len(objs) + 1)
    for no in sorted(objs):
        out += b"%010d 00000 n \n" % offs[no]
    out += b"trailer\n<< /Size %d /Root 1 0 R >>\nstartxref\n%d\n%%%%EOF\n" % (len(objs) + 1, xref)
    return bytes(out)


def _save_lines(t):
    tz = t["rules"].get("tz", "Asia/Kolkata")
    L = [("h", f"TOURNAMENT SAVE - {t['name']}"),
         ("t", f"Code: {t['id']}   Host: {t.get('host_name', '')}   Phase: {t.get('phase', '')}   "
               f"Saved: {datetime.now(_tz(tz)).strftime('%d %b %Y %I:%M %p')} ({tz})"),
         ("t", "To continue after a reset: send this PDF to the group, reply to it with /restoretour. Finished matches "
               "stay finished; matches that were being played go back to 'not scheduled'."),
         ("t", "Keep the PDF safe - the full tournament data is stored inside it."), ("t", ""),
         ("s", "RULES"), ("t", "  ".join(f"{k}={v}" for k, v in t["rules"].items())), ("t", "")]
    L.append(("s", "TEAMS & SQUADS"))
    for tm in t["teams"].values():
        names = {p.get("uid"): p.get("name") for p in tm.get("players", [])}
        cap = names.get(tm.get("cap")) or "-"
        vc = names.get(tm.get("vc")) or "-"
        L.append(("t", f"{tm['name']} [{tm.get('code', '')}]  group {tm.get('group') or '-'}  C: {cap}  VC: {vc}"))
        L.append(("t", "   " + ", ".join(str(p.get("name") or p.get("uid")) for p in tm.get("players", []))))
    L.append(("t", ""))
    L.append(("s", "POINTS TABLE"))
    for stage in ("group", "super"):
        groups = (_super_groups(t) if stage == "super" else t.get("groups", {}))
        for gname, tids in groups.items():
            if not tids:
                continue
            L.append(("t", _sg_title(t, gname, tids).title() if stage == "super" else f"Group {gname}"))
            L.append(("m", f"{'Team':<16}{'P':>3}{'W':>3}{'L':>3}{'T':>3}{'Pts':>5}{'NRR':>8}"))
            for r in ranked(t, tids, stage):
                L.append(("m", f"{t['teams'][r['tid']]['name'][:16]:<16}{r['p']:>3}{r['w']:>3}{r['l']:>3}{r['t']:>3}"
                               f"{r['pts']:>5}{r['nrr']:>+8.2f}"))
    L.append(("t", ""))
    L.append(("s", "MATCHES"))
    for m in t["matches"]:
        when = f"{fmt_ts(m['ts'], tz)} @ {_vtitle(t, m['venue'])}" if m.get("ts") else "not scheduled"
        res = (m.get("res") or {}).get("text") if m["status"] == "done" else ""
        stage = PO_LABEL.get(m.get("stage"), None) or f"Grp {m.get('group', '')}"
        L.append(("t", f"M{m['no']} [{stage}] {_tname(t, m['a'])} vs {_tname(t, m['b'])} | {m['status']} | {when}"
                       + (f" | {res}" if res else "")))
    nb = sum(len(v) for v in (t.get("bets") or {}).values())
    if nb:
        L += [("t", ""), ("t", f"Open /predict bets stored: {nb}")]
    return L


def _build_save_pdf(t):
    live = {}
    try:
        snap = (B.STORE.load_json(B.LIVE_TEAM_MATCH_KEY, {}) or {}).get("matches") or {}
        live = {c: r for c, r in snap.items() if isinstance(r, dict) and (r.get("tour") or [None])[0] == t["id"]}
    except Exception:
        pass
    raw = json.dumps({"v": 2, "saved": time.time(), "tour": t, "live": live}, separators=(",", ":")).encode()
    z = zlib.compress(raw, 9)
    sig = hmac.new(_save_key(), z, hashlib.sha256).hexdigest().encode()
    payload = SAVE_MARK + sig + b"." + base64.b64encode(z) + SAVE_END
    return _make_pdf(_save_lines(t), payload, f"Tournament {t['id']} save")


def _read_save(data):
    """-> the saved tournament dict, or raises ValueError with a message for the user."""
    mt = re.search(re.escape(SAVE_MARK) + rb"([0-9a-f]{64})\.([A-Za-z0-9+/=]+)" + re.escape(SAVE_END), data)
    if not mt:
        raise ValueError("This PDF has no tournament data. Use the PDF made by /savetour.")
    z = base64.b64decode(mt.group(2))
    good = hmac.new(_save_key(), z, hashlib.sha256).hexdigest().encode()
    if not hmac.compare_digest(good, mt.group(1)):
        raise ValueError("This save was not made by this bot (or the bot token has changed), so I can't trust it.")
    try:
        saved = json.loads(zlib.decompress(z))
        tour = saved["tour"]
        tour["teams"], tour["matches"], tour["rules"], tour["name"]
    except Exception:
        raise ValueError("The tournament data inside this PDF is damaged.")
    tour["_live"] = saved.get("live") or {}  # snapshots of matches that were being played (v2 saves)
    return tour


def _save_target(update, ctx):
    """-> (tournament, error) for /savetour [Tour_Code]."""
    args = list(ctx.args)
    if args and args[0].lstrip("#").isdigit() and len(args[0].lstrip("#")) < 6:
        t = _tour(int(args[0].lstrip("#")))
        return (t, None) if t else (None, f"There's no tournament with the code {args[0]}.")
    t = _host_tour(update) or _read_tour(update)
    return (t, None) if t else (None, "Tell me which tournament: /savetour [Tour_Code]")


async def savetour_cmd(update, ctx):
    """/savetour [Tour_Code] - host / sudo: sends a PDF with everything about the tournament (and a hidden backup)."""
    msg, user = update.message, update.effective_user
    t, err = _save_target(update, ctx)
    if err:
        await msg.reply_text(err)
        return
    if not _can_edit(t, user.id):
        await msg.reply_text("Only the tournament host or a sudo user can save the tournament.")
        return
    try:
        pdf = _build_save_pdf(t)
    except Exception as e:
        print("[tournament] savetour failed:", e)
        await msg.reply_text("Sorry, I couldn't build the PDF.")
        return
    slug = re.sub(r"[^a-z0-9]+", "_", _pdf_text(t["name"]).lower()).strip("_") or "tournament"
    await msg.reply_document(document=pdf, filename=f"tour_{t['id']}_{slug}.pdf", parse_mode=B.HTML,
                             caption=head(f"💾 {esc(t['name']).upper()}") +
                             f"Code <code>{t['id']}</code> · saved just now\n"
                             "If the bot is ever reset, send this PDF to the group and <b>reply to it</b> with "
                             "<code>/restoretour</code> to carry on from where you left.")


async def restoretour_cmd(update, ctx):
    """/restoretour - reply to a /savetour PDF: brings the tournament back and carries on from where it was left."""
    msg, user = update.message, update.effective_user
    rep = msg.reply_to_message
    doc = rep.document if rep else None
    if not doc:
        await _reply(msg, "Reply to the PDF made by <code>/savetour</code> with <code>/restoretour</code>.")
        return
    if (doc.file_size or 0) > 15 * 1024 * 1024:
        await msg.reply_text("That file is too big to be a tournament save.")
        return
    try:
        f = await doc.get_file()
        data = bytes(await f.download_as_bytearray())
        st = _read_save(data)
    except ValueError as e:
        await msg.reply_text(f"❌ {e}")
        return
    except TelegramError:
        await msg.reply_text("❌ I couldn't download that file. Try again.")
        return
    if not (user.id == st.get("host_id") or user.id in st.get("cohosts", ()) or _is_sudo(user.id)
            or user.id in B.OWNER_IDS):
        await msg.reply_text("Only the tournament's host (or a sudo user) can restore it.")
        return
    tid = int(st["id"])
    moved = str(tid) in DB["items"]
    if moved:
        tid = DB["seq"] + 1
        while str(tid) in DB["items"]:
            tid += 1
    DB["seq"] = max(DB["seq"], tid)
    st["id"] = tid
    if update.effective_chat.type in ("group", "supergroup"):
        st["home"] = update.effective_chat.id
    now = time.time()
    live = st.pop("_live", {})
    reset, kept, done, resumed = [], 0, 0, []
    for m in st["matches"]:
        snap = live.get(str(m.get("venue"))) if m["status"] == "live" else None
        if (snap and not moved and m.get("venue") not in B.tgames and m.get("venue") not in B.games
                and (snap.get("tour") or [None, None])[1] == m["no"]):
            resumed.append(m)  # keeps its status; the engine state comes back from the snapshot below
        elif m["status"] == "done":
            done += 1
        elif m["status"] in ("lineup", "live") or (m["status"] == "scheduled" and (m.get("ts") or 0) <= now):
            m["res"] = m["card"] = None
            m["ts"] = m["venue"] = None
            m["status"] = "pending"
            for k in [k for k in m if k.startswith("rem")] + ["late", "short", "cfg", "gone", "tbusy"]:
                m.pop(k, None)
            reset.append(m["no"])
        elif m["status"] == "scheduled":
            kept += 1
    used = _used_mids()
    for m in st["matches"]:
        if m.get("mid") in used:
            m.pop("mid", None)  # a new ID is made when that match starts
    DB["items"][str(tid)] = st
    _save()
    back = []
    if resumed:
        try:
            cur = B.STORE.load_json(B.LIVE_TEAM_MATCH_KEY, {}) or {}
            ms = dict(cur.get("matches") or {}) if isinstance(cur, dict) else {}
            for m in resumed:
                ms[str(m["venue"])] = live[str(m["venue"])]
            B.STORE.save_json(B.LIVE_TEAM_MATCH_KEY, {"version": B.LIVE_TEAM_MATCH_VERSION, "updated_at": time.time(),
                                                      "matches": ms})
            B._LIVE_CACHE, B._LIVE_LAST["blob"] = None, None  # the saved snapshots changed under the cache
            B._restore_live_team_matches()
            for m in resumed:
                g = B.tgames.get(m["venue"])
                if g and g.tour == (tid, m["no"]):
                    await B._rearm_team_match(ctx, g)
                    back.append(m["no"])
                else:  # the snapshot could not be loaded: treat it like an unplayed match
                    _reset_match(st, m)
                    reset.append(m["no"])
        except Exception as e:
            print("[tournament] live resume failed:", e)
            for m in resumed:
                if m["no"] not in back:
                    _reset_match(st, m)
                    reset.append(m["no"])
        _save()
    lines = [f"🏆 <b>{esc(st['name'])}</b> · code <code>{tid}</code>"
             + (" (the old code was taken, so it has a new one)" if moved else ""),
             f"✅ {done} match(es) already finished · 📅 {kept} still scheduled"]
    if back:
        lines.append("▶️ Resumed from the exact ball: " + ", ".join(f"M{n}" for n in back))
    if reset:
        lines.append("♻️ Back to <b>not scheduled</b>: " + ", ".join(f"M{n}" for n in reset)
                     + "\nSet a new date, time & venue in /hpanel → Schedule.")
    lines.append("⚠️ Make sure the bot is still an admin in the venue groups.")
    await _reply(msg, head("💾 TOURNAMENT RESTORED") + "\n".join(lines))


def _summary_pic_sync(t, m, res, card):
    """PNG bytes of the Matrix Cricket Bot match-summary picture, or None when it can't be drawn."""
    if res.get("test") or not card:  # Test matches have no single score line
        return None
    try:
        import graphics as msc
    except ImportError:
        return None
    teams = []
    for key in ("a", "b"):
        r = res[key]
        rows = card[key]
        teams.append({
            "name": _tname(t, m[key]), "score": r["score"], "wkts": r["wkts"], "balls": r["balls"],
            "bat": [(p["name"], p["runs"], p["balls"]) for p in rows if p["bat"]],
            "bowl": [(p["name"], p["wkts"], p["rc"]) for p in rows if p["bb"]],
        })
    return msc.summary_png(t["name"], m["no"], teams, res["text"], card.get("potm_name") or "-")


async def _send_summary_pic(ctx, t, m, res, card):
    try:
        png = await asyncio.to_thread(_summary_pic_sync, t, m, res, card)
        if png:
            await B._retry(ctx.bot.send_photo, t["home"], png)
    except Exception:
        logging.getLogger("cricket").exception("match summary picture failed")


async def _backup_now(ctx):
    """After every finished tournament match: update the bot's automatic backup, so nothing is lost on a reset."""
    try:
        await B.full_backup(ctx, force=True)
    except Exception:
        logging.getLogger("cricket").exception("backup after match failed")


async def on_finish(ctx, g, winner, inn):
    tid, no = g.tour
    t = _tour(tid)
    m = _match(t, no) if t else None
    if not m:
        return
    stage = m.get("stage", "group")
    cfg = m.get("cfg") or t["rules"]
    test = bool(getattr(g, "test", False))
    quota = cfg["overs"] * 6
    res = {"winner": None, "overs": cfg["overs"]}
    if test:
        res["test"] = True
    for side, key in (("A", "a"), ("B", "b")):
        i = inn[side]
        all_out = (not test) and i["wkts"] >= B.wkt_cap(g, side)
        res[key] = {"score": i["score"], "wkts": i["wkts"], "balls": i["balls"],
                    "faced": quota if all_out else i["balls"], "n": len(g.teams[side])}
        if test:
            res[key]["detail"] = i.get("detail", "")
    a, b = _tname(t, m["a"]), _tname(t, m["b"])
    if test:  # Test match: 4 innings, a draw only when the totals are level
        if winner:
            res["winner"] = m["a"] if winner == "A" else m["b"]
        res["text"] = B.test_result_str(g.test_result or {"kind": "draw"}, (a if winner == "A" else b) if winner else "")
    elif winner:
        res["winner"] = m["a"] if winner == "A" else m["b"]
        wn = a if winner == "A" else b
        if getattr(g, "so_text", ""):  # decided by a Super Over
            res["text"] = f"{wn} won the Super Over"
        elif winner == g.first["team"]:
            res["text"] = f"{wn} won by {abs(inn['A']['score'] - inn['B']['score'])} runs"
        else:
            left = B.wkt_cap(g, winner) - inn[winner]["wkts"]
            res["text"] = f"{wn} won by {left} wicket{'s' if left != 1 else ''}"
    else:
        res["text"] = "Match tied"
    sa, sb = res["a"], res["b"]
    head_txt = (head(f"🏁 MATCH {no} RESULT") + (
                f"🔴 {esc(a)} <b>{inn['A']['detail']}</b> = {sa['score']}\n🔵 {esc(b)} <b>{inn['B']['detail']}</b> = {sb['score']}\n"
                if test else
                f"🔴 {esc(a)} <b>{sa['score']}/{sa['wkts']}</b> ({sa['balls'] // 6}.{sa['balls'] % 6})\n"
                f"🔵 {esc(b)} <b>{sb['score']}/{sb['wkts']}</b> ({sb['balls'] // 6}.{sb['balls'] % 6})\n") +
                f"{'🏆' if winner else '🤝'} <b>{esc(res['text'])}</b>\n{B.LINE}\n")
    if stage == "playoff" and not winner:  # a knockout can't end level: it is replayed
        m.update(status="pending", ts=None, res=None, card=None)
        m.pop("cfg", None)
        _save()
        await B.say_long(ctx, t["home"], head_txt + f"🔁 A playoff match can't be tied, so <b>M{no}</b> will be replayed.\n"
                         f"👑 {B.link(t['host_id'], t['host_name'])}: set a new date & time in /hpanel.")
        return
    winners = set(g.teams[winner]) if winner else set()
    pool = [p for p in g.players.values() if p.uid in winners] or list(g.players.values())
    potm = max(pool, key=lambda p: p.runs + 5 * p.wickets)  # same rule as the match scorecard
    card = {"a": _card_of(g, "A"), "b": _card_of(g, "B"), "potm": potm.uid, "potm_name": potm.name}
    m["res"], m["card"], m["status"] = res, card, "done"
    _save()
    B.persist_live_team_matches()
    flush()  # write the result to disk now ...
    asyncio.ensure_future(_backup_now(ctx))  # ... and refresh the automatic backup (pinned zip in the owner's DM)
    text = head_txt
    if stage == "group":
        text += f"📊 <b>GROUP {m['group']}</b>\n" + table_text(t, "group", only=m["group"])
    elif stage == "super":
        text += table_text(t, "super", only=str(m.get("group", "S")))
    else:
        text += f"🏅 Player of the Match: {esc(potm.name)}"
    if stage == "group" and _group_stage_over(t):
        text += (f"\n{B.LINE}\n🏆 <b>Group stage complete!</b>\n" + table_all(t) +
                 f"\n👑 {B.link(t['host_id'], t['host_name'])}: send <b>/endgroupstage</b> to choose who qualifies.")
    elif stage == "super" and all(x["status"] == "done" for x in t["matches"] if x.get("stage") == "super"):
        text += _super_done_text(t)
    await _banner(ctx, t["home"], "tour_result", f"🏁 <b>{fancy('MATCH ' + str(no) + ' RESULT')}</b>")
    await _send_summary_pic(ctx, t, m, res, card)  # the scorecard summary picture
    await B.say_long(ctx, t["home"], text)
    await _settle_bets(ctx, t, m)
    if stage == "playoff":
        await _progress_playoffs(ctx, t, m)


# ------------------------------------------------------------------ /dummytourmatch
async def dummytourmatch_cmd(update, ctx):
    """/dummytourmatch [@Captain1] [@Captain2] - a throw-away tournament match to test the flow
    (presence check -> toss -> XI -> play). It starts 5 minutes from now in THIS group and leaves no trace afterwards."""
    msg, user, chat = update.message, update.effective_user, update.effective_chat
    usage = ("🧪 <b>Dummy tournament match</b>\n<code>/dummytourmatch [@Captain1] [@Captain2]</code>\n"
             "Starts in 5 minutes in this group. Each captain must press their team's button to confirm presence.")
    if not (_is_sudo(user.id) or any(_is_host(tt, user.id) for tt in DB["items"].values())):
        await msg.reply_text("Only a tournament host, a sudo user or the owner can start a dummy match.")
        return
    text, found, errs = msg.text or "", [], []
    for e in msg.entities or []:
        if e.type == "text_mention" and e.user:
            found.append((e.offset, e.user.id, e.user.full_name))
        elif e.type == "mention":
            tok = msg.parse_entity(e).lstrip("@").lower()
            hit = B.known_unames.get(tok)
            if hit:
                found.append((e.offset, hit[0], hit[1]))
            else:
                errs.append(f"@{tok} hasn't messaged the bot yet")
    found.sort()
    caps = []
    for _o, uid, nm_ in found:
        if uid not in [c[0] for c in caps]:
            caps.append((uid, nm_))
    if errs or len(caps) != 2:
        await _reply(msg, ("❌ " + "\n❌ ".join(errs) + "\n\n" if errs else "") + usage)
        return
    if _venue_busy(None, chat.id):
        await msg.reply_text("This group is busy with another game right now. Try again when it is free.")
        return
    if any(m_["venue"] == chat.id and m_["status"] in ("scheduled", "lineup", "live")
           for tt in DB["items"].values() for m_ in tt["matches"]):
        await msg.reply_text("A tournament match is already scheduled or running in this group.")
        return
    DB["seq"] += 1
    tid = DB["seq"]
    teams = {}
    for i, ((uid, nm_), tname, code) in enumerate(zip(caps, ("Dummy Team A", "Dummy Team B"), ("DA", "DB")), 1):
        players = [{"uid": uid, "name": nm_}] + [
            {"uid": -(tid * 100 + i * 10 + k), "name": f"Dummy {code} Player {k}", "ghost": True} for k in range(1, 6)]
        teams[str(i)] = {"id": str(i), "name": tname, "code": code, "cap": uid, "vc": uid,
                         "players": players, "group": "A"}
    ts = time.time() + 300
    rules = dict(DEFAULT_RULES, overs=2, playing=3, pick_secs=300)
    t = {"id": tid, "name": "Dummy Tour", "host_id": user.id, "host_name": user.full_name, "home": chat.id,
         "rules": rules, "venues": [{"id": chat.id, "title": chat.title or "This group"}], "teams": teams,
         "groups": {"A": ["1", "2"]}, "phase": "group", "n": 2, "ngroups": 1, "dummy": True,
         "matches": [{"no": 1, "group": "A", "round": 1, "a": "1", "b": "2", "ts": ts, "venue": chat.id,
                      "status": "scheduled", "res": None, "stage": "group"}]}
    DB["items"][str(tid)] = t
    _save()
    await _reply(msg, head("🧪 DUMMY TOUR MATCH") +
                 f"🔴 <b>{B.link(caps[0][0], caps[0][1])}</b> (Dummy Team A)\n🔵 <b>{B.link(caps[1][0], caps[1][1])}</b> (Dummy Team B)\n"
                 f"{B.LINE}\n⏰ Starts in <b>5 minutes</b> · 🏏 2 overs · 3 players a side\n"
                 "Flow: presence buttons → toss → XI selection.\n"
                 "This group is reserved for the test until it ends.")


# ------------------------------------------------------------------ /setteamlogo
async def squadlogo_cmd(update, ctx):
    """/setteamlogo [Squad_Code] - logo of a TOURNAMENT team: reply to a photo/GIF, or send the picture with this as its caption."""
    msg, user = update.message, update.effective_user
    words = (msg.text or msg.caption or "").split()[1:]
    usage = ("🖼 Sets the logo of a <b>tournament squad</b>.\n"
             "Reply to the logo with <code>/squadlogo</code> (your team) or <code>/squadlogo [Squad_Code]</code>\n"
             "or send the picture with that as its caption.")
    if words:
        t, tm, _, err = _locate(update, words)
    else:  # no code: the sender's own team
        t, tm = _my_team(update)
        err = None if tm else "You are not in any team of this tournament."
    if err:
        await _reply(msg, err + "\n\n" + usage)
        return
    if not (_can_edit(t, user.id) or _is_lead(tm, user.id)):
        await msg.reply_text("Only the host, a sudo user, the owner or this team's captain / "
                             "vice-captain can set the logo.")
        return
    val = B.media_of(msg) or B.media_of(msg.reply_to_message)
    if not val:
        await _reply(msg, usage)
        return
    tm["logo"] = val
    _save()
    await _reply(msg, f"🖼 Logo saved for <b>{esc(tm['name'])}</b> <code>{esc(tm['code'])}</code>. "
                      "It appears when its matches start.")


async def removesquadlogo_cmd(update, ctx):
    """/removesquadlogo [Squad_Code | all] - remove the logo of one tournament team, or of every team."""
    msg, user = update.message, update.effective_user
    usage = ("🗑 Removes squad logos.\n<code>/removesquadlogo [Squad_Code]</code> - one team\n"
             "<code>/removesquadlogo all</code> - every team of this tournament")
    if not ctx.args:
        await _reply(msg, usage)
        return
    if " ".join(ctx.args).strip().lower() == "all":
        t = _read_tour(update)
        if not t:
            await msg.reply_text("I couldn't tell which tournament. Use this in its group.")
            return
        if not _can_edit(t, user.id):
            await msg.reply_text("Only the host, a sudo user or the owner can remove all logos.")
            return
        n = 0
        for tm in t["teams"].values():
            if tm.pop("logo", None):
                n += 1
        _save()
        await _reply(msg, f"🗑 Removed {n} logo(s) from <b>{esc(t['name'])}</b>." if n
                     else "No team in this tournament has a logo.")
        return
    t, tm, _, err = _locate(update, list(ctx.args))
    if err:
        await _reply(msg, err + "\n\n" + usage)
        return
    if not (_can_edit(t, user.id) or _is_lead(tm, user.id)):
        await msg.reply_text("Only the host, a sudo user, the owner or this team's captain / "
                             "vice-captain can remove the logo.")
        return
    if not tm.pop("logo", None):
        await _reply(msg, f"<b>{esc(tm['name'])}</b> has no logo.")
        return
    _save()
    await _reply(msg, f"🗑 Logo removed from <b>{esc(tm['name'])}</b> <code>{esc(tm['code'])}</code>.")


# jobs and the engine call these directly, so they are marked here (last lines of the module on purpose)
tick = _tour_fmt(tick)
_xi_timeout = _tour_fmt(_xi_timeout)
_presence_timeout = _tour_fmt(_presence_timeout)
_toss_timeout = _tour_fmt(_toss_timeout)
_toss_call_timeout = _tour_fmt(_toss_call_timeout)
on_finish = _tour_fmt(on_finish)
