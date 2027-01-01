"""ᴍᴀᴛʀɪx ᴀᴜᴄᴛɪᴏɴ ʙᴏᴛ
- Flow: Become Auctioneer (or /openreg) -> tournament NAME -> tournament GROUP -> tournament CHANNEL -> number of teams
  -> player registration goes live
  -> host adds teams ANY time before the start: /addaucteam [Team_Name]
  -> then each captain: /addcap [Team_Code] [@Username | reply to his message | User_ID]
  -> optional /addvc [Team_Code] [@Username] -> /addset (manual or import registered players)
  -> /startauction (asks purse, base price, max / min players if not set yet)
- Before every set the bot posts the full set, pins it and starts bidding SET_WAIT seconds (60) later
- Sets are added as "1. Name | Username | Userid" lists (/addset) or via DM registration
- Player cards carry the player's profile picture (common default picture via /addfile player)
- /end_auction posts the final squads and sends squad PDFs + the unsold list PDF
- Auctioneer controls Budget / Squad / Timer / Gap live (/settings)
- Fully automatic, timer-based bidding in the group
- Small-caps font, bold text, emojis, plus images / GIFs / video

- SUDO: only the owner (OWNER_ID) and sudo users can run auctions: /addsudo @user, /rmsudo @user, /sudo
- /start in a group = auction setup buttons; /start in the bot's DM = Player Registration button
  (host: /openreg asks tournament name, group id, channel id, then opens registration;
  players in DM: /register -> join group+channel and verify -> done (name + username are taken from their
  Telegram profile automatically); then posts to the log channel set with /setlog;
  everyone gets the default base price; sets are random)

Run:  python bot.py   (token is read from .env)
"""
import asyncio
import copy
import csv
import html
import io
import dataclasses
import json
import logging
import os
import random
import re
import string
import sys
import time
import types
from dataclasses import dataclass, field
from pathlib import Path

from telegram import BotCommand
from miniapp import Btn, auto_style
from telegram import InlineKeyboardMarkup as Markup
from telegram import InputMediaDocument, Update
from telegram.error import RetryAfter, TimedOut
from telegram.constants import ParseMode
from telegram.ext import (Application, CallbackQueryHandler, CommandHandler,
                          ContextTypes, ConversationHandler, Defaults,
                          MessageHandler, TypeHandler, filters)

try:  # optional: live lot cards need Pillow
    from graphics import lot_card
except Exception:  # pragma: no cover
    lot_card = None

try:  # optional: /end_auction PDFs need reportlab
    import graphics as reports
    if not reports._RL_OK:
        raise ImportError("reportlab is not installed")
except Exception:  # pragma: no cover
    reports = None

logging.basicConfig(format="%(asctime)s %(levelname)s %(message)s", level=logging.INFO)
log = logging.getLogger("auction")


def _load_env(path=".env"):
    """Tiny .env loader (no extra dependency)."""
    if os.path.exists(path):
        for line in open(path, encoding="utf-8"):
            line = line.strip()
            if line and not line.startswith("#") and "=" in line:
                k, v = line.split("=", 1)
                os.environ.setdefault(k.strip(), v.strip())


_load_env()
BRAND = os.getenv("BRAND", "Matrix Auction Bot")
TOURNAMENT = os.getenv("TOURNAMENT", "Matrix Premier League")  # this bot runs ONE tournament
OWNER_IDS: set = set()  # filled by register(): the cricket bot's owners can control every auction
OWNER_ID = 0  # (kept for the messages below; set by register() to the first owner)
# These are only the DEFAULTS. The auctioneer changes them live, per group, with
# /setbudget /setsquad /settimer /setgap /setbase (see /settings) - no code edit needed.
BUDGET = int(os.getenv("BUDGET", 100))        # points per manager
SQUAD_SIZE = int(os.getenv("SQUAD_SIZE", 4))  # players each manager must buy
BID_TIMER = int(os.getenv("BID_TIMER", 20))   # seconds; resets on every bid
GAP = int(os.getenv("GAP", 5))                # pause between lots
DEFAULT_BASE = int(os.getenv("DEFAULT_BASE", 1))  # base price when a set line has none
SET_SIZE = int(os.getenv("SET_SIZE", 15))          # players per random set (registered / default pool)
SET_WAIT = int(os.getenv("SET_WAIT", 60))        # seconds between pinning a set and its first lot
MIN_BASE = 1                                  # cheapest possible player
BASE_OPTIONS_ALL = [int(x) for x in os.getenv("BASE_OPTIONS", "1,2,3,5,8,10").split(",")
                    if x.strip().isdigit()]


def base_options(a) -> list:
    return [b for b in BASE_OPTIONS_ALL if b <= a.budget] or [1]


ROLE_PLAIN = {"WK": "Wicketkeeper", "BAT": "Batter", "AR": "All-rounder", "BOWL": "Bowler"}
ROLE_EMOJI = {"WK": "🧤", "BAT": "🏏", "AR": "⚡", "BOWL": "🎯"}
ROLES = {k: f"{ROLE_EMOJI[k]} {v}" for k, v in ROLE_PLAIN.items()}
SET_TITLES = {"WK": "Wicketkeepers", "BAT": "Batters", "AR": "All-rounders", "BOWL": "Bowlers"}
ROLE_PLAIN["PL"], ROLE_EMOJI["PL"] = "Player", "🏏"  # generic role for "Name | Username | Userid" sets

DEFAULT_PLAYERS = [
    ("Virat Kohli", "BAT", 10), ("Rohit Sharma", "BAT", 10),
    ("Jasprit Bumrah", "BOWL", 10), ("Ravindra Jadeja", "AR", 8),
    ("Hardik Pandya", "AR", 8), ("Rishabh Pant", "WK", 8),
    ("Shubman Gill", "BAT", 6), ("Mohammed Siraj", "BOWL", 5),
    ("Kuldeep Yadav", "BOWL", 5), ("KL Rahul", "WK", 6),
    ("Suryakumar Yadav", "BAT", 6), ("Axar Patel", "AR", 4),
    ("Arshdeep Singh", "BOWL", 4), ("Ishan Kishan", "WK", 3),
    ("Washington Sundar", "AR", 2), ("Yuzvendra Chahal", "BOWL", 3),
]

# ======================================================================
#  STYLE: small-caps font, bold, protected names/commands
# ======================================================================
_SC = "ᴀʙᴄᴅᴇꜰɢʜɪᴊᴋʟᴍɴᴏᴘǫʀꜱᴛᴜᴠᴡxʏᴢ"
assert len(_SC) == 26
SC_TABLE = {ord(c): s for c, s in zip(string.ascii_lowercase, _SC)}
SC_TABLE.update({ord(c.upper()): s for c, s in zip(string.ascii_lowercase, _SC)})
_TOKENS = re.compile(r"(<[^>]+>|&#?\w+;|\x01.*?\x02)", re.S)


DIV = "━━━━━━ ✦ ━━━━━━"  # card divider


def sc(text: str) -> str:
    """Button / alert text: Title Case for short labels, a normal sentence otherwise."""
    if "." in text:
        return re.sub(r"[a-z]", lambda m: m.group().upper(), text, count=1)
    return re.sub(r"(?<![\w'’@/_])[a-z]", lambda m: m.group().upper(), text)


def nm(x) -> str:
    """Mark user-supplied text (names, notes): escaped and NOT small-capsed."""
    return "\x01" + html.escape(str(x)) + "\x02"


def cmd(name: str) -> str:
    """Mark a /command so it stays tappable (not small-capsed)."""
    return "\x01/" + name + "\x02"


def fancy(text: str) -> str:
    """Removes the name / command markers. The small-caps font is applied by bot.py, like everywhere else."""
    return "".join(part[1:-1] if part.startswith("\x01") else part for part in _TOKENS.split(text))


def btn(label: str, **kw):
    return Btn(sc(label), style=auto_style(label, kw.get("callback_data")), **kw)


async def say(bot, chat_id, text, **kw):
    return await bot.send_message(chat_id, fancy(text), parse_mode=ParseMode.HTML, **kw)


async def rep(message, text, **kw):
    return await message.reply_text(fancy(text), parse_mode=ParseMode.HTML, **kw)


async def send_long(bot, chat_id, text, limit=3500):
    """Send long text in several messages. A <blockquote> that has to be split is closed at the end
    of one message and re-opened in the next, so Telegram never rejects the HTML."""
    def flush(chunk):
        return chunk + ("</blockquote>" if chunk.count("<blockquote>") > chunk.count("</blockquote>") else "")

    chunk, reopen = "", False
    for line in text.split("\n"):
        if len(chunk) + len(line) + 1 > limit and chunk.strip():
            reopen = chunk.count("<blockquote>") > chunk.count("</blockquote>")
            await say(bot, chat_id, flush(chunk))
            chunk = "<blockquote>" if reopen else ""
        chunk += line + "\n"
    if chunk.strip():
        await say(bot, chat_id, chunk)


# ======================================================================
#  MEDIA: photos / GIFs / video.  Drop your own files in ./media with the
#  same names (or set MEDIA_<NAME>=https://... in .env) to override.
# ======================================================================
MEDIA_DIR = Path(__file__).resolve().parent / "media"  # bundled banners / GIFs (read-only)
DATA = Path(os.environ.get("DATA_DIR", "."))  # persistent folder (same DATA_DIR as the cricket bot)
CUSTOM_DIR = DATA / "auction_media"          # files added with /addfile (auction chats)
MEDIA_CFG = DATA / "auction_media_config.json"  # remembers /addfile choices across restarts
MEDIA_EXTS = ("mp4", "gif", "png", "jpg", "jpeg", "webp")
FILE_IDS: dict[str, str] = {}  # cache so files upload to Telegram only once

# slot -> (label, where it shows up)
MEDIA_SLOTS = {
    "welcome": ("🖼 Welcome banner", "/help and /start"),
    "register": ("📝 Registration banner", "when registration opens + player DM"),
    "sets": ("📦 Sets banner", "when registration closes / sets are built"),
    "intro": ("🎬 Intro video", "the moment /startauction begins"),
    "live": ("🔴 New-set banner", "every time a new set starts"),
    "bid": ("💰 NEW BID GIF", "every time a bid is placed"),
    "sold": ("🔨 SOLD GIF", "when a player is sold"),
    "unsold": ("❌ UNSOLD GIF", "when a player gets no bids"),
    "trophy": ("🏆 Final GIF", "end of auction, before the final squads"),
    "player": ("🧢 Default player picture", "player card of anyone with no profile picture"),
    "lobby": ("🏏 Lobby picture", "the pinned auction lobby card"),
}
SLOT_ALIAS = {"default": "player", "noprofile": "player", "profile": "player", "avatar": "player"}


import miniapp as _storage  # MongoDB or json files, chosen by MONGO_URI in .env


def _db():
    return _storage.get_store()


def _load_cfg() -> dict:
    d = _db().load_json("auction_media_config", {})
    return d if isinstance(d, dict) else {}


MEDIA_DATA: dict = _load_cfg()  # {"<chat_id>" | "global": {slot: {"file", "kind"}}}


def _save_cfg():
    _db().save_json("auction_media_config", MEDIA_DATA)


def kind_of(src) -> str:
    ext = str(src).split("?")[0].rsplit(".", 1)[-1].lower()
    return {"mp4": "video", "gif": "animation"}.get(ext, "photo")


EXT_MEDIA = None  # set by the cricket bot: key -> "kind:file_id" (files added with /addfile auc_<key>)


def find_media(key: str, chat_id=None):
    """(source, kind) for `key`, or None. Order: this group's /addfile, owner's global
    /addfile, MEDIA_<KEY> in .env, then ./media/<key>.<ext>."""
    if EXT_MEDIA:  # /addfile aucsold, aucwelcome, ... (random one if several were added)
        ext = EXT_MEDIA(key)
        if ext:
            kind, fid = ext.split(":", 1)
            return fid, (kind if kind in ("video", "animation") else "photo")
    for scope in (str(chat_id), "global"):
        ent = MEDIA_DATA.get(scope, {}).get(key)
        if ent and (CUSTOM_DIR / ent["file"]).exists():
            return CUSTOM_DIR / ent["file"], ent["kind"]
    url = os.getenv(f"MEDIA_{key.upper()}")
    if url:
        return url, kind_of(url)
    for ext in MEDIA_EXTS:
        p = MEDIA_DIR / f"{key}.{ext}"
        if p.exists():
            return p, kind_of(p)
    return None


async def send_media(bot, chat_id, key, caption, reply_markup=None, source=None, media_chat=None,
                     strict=False):
    """Send the picture/GIF/video for `key` with a caption.
    Falls back to a plain text message (unless strict=True, then returns (None, False)).
    Returns (message, sent_as_media)."""
    found = (source, "photo") if source is not None else find_media(key, media_chat or chat_id)
    cap = fancy(caption)
    if found is not None:
        src, kind = found
        send = {"video": bot.send_video, "animation": bot.send_animation}.get(kind, bot.send_photo)
        cache_key = None if isinstance(src, io.BytesIO) else str(src)
        try:
            msg = await send(chat_id, FILE_IDS.get(cache_key, src), caption=cap,
                             parse_mode=ParseMode.HTML, reply_markup=reply_markup)
            if cache_key and cache_key not in FILE_IDS:
                if msg.animation:
                    FILE_IDS[cache_key] = msg.animation.file_id
                elif msg.video:
                    FILE_IDS[cache_key] = msg.video.file_id
                elif msg.photo:
                    FILE_IDS[cache_key] = msg.photo[-1].file_id
            return msg, True
        except Exception as e:
            log.warning("media %s failed (%s), falling back to text", key, e)
    if strict:
        return None, False
    return await bot.send_message(chat_id, cap, parse_mode=ParseMode.HTML,
                                  reply_markup=reply_markup), False


# ======================================================================
#  DATA
# ======================================================================
def load_fallback_players():
    """Used only if nobody registered. players.json: [{"name","role","base"}]"""
    if os.path.exists("players.json"):
        with open("players.json", encoding="utf-8") as f:
            return json.load(f)
    return [{"name": n, "role": r, "base": b} for n, r, b in DEFAULT_PLAYERS]


def norm_role(p) -> str:
    return p.get("role") if p.get("role") in ROLE_PLAIN else "PL"


def pname(p) -> str:
    """Player name with @username (plain text, not small-capsed)."""
    return nm(p["name"] + (f" (@{p['username']})" if p.get("username") else ""))


def ment(p) -> str:
    """Clickable mention (pings the player) when we know their Telegram id."""
    if p.get("uid"):
        return ("\x01" + f'<a href="tg://user?id={int(p["uid"])}">{html.escape(p["name"])}</a>'
                + (html.escape(f" (@{p['username']})") if p.get("username") else "") + "\x02")
    return pname(p)


def _alpha(text: str, upper: int, lower: int, digit: int | None) -> str:
    out = []
    for ch in str(text):
        if "A" <= ch <= "Z":
            out.append(chr(upper + ord(ch) - 65))
        elif "a" <= ch <= "z":
            out.append(chr(lower + ord(ch) - 97))
        elif "0" <= ch <= "9" and digit:
            out.append(chr(digit + ord(ch) - 48))
        else:
            out.append(ch)
    return "".join(out)


def mbold(text) -> str:
    return str(text)


def mbolditalic(text) -> str:
    return str(text)


def mono(text) -> str:
    return str(text)


def bid_text(p: dict, t, user, amount: int) -> str:
    """The 'New Bid' post: styled names, @usernames on their own line."""
    pu = f"\n       (@{p['username']})" if p.get("username") else ""
    bu = f"\n       (@{user.username})" if user.username else ""
    return (f"💰 {nm(mono('New Bid'))}\n{DIV}\n"
            f"<blockquote>{ROLE_EMOJI[p['role']]} Player ➳ {nm(mbold(p['name']))}{nm(pu)}\n"
            f"🏆 Team ➳ {nm(mbolditalic(t.name))}\n"
            f"🎯 Bidder ➳ {nm(mbold(user.full_name))}{nm(bu)}</blockquote>\n"
            f"<blockquote>💵 Current Bid ➳ {nm(mono(amount))} pts</blockquote>")


def set_label(s, i) -> str:
    return s["name"] if s.get("num") else f"Set {i + 1}: {s['name']}"


def build_sets(players, size=None):
    """Shuffle everyone and cut them into RANDOM sets of `size` players (the last set may be smaller).
    Roles don't matter for the sets any more."""
    size = max(int(size or SET_SIZE), 1)
    pool = [dict(p) for p in players]
    random.shuffle(pool)
    for pid, p in enumerate(pool, 1):
        p["id"], p["role"] = pid, norm_role(p)
    sets = []
    for n, k in enumerate(range(0, len(pool), size), 1):
        queue = pool[k:k + size]
        sets.append({"num": n, "name": f"Set {n}", "queue": queue, "total": len(queue),
                     "announced": False})
    return sets


@dataclass
class Team:
    name: str
    code: str = ""  # short team code (Sydney Thunders -> ST), used in /addvc ST @Username
    budget: int = BUDGET  # always set from the auction's /setbudget when the team is added
    squad: list = field(default_factory=list)  # (player dict, price)
    # people who can bid for this team (added by the owner / auctioneer with /addteam, /addvc)
    manager_username: str = ""
    manager_id: int | None = None   # filled in the first time we see that user in the group
    manager_name: str = ""
    vc_username: str = ""
    vc_id: int | None = None
    vc_name: str = ""
    bidders: list = field(default_factory=list)  # extra bidders (/addbidder): [{"username","id","name"}] - bid only, not in the squad
    logo: str = ""  # Telegram file_id of the team logo (set before), shown on the saved squad


@dataclass
class Auction:
    host: int
    status: str = "lobby"  # lobby | running | finished
    teams: dict = field(default_factory=dict)      # team key (lower-case name) -> Team
    players: dict = field(default_factory=dict)    # registered cricketers
    reg_open: bool = False
    reg_group: dict | None = None    # tournament group players must join: {id, title, link}
    reg_channel: dict | None = None  # tournament channel players must join
    reg_minutes: int = 0             # auto-close minutes given with /openreg
    reg_configured: bool = False     # name / group / channel already asked once
    reg_close_at: float = 0.0        # epoch time the auto-close fires (so a restart can re-arm it)
    sets: list = field(default_factory=list)         # sets in play
    reg_sets: list = field(default_factory=list)     # built from registrations
    custom_sets: list = field(default_factory=list)  # host-provided sets
    set_idx: int = 0
    current: dict | None = None
    bid: int = 0
    bidder: str | None = None       # key of the team that holds the top bid
    bidder_by: str = ""             # who placed it (manager or vice-captain)
    msg_id: int | None = None
    lot_media: bool = False
    # live settings (auctioneer changes them with /setbudget, /setsquad, /settimer, /setgap, /setbase)
    budget: int = BUDGET
    squad_size: int = SQUAD_SIZE
    bid_timer: int = BID_TIMER
    gap: int = GAP
    default_base: int = DEFAULT_BASE
    set_size: int = SET_SIZE
    custom_groups: dict = field(default_factory=dict)  # set number -> {"title", "players"}
    title: str = TOURNAMENT                          # fixed: the one tournament this bot runs
    host_name: str = ""
    co_hosts: list = field(default_factory=list)  # extra auctioneers: [{"id", "username", "name"}]
    unsold: list = field(default_factory=list)       # players nobody bid for
    photo_ids: dict = field(default_factory=dict)    # player uid -> profile photo file_id ("" = none)
    ended_early: bool = False
    sets_done: bool = False   # every set has been auctioned; waiting for /startunsold or /end_auction
    unsold_round: int = 0     # how many times /startunsold has been used
    min_players: int = 0     # minimum squad a team must reach (0 = same as the maximum)
    team_count: int = 0      # how many teams the host said will play
    wiz: str = ""            # setup question being asked right now ("" = done)
    wiz_user: int = 0        # who answers the setup questions
    set_wait: int = SET_WAIT  # pause between pinning a set and its first lot (seconds)
    pin_id: int | None = None  # message id of the pinned set
    purse_set: bool = False  # purse / base / max / min are confirmed before the start
    base_set: bool = False
    max_set: bool = False
    min_set: bool = False
    order_set: bool = False   # the set order was answered in /next
    set_order: list = field(default_factory=list)  # e.g. [2, 5, 4, 1, 3] (empty = as added)
    start_after_wiz: bool = False  # /startauction was typed, finish the questions then begin
    start_args: list = field(default_factory=list)
    bid_at: float = 0.0      # epoch time the lot clock was last (re)started: new lot or latest bid
    feed: list = field(default_factory=list)  # live activity for the mini app: new lot / bid / sold / unsold
    paused: bool = False     # /pauseauction: timers and bidding are frozen until /resumeauction
    mode: str = ""           # "reg" = Player Registration + Auction, "only" = Only Auction, "" = older flow
    reg_mode: str = ""       # "manual" (/register) or "auto" (new members are added + /register)
    retentions: int = 0      # retentions per team, the captain not counted
    lobby_id: int | None = None  # message id of the auction lobby card
    lobby_at: float = 0.0        # epoch time the lobby card was last posted
    lobby_media: bool = False    # the lobby card is a picture with a caption (edit the caption, not the text)


AUCTIONS: dict[int, Auction] = {}
GAME_BUSY = None  # set by register(): chat_id -> True while a cricket match is running there


# ---------- live registered-player sets ----------
# Every player who registers is put into the sets straight away (no need to wait for the close),
# so /auctionsets always shows the real sets. sync_reg_sets() keeps a.reg_sets in step with
# a.players after ANY change (register, edit, /addplayerreg, /deregister, /resetregistration).
def reg_key(r: dict):
    """Stable identity of a registered player: Telegram id, else @username, else name."""
    if r.get("uid"):
        return int(r["uid"])
    if r.get("username"):
        return "u:" + r["username"].lower()
    return "n:" + (r.get("name") or "").strip().lower()


def sync_reg_sets(a: "Auction"):
    if a.status != "lobby":
        return
    size = max(int(a.set_size or SET_SIZE), 1)
    live = {}
    for r in a.players.values():
        live.setdefault(reg_key(r), r)
    placed = set()
    for s in a.reg_sets:  # drop de-registered players, refresh edited names
        keep = []
        for p in s["queue"]:
            r = live.get(reg_key(p))
            if r is None and p.get("username"):
                r = live.get("u:" + p["username"].lower())
            if r is None or reg_key(r) in placed:
                continue
            placed.add(reg_key(r))
            p["uid"], p["username"], p["name"] = r.get("uid"), r.get("username") or "", r["name"]
            keep.append(p)
        s["queue"], s["total"] = keep, len(keep)
    a.reg_sets = [s for s in a.reg_sets if s["queue"]]
    fresh = [r for k, r in live.items() if k not in placed]
    if fresh and not a.reg_sets and len(fresh) > 1:  # first batch (e.g. a restored list): random deal
        a.reg_sets = build_sets(fresh, size)
    else:
        random.shuffle(fresh)
        for r in fresh:
            open_sets = [s for s in a.reg_sets if len(s["queue"]) < size]
            if open_sets:
                s = random.choice(open_sets)
            else:
                s = {"num": 0, "name": "", "queue": [], "total": 0, "announced": False}
                a.reg_sets.append(s)
            p = dict(r)
            p["role"] = norm_role(r)
            p["id"] = 1 + max([q.get("id", 0) for x in a.reg_sets + a.custom_sets for q in x["queue"]] + [0])
            s["queue"].append(p)
            s["total"] = len(s["queue"])
    for n, s in enumerate(a.reg_sets, 1):
        s["num"], s["name"] = n, f"Set {n}"
        s.setdefault("announced", False)


def reg_spot(a: "Auction", r: dict):
    """(set index, position in set, set) of a registered player, or None."""
    k = reg_key(r)
    for i, s in enumerate(a.reg_sets):
        for j, p in enumerate(s["queue"], 1):
            if reg_key(p) == k:
                return i, j, s
    return None


def find_registered(a: "Auction", user):
    return a.players.get(user.id) or next(
        (r for r in a.players.values() if same_player(r, user.username or "", user.id)), None)


# ---------- keep auctions + registrations across restarts / redeploys ----------
# Every auction (lobby = setup / teams / player registration, running = live bidding, finished =
# squads waiting for /end_auction) is saved in the same store as the other settings (MongoDB if
# MONGO_URI is set, else a json file in the data folder). Saved on every important change
# (registration, bid, sold / unsold, new lot) and again by a 10-second autosave.
STATE_KEY = "auction_state"
_LAST_SAVED = ""
BACKUP_SOON = None  # set by bot.py: asks for a Telegram backup a few seconds from now (host wipes the disk)


def _snapshot() -> dict:
    """Plain-JSON copy of every auction (int keys -> str, tuples -> lists) so MongoDB accepts it."""
    raw = {str(cid): dataclasses.asdict(a) for cid, a in AUCTIONS.items()}
    return json.loads(json.dumps(raw, default=str))


def save_auctions(force: bool = False):
    global _LAST_SAVED
    try:
        data = _snapshot()
        blob = json.dumps(data, sort_keys=True)
        if blob == _LAST_SAVED and not force:
            return
        _db().save_json(STATE_KEY, data)
        _LAST_SAVED = blob
        if BACKUP_SOON:  # also copy it off the server (the host wipes the disk on every restart)
            live = any(x.status == "running" for x in AUCTIONS.values())
            BACKUP_SOON(30 if live else 4)  # live bidding changes every few seconds: back up less often
    except Exception as e:
        log.error("[auction] COULD NOT SAVE auctions (store=%s): %r", getattr(_db(), "kind", "?"), e,
                  exc_info=True)


def _restore_auction(d: dict) -> Auction:
    d = {k: v for k, v in d.items() if k in {f.name for f in dataclasses.fields(Auction)}}
    tnames = {f.name for f in dataclasses.fields(Team)}
    teams = {}
    for k, t in (d.get("teams") or {}).items():
        t = {x: y for x, y in t.items() if x in tnames}
        t["squad"] = [tuple(x) for x in t.get("squad", [])]
        teams[k] = Team(**t)
    d["teams"] = teams
    for t in teams.values():
        if not t.code:
            t.code = make_code(teams.values(), t.name, skip=t)
    d["players"] = {(int(k) if str(k).lstrip("-").isdigit() else k): v
                    for k, v in (d.get("players") or {}).items()}
    d["photo_ids"] = {int(k): v for k, v in (d.get("photo_ids") or {}).items()}
    d["custom_groups"] = {(int(k) if str(k).isdigit() else k): v
                          for k, v in (d.get("custom_groups") or {}).items()}
    return Auction(**d)


def load_auctions(app):
    """Called once at start-up: bring back saved auctions, re-arm the registration auto-close and
    resume any auction that was running when the bot stopped."""
    global _LAST_SAVED
    log.warning("[auction] storage in use: %s", getattr(_db(), "kind", "?"))
    try:
        data = _db().load_json(STATE_KEY, {})
    except Exception as e:
        log.error("[auction] could not load saved auctions: %r", e, exc_info=True)
        return
    log.warning("[auction] found %d saved auction(s) in storage", len(data) if isinstance(data, dict) else 0)
    for cid, d in (data if isinstance(data, dict) else {}).items():
        try:
            AUCTIONS[int(cid)] = a = _restore_auction(d)
        except Exception as e:
            log.warning("skipped a saved auction (%s): %s", cid, e)
            continue
        if not app.job_queue:
            continue
        if a.status != "finished" and a.reg_open and a.reg_close_at:
            app.job_queue.run_once(auto_close_reg, max(a.reg_close_at - time.time(), 5),
                                   chat_id=int(cid), name=f"reg-{cid}")
        if a.status == "running":
            app.job_queue.run_once(_resume_running, 8, chat_id=int(cid), name=f"resume-{cid}")
    try:
        _LAST_SAVED = json.dumps(_snapshot(), sort_keys=True)
    except Exception:
        _LAST_SAVED = ""
    if AUCTIONS:
        log.info("restored %d auction(s) from the last run", len(AUCTIONS))


async def _resume_running(ctx):
    """After a restart: tell the group and carry on. A lot that was open keeps its bid and gets a
    fresh timer; otherwise the next player is called."""
    chat_id = ctx.job.chat_id
    a = AUCTIONS.get(chat_id)
    if not a or a.status != "running":
        return
    if a.paused:
        return await say(ctx.bot, chat_id,
                         "♻️ <b>BOT RESTARTED — AUCTION RESTORED</b>\n"
                         "<blockquote>⏸ The auction is still <b>paused</b>. "
                         f"Use {cmd('resumeauction')} to continue.</blockquote>")
    try:
        if a.current:
            arm_lot(ctx, chat_id, a)
            await say(ctx.bot, chat_id,
                      "♻️ <b>BOT RESTARTED — AUCTION RESTORED</b>\n"
                      f"<blockquote>All teams, purses and sold players are safe.\n"
                      f"🧢 <b>{pname(a.current)}</b> is still up"
                      + (f" · 💰 top bid <b>{a.bid}</b> ({nm(a.teams[a.bidder].name)})" if a.bidder else "")
                      + f" · ⏱ timer reset to <b>{a.bid_timer}s</b></blockquote>")
        else:
            await say(ctx.bot, chat_id,
                      "♻️ <b>BOT RESTARTED — AUCTION RESTORED</b>\n"
                      "<blockquote>All teams, purses and sold players are safe. Continuing...</blockquote>")
            await nominate(ctx)
    except Exception as e:
        log.warning("could not resume auction %s: %s", chat_id, e)


async def _autosave(ctx):
    save_auctions()


def max_bid(a: Auction, t: Team) -> int:
    """Keep enough points to reach the minimum squad at the cheapest price."""
    slots_left = (a.min_players or a.squad_size) - len(t.squad) - 1
    return t.budget - max(slots_left, 0) * MIN_BASE


def cancel_jobs(ctx, name):
    for j in ctx.job_queue.get_jobs_by_name(name):
        j.schedule_removal()


# ---------- SUDO: who may use the auction bot ----------
# The owner (OWNER_ID in .env) is always allowed. Everyone else needs the owner to run
# /addsudo @Username. Players (DM registration) and team managers / vice-captains (/bid,
# /team, /purse) do NOT need sudo - sudo is for people who run auctions.
SUDO_FILE = DATA / "auction_sudo.json"


def _load_sudo() -> list:
    data = _db().load_json("auction_sudo", [])
    if not isinstance(data, list):
        return []
    return [e for e in data if isinstance(e, dict) and (e.get("id") or e.get("username"))]


SUDO: list = _load_sudo()  # [{"id": int | None, "username": str, "name": str}]


def _save_sudo():
    _db().save_json("auction_sudo", SUDO)


def is_owner(user_id: int) -> bool:
    return user_id in OWNER_IDS


def is_sudo(user_id: int) -> bool:
    return is_owner(user_id) or any(e.get("id") == user_id for e in SUDO)


def sudo_entry(username: str = "", user_id: int | None = None):
    un = username.lower()
    for e in SUDO:
        if (user_id and e.get("id") == user_id) or (un and (e.get("username") or "").lower() == un):
            return e
    return None


async def sudo_bind(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    u = update.effective_user
    if u and not u.is_bot:
        for chat_id, a in list(AUCTIONS.items()):
            if a.status != "lobby":
                continue
            for r in pool_records(a):
                if r.get("uid") == u.id and needs_name(r):
                    r["name"], r["username"] = u.full_name[:40], u.username or r.get("username", "")
                    save_auctions(force=True)
                    await update_lobby(ctx.bot, chat_id)
    """Runs before every other handler: links a sudo @username to its Telegram id the first time
    that person talks to the bot (ids are what we trust afterwards, so a later username change
    or reuse can't take over the access)."""
    user = update.effective_user
    if not user or user.is_bot:
        return
    un, changed = (user.username or "").lower(), False
    for e in SUDO:
        if e.get("id") is None and un and (e.get("username") or "").lower() == un:
            e["id"], e["name"], changed = user.id, user.full_name, True
        elif e.get("id") == user.id and user.username and e.get("username") != user.username:
            e["username"], changed = user.username, True
    if changed:
        _save_sudo()


NO_SUDO = ("🔒 <b>No access.</b> Only the owner and sudo users can use this bot.\n"
           f"👑 Ask the owner to add you with {cmd('addsudo')} [@Username].")


def _sudo_target(msg, args):
    """(username, user_id, name) from '/addsudo @user' or from replying to that person's message;
    None if neither was given, 'bad' if the username is malformed."""
    if args:
        un = args[0].lstrip("@").strip()
        if not USER_RE.match(un):
            return "bad"
        uid, name = None, ""
        for seen in SEEN.values():  # already seen talking in a group? then we know the id
            if un.lower() in seen:
                uid, name = seen[un.lower()]
                break
        return un, uid, name
    src = msg.reply_to_message.from_user if msg.reply_to_message else None
    if src and not src.is_bot:
        return src.username or "", src.id, src.full_name
    return None


async def addsudo(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/addsudo @Username  (owner only). Reply to someone's message with /addsudo to add them by id."""
    msg = update.message
    if not is_owner(update.effective_user.id):
        return await rep(msg, "🚫 Only the <b>owner</b> can add sudo users.")
    target = _sudo_target(msg, ctx.args)
    if target is None or target == "bad":
        return await rep(msg,
            ("🚫 That doesn't look like a Telegram username.\n\n" if target == "bad" else "")
            + "🛡 <b>ADD SUDO</b>\n"
            f"{cmd('addsudo')} [@Username]\n"
            f"Example: {cmd('addsudo')} {nm('@raj_k')}\n"
            "💡 Or reply to their message with the command.\n"
            f"📋 {cmd('sudo')} — list · {cmd('rmsudo')} — remove")
    un, uid, name = target
    if uid and is_owner(uid):
        return await rep(msg, "😅 That's the owner — the owner always has full access.")
    if sudo_entry(un, uid):
        return await rep(msg, f"😅 {nm('@' + un if un else name)} is already a sudo user.")
    SUDO.append({"id": uid, "username": un, "name": name})
    _save_sudo()
    who = nm("@" + un) if un else nm(name or uid)
    await rep(msg,
        f"✅ {who} is now a <b>sudo user</b> 🛡\n"
        + ("🔗 Linked and ready." if uid else
           "⏳ They're linked automatically as soon as they message me (or talk in a group I'm in).")
        + f"\n📋 {cmd('sudo')}")


async def rmsudo(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/rmsudo @Username  (owner only)."""
    msg = update.message
    if not is_owner(update.effective_user.id):
        return await rep(msg, "🚫 Only the <b>owner</b> can remove sudo users.")
    target = _sudo_target(msg, ctx.args)
    if target is None or target == "bad":
        return await rep(msg, f"🗑 Usage: {cmd('rmsudo')} [@Username]  ·  📋 {cmd('sudo')}")
    un, uid, _ = target
    e = sudo_entry(un, uid)
    if not e:
        return await rep(msg, f"🤷 {nm('@' + un if un else uid)} isn't a sudo user. See {cmd('sudo')}.")
    SUDO.remove(e)
    _save_sudo()
    await rep(msg, f"🗑 {nm('@' + e['username'] if e.get('username') else e.get('name') or e.get('id'))} "
                   "is no longer a sudo user.")


async def sudo_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/sudo = list the sudo users. Reply to someone's message with /sudo = give them sudo (owner only)."""
    if update.message.reply_to_message and not ctx.args:
        return await addsudo(update, ctx)
    return await sudo_list(update, ctx)


async def sudo_list(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/sudo - owner and sudo users can see who has access."""
    msg = update.message
    if not is_sudo(update.effective_user.id):
        return await rep(msg, NO_SUDO)
    lines = ["🛡 <b>SUDO USERS</b>",
             f"👑 Owner: <code>{OWNER_ID}</code>" if OWNER_ID else "👑 Owner: <i>not set (OWNER_ID in .env)</i>"]
    if not SUDO:
        lines.append(f"\n📭 No sudo users yet. Owner: {cmd('addsudo')} [@Username]")
    for n, e in enumerate(SUDO, 1):
        label = nm("@" + e["username"]) if e.get("username") else nm(e.get("name") or e.get("id"))
        state = "✅" if e.get("id") else "⏳ waiting for their first message"
        lines.append(f"{n}. {label} {state}")
    await rep(msg, "\n".join(lines))


async def group_auction(update: Update, create=False):
    """Return the auction for this group chat (optionally creating it).
    Creating / controlling an auction needs sudo (or the owner)."""
    chat = update.effective_chat
    if chat.type == "private":
        await rep(update.message, "👥 Please use this command in your <b>group</b>.")
        return None
    if create and not is_sudo(update.effective_user.id):
        ex = AUCTIONS.get(chat.id)
        if not (ex and is_cohost(ex, update.effective_user.id)):
            await rep(update.message, NO_SUDO)
            return None
    a = AUCTIONS.get(chat.id)
    if not a and create:
        a = AUCTIONS[chat.id] = Auction(host=update.effective_user.id,
                                        host_name=update.effective_user.full_name)
    return a


def is_cohost(a: Auction, user_id: int) -> bool:
    """An extra auctioneer added with /addauctioneer (works for this auction only, no sudo needed)."""
    return bool(user_id) and any(e.get("id") == user_id for e in (a.co_hosts or []))


def is_host(a: Auction, user_id: int) -> bool:
    """The auctioneer who started this auction, a co-auctioneer added with /addauctioneer, or the
    owner. The main auctioneer must still have sudo; co-auctioneers get their access from him."""
    if is_cohost(a, user_id):
        return True
    return is_sudo(user_id) and (user_id == a.host or is_owner(user_id))


# ---------- teams: managers + vice-captains ----------
SEEN: dict = {}  # chat_id -> {username_lower: (user_id, full_name)}; lets us link @usernames to ids


def remember_user(chat_id: int, user):
    if user and user.username and not user.is_bot:
        SEEN.setdefault(chat_id, {})[user.username.lower()] = (user.id, user.full_name)


def tkey(name: str) -> str:
    return re.sub(r"[\s_]+", " ", name).strip().lower()


def make_code(teams, name: str, skip=None) -> str:
    """Team code from the name: 'Sydney Thunders' -> 'ST', 'Royal Challengers Bangalore' -> 'RCB',
    'Chennai' -> 'CHE'. If it is taken, more letters / a number are added ('ST' -> 'STH' -> 'ST2')."""
    taken = {t.code.upper() for t in teams if t is not skip and t.code}
    taken |= {tkey(t.name).upper() for t in teams if t is not skip}
    words = re.findall(r"[A-Za-z0-9]+", name)
    if not words:
        base = "T"
    elif len(words) == 1:
        base = words[0][:3].upper()
    else:
        base = "".join(w[0] for w in words[:4]).upper()
    if base not in taken:
        return base
    tail = (words[-1] if words else "").upper()
    for k in range(1, len(tail)):  # ST -> STH -> STHU ...
        if base + tail[k] not in taken:
            return base + tail[k]
        base_k = base + tail[1:k + 1]
        if base_k not in taken:
            return base_k
    n = 2
    while f"{base}{n}" in taken:
        n += 1
    return f"{base}{n}"


def resolve_team(a: Auction, text: str):
    """Find a team by its code (ST) or its full name (Sydney_Thunders). Name wins, then code."""
    text = (text or "").strip()
    if not text:
        return None
    t = a.teams.get(tkey(text))
    if t:
        return t
    up = text.upper()
    for t in a.teams.values():
        if t.code and t.code.upper() == up:
            return t
    return None


def feed_add(a: Auction, kind: str, text: str, **extra):
    """Live activity line for the mini app (kept short)."""
    a.feed.append({"t": int(time.time()), "k": kind, "x": text, **extra})
    del a.feed[:-40]


def parse_team_args(args, a=None):
    """['@raj', 'Mumbai_Indians'] -> ('Mumbai Indians', 'raj').  The username comes FIRST
    (/addcap [Username] [Team Name]); the old order (team first, @username last) still works.
    Give the auction as `a` and a team CODE works too: /addvc ST @raj  or  /addvc ST raj."""
    if len(args) < 2:
        return None
    if a and len(args) == 2 and not args[0].startswith("@") and not args[1].startswith("@") \
            and resolve_team(a, args[0]) and not resolve_team(a, args[1]):
        args = [args[1], args[0]]  # "/addvc ST raj" -> username raj, team ST
    if args[0].startswith("@") or not args[-1].startswith("@"):
        user, rest = args[0], args[1:]
    else:
        user, rest = args[-1], args[:-1]
    user = user.lstrip("@").strip()
    name = re.sub(r"[^\w \-'.&]", "", re.sub(r"[\s_]+", " ", " ".join(rest))).strip()[:30]
    if not name or not USER_RE.match(user):
        return None
    return name, user


def who_has(a: Auction, username: str, uid: int | None = None):
    """(Team, 'manager'|'vice-captain') if this @username (or Telegram id) is already on a team."""
    un = (username or "").lower()
    for t in a.teams.values():
        if (un and t.manager_username.lower() == un) or (uid and t.manager_id == uid):
            return t, "manager"
        if (un and t.vc_username.lower() == un) or (uid and t.vc_id == uid):
            return t, "vice-captain"
    return None, None


def find_team(a: Auction, user):
    """(Team, 'manager'|'vice-captain') for this Telegram user, else (None, None).
    Matches by id, or by @username the first time (then remembers the id)."""
    un = (user.username or "").lower()
    for t in a.teams.values():
        if t.manager_id == user.id or (un and t.manager_username.lower() == un and t.manager_id in (None, user.id)):
            t.manager_id, t.manager_name = user.id, user.full_name
            return t, "manager"
        if t.vc_id == user.id or (un and t.vc_username.lower() == un and t.vc_id in (None, user.id)):
            t.vc_id, t.vc_name = user.id, user.full_name
            return t, "vice-captain"
    return None, None


def find_bidder_team(a: Auction, user):
    """Team this user may BID for. By default its captain and vice-captain. When the host has set
    bidders with /addbidder (max 2 per team), ONLY those people can bid for that team."""
    un = (user.username or "").lower()
    for t in a.teams.values():
        for e in t.bidders:
            if e.get("id") == user.id or (un and (e.get("username") or "").lower() == un
                                          and e.get("id") in (None, user.id)):
                e["id"], e["name"] = user.id, user.full_name
                return t
    t, _role = find_team(a, user)
    if t and t.bidders:  # the host picked the bidders of this team: captain / VC no longer bid
        return None
    return t


def people_line(t: Team) -> str:
    vc = nm("@" + t.vc_username) if t.vc_username else "—"
    cap = (nm("@" + t.manager_username) if t.manager_username
           else nm(t.manager_name) if t.manager_name else "—")
    return f"🧢 Captain: {cap} · 🎖 VC: {vc}"


# ======================================================================
#  HELP
# ======================================================================
async def help_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await send_media(ctx.bot, update.effective_chat.id, "welcome",
        f"🏏 <b>{nm(BRAND)}</b> 🏆\n"
        "Tournament auctions with live bidding, right in your group chat.\n\n"
        f"📖 {cmd('auc_help')} — <b>full step-by-step guide</b>\n\n"
        "👑 <b>HOST</b>\n"
        f"{cmd('start')} → tap <b>Auction</b> → <b>Player Registration + Auction</b> or <b>Only Auction</b> 🚀\n"
        f"{cmd('addauccap')} [Team_Name] [@Captain / User_ID] — add a team with its captain 👑\n"
        f"{cmd('retain')} / {cmd('unretain')} [Team_Code] [@Player] — retentions, the 1st is VC 🔒\n"
        f"{cmd('addaucpool')} [@Username] — add a player, mid-auction goes to the last set ➕\n"
        f"{cmd('addaucteam')} [Team_Name] — add a team any time before the start 🏟\n"
        f"{cmd('addcap')} [Team_Name or Code] [@Username / reply / User_ID] — add a team / set its captain 🧢\n"
        f"{cmd('rmcap')} [Team_Name or Code] — remove a team 🗑\n"
        f"{cmd('addvc')} / {cmd('changevc')} [Team_Code] [@Username] — vice-captain 🎖 (e.g. /addvc ST @amit)\n"
        f"{cmd('addbidder')} / {cmd('rmbidder')} [Team_Code] [@Username] — who may bid for a team (squad unchanged) 🎟\n"
        f"{cmd('teamcode')} — see / change team codes 🔖\n"
        f"{cmd('addset')} — add players: manually or import registered ones 📦\n"
        f"{cmd('openreg')} / {cmd('closereg')} — players land in the sets the moment they register 📝\n"
        f"{cmd('shufflesets')} — re-deal the registered players into fresh random sets 🔀\n"
        f"{cmd('setpurse')} [amount] — purse for every team 💰\n"
        f"{cmd('aucsets')} [@Username] — all sets, or the set a player is in 🔎\n"
        f"{cmd('aucteams')} — all teams at once (captain, VC, purse, slots, squad) 🏟\n"
        f"{cmd('setorder')} 1 2 5 4 — choose which sets are auctioned first 🔀\n"
        f"{cmd('auccap')} [Team_Name] @Username — change a team's captain 👑\n"
        f"{cmd('changeauctionner')} [Username] — hand the auction to another auctioneer 👑 (the owner can do it any time)\n"
        f"{cmd('removesquad')} [Team_Code] [Player_Number] — remove a player from a saved squad (numbers from /squad) 🗑\n"
        f"{cmd('starttrade')} / {cmd('endtrade')} — open / close the trade window between teams after the auction 🔁 (captains &amp; VCs use {cmd('trade')} in the bot's DM)\n"
        f"{cmd('editauc')} — change base price, gap, timer, players... ⚙️\n"
        f"{cmd('startauction')} — asks purse / base price if missing, then starts 🔨\n"
        f"{cmd('startunsold')} — after all sets: auction the unsold players again 🔁\n"
        f"{cmd('end_auction')} — end it + send the squad / unsold PDFs 📄\n"
        f"{cmd('playerlist')} — see who has registered 📋\n"
        f"{cmd('addplayerreg')} / {cmd('deregister')} [@Username] — add / remove a registered player by hand ✍️\n"
        f"{cmd('resetregistration')} — reply to an old player list to restore it ♻️\n"
        f"{cmd('addaucplayer')} [@Username] — add a player to the sets (before) or at the end of the auction (during it) ➕\n"
        f"{cmd('skip')} — skip the player up for bidding ⏭\n"
        f"{cmd('resold')} [@Username] — take back a sold player, refund the team, re-auction at the end ♻️\n"
        f"{cmd('addauction')} [Team_Code] [Username] [Price] — add a player straight into a team mid-auction (price optional, default free) ➕\n"
        f"{cmd('removeplayer')} [@Username] — remove a not-yet-sold player from a later set / the unsold list (auction keeps running) 🗑\n"
        f"{cmd('removeauc')} [Team_Code] [Player_Number] — remove a bought player by his /team number + refund (auction keeps running) 🗑\n"
        f"{cmd('pauseauction')} / {cmd('resumeauction')} — freeze / continue bidding and timers ⏸▶️\n"
        f"{cmd('cancelauc')} — cancel the whole auction (asks to confirm) 🛑\n"
        f"{cmd('squadsize')} [Tour_Code] [Size] — squad size of a saved tournament, Captain and Vice-Captain included 👥\n"
        f"{cmd('squadcap')} / {cmd('squadvc')} [Team_Code] [@Username] — change the Captain / Vice-Captain of a saved team 🧢\n"
        f"{cmd('deltour')} [Tour_Name or Tour_Code] — owner only: delete a saved tournament 🗑\n\n"
        f"🧢 <b>EVERYONE</b>: {cmd('auctionsets')} — browse all sets (next / previous + Register button) · "
        f"{cmd('teams')} — team cards\n"
        f"🧢 <b>CAPTAINS &amp; VICE-CAPTAINS</b>: {cmd('team')} · {cmd('purse')} · bid only with "
        f"{cmd('bid')} [points]\n\n"
        f"🛡 <b>ACCESS</b>: only the owner and <b>sudo</b> users can run auctions. "
        f"Owner: reply to someone's message with {cmd('sudo')} to give access · {cmd('addsudo')} [@Username] · "
        f"{cmd('rmsudo')} [@Username] · {cmd('sudo')} (list)\n"
        f"🧢 <b>PLAYERS</b>: {cmd('register')} or <b>Enter as Player</b> to join · {cmd('unregister')} to leave")


# ======================================================================
#  /start: welcome + setup panel (buttons).  /help keeps the command list.
# ======================================================================
class ArgCtx:
    """Context wrapper with custom args, so button / typed input can reuse the command handlers."""
    def __init__(self, ctx, args):
        self._c, self.args = ctx, args

    def __getattr__(self, name):
        return getattr(self._c, name)


SETUP_PROMPTS = {
    "name": ("✏️ <b>AUCTION NAME</b>", "Send the name, e.g. <i>Soul Strikers Premier League</i>"),
    "team": ("🏟 <b>ADD A TEAM</b>", "Send the <i>Team_Name</i>\nExample: Mumbai_Indians"),
    "cap": ("🧢 <b>SET A CAPTAIN</b>",
            "Send <i>Team_Code @username</i> (or the person's User ID)\nExample: MI @raj_k"),
    "vc": ("🎖 <b>VICE-CAPTAIN</b>", "Send <i>@vc_username Team_Name</i> — adds, or replaces, that team's VC"),
    "budget": ("💰 <b>PURSE</b>", "Send the points each team gets, e.g. 100"),
    "squad": ("👥 <b>SQUAD SIZE</b>", "Send how many players each team buys, e.g. 4"),
    "base": ("<b>BASE PRICE</b>", "Send the base price every registered player gets, e.g. 1"),
    "setsize": ("📦 <b>PLAYERS PER SET</b>", "Send how many players go in each random set, e.g. 5"),
    "timer": ("⏱ <b>BID TIMER</b>", "Send seconds after the last bid before SOLD, e.g. 20"),
    "gap": ("⏳ <b>GAP BETWEEN LOTS</b>", "Send seconds between players, e.g. 5"),
    "teams": ("🏟 <b>NUMBER OF TEAMS</b>", "Send how many teams will play (2-30)"),
    "min": ("👥 <b>MINIMUM PLAYERS</b>", "Send the fewest players a team must have, e.g. 4"),
    "wait": ("📌 <b>PAUSE AFTER PINNING A SET</b>", "Send the seconds before a set's first lot, e.g. 60"),
    "retain": ("🔒 <b>RETENTIONS PER TEAM</b>", "Send how many players each team can retain (captain not counted)"),
}


def panel_text(a: Auction) -> str:
    teams = ", ".join(t.name for t in a.teams.values())
    sets = a.custom_sets or a.reg_sets
    n_players = sum(x["total"] for x in sets)
    return (f"🏏 <b>{nm(BRAND)}</b> 🏆\n"
            "Welcome! Set up your auction with the buttons below 👇\n\n"
            f"🏆 Tournament: <b>{nm(a.title)}</b>\n"
            f"🏟 Teams: <b>{len(a.teams)}</b>" + (f" ({nm(teams)})" if teams else "") + "\n"
            f"💰 Purse: <b>{a.budget}</b> · 👥 Squad size: <b>{a.squad_size}</b>\n"
            f"Base: <b>{a.default_base}</b> · ⏱ Timer: <b>{a.bid_timer}s</b> · ⏳ Gap: <b>{a.gap}s</b>\n"
            f"📦 Sets: <b>{len(sets)}</b> · 🧢 Players: <b>{n_players}</b>\n"
            f"📝 Registration: <b>{'🔓 Open' if a.reg_open else '🔒 Closed'}</b> · "
            f"👥 Registered: <b>{len(a.players)}</b>\n"
            f"👑 Host: <b>{nm(a.host_name or 'owner')}</b>\n\n"
            f"📖 {cmd('help')} — all commands · {cmd('auc_help')} — full guide")


def panel_keyboard():
    def b(emoji, label, key):
        return Btn(f"{emoji} {sc(label)}", callback_data=f"su:{key}")
    return Markup([
        [b("🏟", "add team", "team"), b("🧢", "captain", "cap")],
        [b("🎖", "vice-captain", "vc"), b("💰", "purse", "budget")],
        [b("👥", "squad size", "squad"), b("🏷", "base price", "base")],
        [b("⏱", "timer", "timer"), b("⏳", "gap", "gap")],
        [b("📦", "players per set", "setsize"), b("📋", "add sets", "sets")],
        [b("🖼", "media", "media"), b("📝", "open registration", "openreg")],
        [b("🔒", "close registration", "closereg"), b("📦", "view sets", "viewsets")],
        [b("🏟", "teams", "teams"), b("🔨", "start auction", "start")],
        [b("❓", "help", "help")],
    ])


async def send_panel(bot, chat_id, a: Auction, media: bool = True):
    if media:
        return await send_media(bot, chat_id, "welcome", panel_text(a), reply_markup=panel_keyboard())
    return await say(bot, chat_id, panel_text(a), reply_markup=panel_keyboard())


async def welcome_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/start in a group: welcome message with the auction setup buttons."""
    a = await group_auction(update, create=True)
    if not a:
        return
    chat_id = update.effective_chat.id
    if a.mode and a.status == "lobby" and not a.wiz and is_host(a, update.effective_user.id):
        return await post_lobby(ctx.bot, chat_id, a)
    if not (a.mode or a.teams or a.players or a.custom_sets or a.status != "lobby"):
        card, kb = mode_card()
        return await send_media(ctx.bot, chat_id, "welcome", card, reply_markup=kb)
    await send_panel(ctx.bot, chat_id, a)


async def on_setup(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    chat, key = q.message.chat, q.data.split(":")[1]
    if key == "help":
        await q.answer()
        return await help_cmd(update, ctx)
    a = AUCTIONS.get(chat.id)
    if not a or not is_host(a, q.from_user.id):
        return await q.answer(sc("🚫 only the host can do that."), show_alert=True)
    await q.answer()
    if key == "start":
        if not (a.custom_sets or a.reg_sets):
            return await say(ctx.bot, chat.id,
                f"📦 Add the player sets first (tap <b>add sets</b>). To try the demo players use {cmd('startauction')} default.")
        fake = types.SimpleNamespace(effective_chat=chat, effective_user=q.from_user, message=q.message)
        return await startauction(fake, ArgCtx(ctx, []))
    if key == "sets":  # two ways to add sets
        return await say(ctx.bot, chat.id,
            "📦 <b>ADD SETS</b>\nHow do you want to add the players?",
            reply_markup=Markup([
                [Btn("📋 " + sc("import set from registered list"), callback_data="su:sets_reg")],
                [Btn("✍️ " + sc("add set manually"), callback_data="su:sets_manual")]]))
    if key == "sets_manual":
        return await say(ctx.bot, chat.id,
            "✍️ <b>ADD SET MANUALLY</b>\nSend the set as a message, one player per line:\n"
            f"<pre>{nm(SET_EXAMPLE)}</pre>"
            f"Then <b>reply</b> to it with {cmd('addset')} [Set_Number] [Set_Name], e.g. {cmd('addset')} 1 Marquee\n"
            f"More ways: {cmd('customsets')} (many sets at once) · {cmd('auc_help')}")
    if key == "sets_reg":  # build the sets from the players who registered in DM
        if a.status != "lobby":
            return await say(ctx.bot, chat.id, "🚫 The auction has already started.")
        if not a.players:
            return await say(ctx.bot, chat.id,
                "📭 <b>No registered players yet.</b>\n"
                f"Open registration with {cmd('openreg')} — players tap <b>Player Registration</b> in the bot's DM.")
        sync_reg_sets(a)
        sets = a.reg_sets
        total = sum(x["total"] for x in sets)
        await send_media(ctx.bot, chat.id, "sets",
            "📋 <b>REGISTERED PLAYERS IN SETS</b>\n"
            f"🧢 Players: <b>{total}</b> · 📦 Sets: <b>{len(sets)}</b> ({a.set_size} per set)\n"
            f"🔀 {cmd('shufflesets')} re-deals everyone randomly")
        await post_sets_pager(ctx, chat.id, a, q.from_user.id)
        note = (f"⚠️ Registration is still open — tap import again after {cmd('closereg')} to include late sign-ups.\n"
                if a.reg_open else "")
        return await say(ctx.bot, chat.id, f"{note}🔨 Ready? Tap <b>start auction</b> or send {cmd('startauction')}.")
    if key == "media":
        text, kb = slot_menu(str(chat.id))
        return await say(ctx.bot, chat.id, text, reply_markup=kb)
    if key in ("openreg", "closereg", "viewsets", "teams"):
        fake = types.SimpleNamespace(effective_chat=chat, effective_user=q.from_user, message=q.message)
        fn = {"openreg": openreg, "closereg": closereg, "viewsets": auctionsets_cmd, "teams": teams_cmd}[key]
        return await fn(fake, ArgCtx(ctx, []))
    if key not in SETUP_PROMPTS:
        return
    title, how = SETUP_PROMPTS[key]
    cur = ""
    if key in SETTINGS:
        cur = f"\nNow: <b>{getattr(a, SETTINGS[key][0])}</b>"
    elif key == "name" and a.title:
        cur = f"\nNow: <b>{nm(a.title)}</b>"
    ctx.user_data["setup"] = (chat.id, key)
    await say(ctx.bot, chat.id, f"{title}\n{how}{cur}\n<i>(send the value in this chat · send “cancel” to stop)</i>")


async def setup_input(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """The host's typed answer after tapping a setup button."""
    pend, msg = ctx.user_data.get("setup"), update.message
    wa = AUCTIONS.get(update.effective_chat.id)
    if wa and wa.wiz and wa.status != "lobby":  # the auction already started / ended: a setup question
        wa.wiz, wa.start_after_wiz = "", False   # that was left open must not swallow the host's messages
        save_auctions()
    elif wa and wa.wiz and msg and msg.text and update.effective_user.id == wa.wiz_user:
        return await wizard_input(update, ctx, wa)
    if not pend or not msg or not msg.text or pend[0] != update.effective_chat.id:
        return
    ctx.user_data.pop("setup", None)
    text = msg.text.strip()
    if text.lower() in ("cancel", "stop"):
        return await rep(msg, "🛑 Cancelled.")
    key, parts = pend[1], text.split()
    a = AUCTIONS.get(update.effective_chat.id)
    if key == "name":
        await setname(update, ArgCtx(ctx, parts))
    elif key == "team":
        await addaucteam(update, ArgCtx(ctx, parts))
    elif key == "cap":
        await addcap(update, ArgCtx(ctx, parts))
    elif key == "vc":
        parsed = parse_team_args(parts, a)
        t = resolve_team(a, parsed[0]) if a and parsed else None
        await set_vc(update, ArgCtx(ctx, parts), change=bool(t and t.vc_username))
    elif key == "teams":
        await editauc(update, ArgCtx(ctx, ["teams"] + parts[:1]))
    elif key in SETTINGS:
        await make_setter(key)(update, ArgCtx(ctx, parts[:1]))
    a = AUCTIONS.get(update.effective_chat.id)
    if a and len(pend) > 2:  # came from /editauc: show the edit menu again
        text, kb = edit_menu(a)
        await say(ctx.bot, update.effective_chat.id, text, reply_markup=kb)
    elif a:  # show the refreshed panel so the host can carry on
        await send_panel(ctx.bot, update.effective_chat.id, a, media=False)


async def setname(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    a = await group_auction(update, create=True)
    if not a:
        return
    if not is_host(a, update.effective_user.id):
        return await rep(update.message, "🚫 Only the <b>host</b> can do that.")
    await rep(update.message, f"🏆 This bot runs one tournament: <b>{nm(TOURNAMENT)}</b>. The name is fixed.")


# ======================================================================
#  GROUP: managers + registration control
# ======================================================================
async def join(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Managers can't join by themselves any more - the owner / auctioneer adds them."""
    await rep(update.message,
        "🚫 Managers can't join by themselves.\n"
        f"👑 The owner or auctioneer adds your team with {cmd('addaucteam')} [Team_Name] and makes you its captain with {cmd('addcap')} [Team_Code] [@Username].")


async def addteam(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/addteam [Captain_Username] [Team_Name] - old one-step way (team + captain together).
    The new flow is /addaucteam [Team_Name] then /addcap [Team_Code] [@Username]."""
    a = await host_auction(update)
    if not a:
        return
    if a.team_count and len(a.teams) >= a.team_count:
        return await rep(update.message,
            f"🚫 All <b>{a.team_count}</b> teams are added. Need more? {cmd('editauc')} teams [number]\n"
            f"🎖 Vice-captains: {cmd('addvc')} [Team_Code] [@Username] · 📦 Players: {cmd('addset')}")
    parsed = parse_team_args(ctx.args)
    if not parsed:
        return await rep(update.message,
            "🏟 <b>ADD A TEAM</b>\n"
            f"{cmd('addteam')} [Captain_Username] [Team_Name]\n"
            f"Example: {cmd('addteam')} @raj_k Mumbai_Indians\n\n"
            f"💡 Or in two steps: {cmd('addaucteam')} [Team_Name], then {cmd('addcap')} [Team_Code] [@Username]\n"
            f"🎖 Vice-captain (optional): {cmd('addvc')} [Username] [Team_Name]")
    name, user = parsed
    if tkey(name) in a.teams:
        return await rep(update.message, f"🚫 A team called <b>{nm(name)}</b> already exists.")
    other, role = who_has(a, user)
    if other:
        return await rep(update.message,
            f"🚫 {nm('@' + user)} is already the {role} of <b>{nm(other.name)}</b>.")
    t = Team(name=name, budget=a.budget, manager_username=user)
    t.code = make_code(a.teams.values(), name)
    seen = SEEN.get(update.effective_chat.id, {}).get(user.lower())
    if seen:
        t.manager_id, t.manager_name = seen
    a.teams[tkey(name)] = t
    n, total = len(a.teams), a.team_count
    if total and n >= total:
        nxt = (f"🎉 <b>All {total} teams are added!</b>\n"
               f"🎖 Vice-captains (optional): {cmd('addvc')} [Username] [Team_Name]\n"
               f"📦 Next, the players: {cmd('addset')}")
    else:
        nxt = (f"➕ Next team ({n + 1}/{total or '?'}): {cmd('addaucteam')} [Team_Name]\n"
               f"🎖 VC for this team: {cmd('addvc')} {nm(t.code)} @Username")
    await rep(update.message,
        f"✅ Team <b>{nm(name)}</b> added! 🏟\n🔖 Team code: <code>{html.escape(t.code)}</code>\n"
        f"🧢 Captain: {nm('@' + user)}\n"
        f"👥 Teams: <b>{n}/{total or '?'}</b>\n{nxt}")


async def addaucteam(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/addaucteam [Team_Name] - owner / auctioneer adds a team (no captain yet) any time before the
    auction starts, also while player registration is open. The captain comes next: /addcap."""
    a = await host_auction(update)
    if not a:
        return
    name = re.sub(r"[^\w \-'.&]", "", re.sub(r"[\s_]+", " ", " ".join(ctx.args or []))).strip()[:30]
    if not name:
        return await rep(update.message,
            "🏟 <b>ADD A TEAM</b>\n"
            f"{cmd('addaucteam')} [Team_Name]\n"
            f"Example: {cmd('addaucteam')} Mumbai_Indians\n\n"
            f"🧢 Then its captain: {cmd('addcap')} [Team_Code] [@Username / User_ID]")
    if a.team_count and len(a.teams) >= a.team_count:
        return await rep(update.message,
            f"🚫 All <b>{a.team_count}</b> teams are added. Need more? {cmd('editauc')} teams [number]")
    if tkey(name) in a.teams:
        return await rep(update.message, f"🚫 A team called <b>{nm(name)}</b> already exists.")
    if any(t.code.upper() == name.upper() for t in a.teams.values()):
        return await rep(update.message, f"🚫 <code>{html.escape(name.upper())}</code> is already a team code. Pick another name.")
    t = Team(name=name, budget=a.budget)
    t.code = make_code(a.teams.values(), name)
    a.teams[tkey(name)] = t
    save_auctions(force=True)
    n, total = len(a.teams), a.team_count
    nxt = (f"🎉 <b>All {total} teams are added!</b>\n" if total and n >= total
           else f"➕ Next team ({n + 1}/{total or '?'}): {cmd('addaucteam')} [Team_Name]\n")
    await rep(update.message,
        f"✅ Team <b>{nm(name)}</b> added! 🏟\n🔖 Team code: <code>{html.escape(t.code)}</code>\n"
        f"👥 Teams: <b>{n}/{total or '?'}</b>\n"
        f"🧢 Captain: {cmd('addcap')} {nm(t.code)} @Username (or his User ID, or reply to his message)\n{nxt}")


async def captain_person(update: Update, ctx: ContextTypes.DEFAULT_TYPE, rest: list):
    """Who /addcap names: '@Username', a User ID, a tag (text mention) or the message replied to.
    Returns (username, user_id, full_name), an error text (str), or None when nobody was named."""
    msg, chat_id = update.message, update.effective_chat.id
    tok = (rest[0] if rest else "").strip()

    def from_user(u):
        if u.is_bot:
            return "🚫 A bot can't be a captain."
        remember_user(chat_id, u)
        return (u.username or "", u.id, u.full_name)

    if tok.isdigit():  # User ID
        uid = int(tok)
        if uid < 10000:
            return "🚫 That doesn't look like a Telegram User ID."
        try:
            return from_user((await ctx.bot.get_chat_member(chat_id, uid)).user)
        except Exception:
            pass
        try:
            c = await ctx.bot.get_chat(uid)
            return (c.username or "", uid, getattr(c, "full_name", "") or c.title or "")
        except Exception:
            return ("", uid, "")  # unknown to me for now: he is matched by this id when he bids
    if tok.startswith("@"):
        un = tok.lstrip("@")
        if not USER_RE.match(un):
            return "🚫 That @Username doesn't look right."
        seen = SEEN.get(chat_id, {}).get(un.lower())
        return (un, seen[0] if seen else None, seen[1] if seen else "")
    for e in (msg.entities or []):  # tagged a person who has no @username
        if e.type == "text_mention" and e.user:
            return from_user(e.user)
    if tok:  # bare username
        if not USER_RE.match(tok):
            return "🚫 That @Username doesn't look right."
        seen = SEEN.get(chat_id, {}).get(tok.lower())
        return (tok, seen[0] if seen else None, seen[1] if seen else "")
    r = msg.reply_to_message
    if r and r.from_user:  # replied to his message
        return from_user(r.from_user)
    return None


async def addcap_new_team(update: Update, ctx: ContextTypes.DEFAULT_TYPE, a: Auction, args: list):
    """/addcap [Team_Name] [@Captain | User_ID | reply] when no such team exists yet: adds the team,
    with its captain if one is named."""
    if a.status != "lobby":
        return await rep(update.message, "🚫 New teams can only be added before the auction starts.")
    args = list(args)
    tok = []
    if args and (args[-1].startswith("@") or (args[-1].isdigit() and len(args[-1]) >= 5)):
        tok = [args.pop()]
    title = re.sub(r"[^\w \-'.&]", "", re.sub(r"[\s_]+", " ", " ".join(args))).strip()[:30]
    if not title:
        return await rep(update.message,
            "🏟 <b>ADD A TEAM</b>\n"
            f"{cmd('addcap')} [Team_Name] [@Captain or User_ID]\n"
            f"Example: {cmd('addcap')} Mumbai_Indians @raj_k\n"
            f"The captain is optional. Remove a team: {cmd('rmcap')} [Team_Name or Code]")
    person = None
    if tok or (update.message.reply_to_message and update.message.reply_to_message.from_user):
        person = await captain_person(update, ctx, tok)
        if isinstance(person, str):
            return await rep(update.message, person)
    if a.team_count and len(a.teams) >= a.team_count:
        return await rep(update.message,
            f"🚫 All <b>{a.team_count}</b> teams are added. {cmd('editauc')} teams [number] for more.")
    if any(x.code and x.code.upper() == title.upper() for x in a.teams.values()):
        return await rep(update.message, f"🚫 <code>{html.escape(title.upper())}</code> is already a team code. Pick another name.")
    if person and is_locked(a, person[0], person[1]):
        return await rep(update.message, "🚫 That person is already in a team.")
    t = Team(name=title, budget=a.budget)
    t.code = make_code(a.teams.values(), title)
    a.teams[tkey(title)] = t
    cap = ""
    if person:
        user, uid, name = person
        t.manager_username, t.manager_id, t.manager_name = user, uid, name
        drop_from_pool(a, user, uid)
        cap = f"\n🧢 Captain: {person_label(user, name, uid)}"
    save_auctions(force=True)
    await update_lobby(ctx.bot, update.effective_chat.id)
    n, total = len(a.teams), a.team_count
    await rep(update.message,
        f"✅ Team <b>{nm(t.name)}</b> added! 🏟\n🔖 Team code: <code>{html.escape(t.code)}</code>{cap}\n"
        f"👥 Teams: <b>{n}/{total or '?'}</b>"
        + ("" if person else f"\n🧢 Captain: {cmd('addcap')} {nm(t.code)} @Username")
        + f"\n🗑 Wrong name? {cmd('rmcap')} {nm(t.code)}")


async def addcap(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/addcap [Team_Code] [@Username | User_ID | reply to his message] - sets a team's captain."""
    a = await host_auction(update, lobby_only=False, sudo_ok=True)
    if not a:
        return
    if a.status == "finished":
        return await rep(update.message, "🚫 The auction is over.")
    usage = ("🧢 <b>SET A CAPTAIN</b>\n"
             f"{cmd('addcap')} [Team_Code] [@Username or User_ID]\n"
             f"Example: {cmd('addcap')} MI @raj_k\n"
             f"Or <b>reply</b> to the person's message with {cmd('addcap')} MI\n\n"
             f"🏟 New team first: {cmd('addaucteam')} [Team_Name] · 📋 {cmd('teams')}")
    args = list(ctx.args or [])
    if not args:
        return await rep(update.message, usage)
    t, rest = resolve_team(a, args[0]), args[1:]
    if not t and len(args) >= 2:  # also accept: /addcap @raj_k MI
        t, rest = resolve_team(a, args[-1]), args[:-1]
    if not t:  # not an existing team: /addcap [Team_Name] [@Captain] adds the team (and its captain)
        return await addcap_new_team(update, ctx, a, args)
    person = await captain_person(update, ctx, rest)
    if person is None:
        return await rep(update.message, usage)
    if isinstance(person, str):
        return await rep(update.message, person)
    user, uid, name = person
    if t.manager_username or t.manager_id:
        cur = t.manager_name or ("@" + t.manager_username if t.manager_username else str(t.manager_id))
        return await rep(update.message,
            f"🚫 <b>{nm(t.name)}</b> already has a captain: {nm(cur)}.\n"
            f"Change it with {cmd('auccap')} {nm(t.code)} @Username")
    other, role = who_has(a, user, uid)
    if other:
        who = nm("@" + user) if user else nm(name or uid)
        return await rep(update.message,
            f"🚫 {who} is already the {role} of <b>{nm(other.name)}</b>.")
    t.manager_username, t.manager_id, t.manager_name = user, uid, name
    if a.mode and a.status == "lobby":
        drop_from_pool(a, user, uid)
    save_auctions(force=True)
    label = nm("@" + user) if user else nm(name or f"ID {uid}")
    have = sum(1 for x in a.teams.values() if x.manager_username or x.manager_id)
    total = len(a.teams)
    left = [x for x in a.teams.values() if not (x.manager_username or x.manager_id)]
    if left:
        nxt = f"➕ Next: {cmd('addcap')} {nm(left[0].code)} @Username  ({nm(left[0].name)})\n"
    elif a.team_count and total < a.team_count:
        nxt = f"➕ Next team ({total + 1}/{a.team_count}): {cmd('addaucteam')} [Team_Name]\n"
    else:
        nxt = (f"🎉 <b>Every team has a captain!</b>\n"
               f"🎖 Vice-captains (optional): {cmd('addvc')} [Team_Code] [@Username]\n")
    await rep(update.message,
        f"✅ Captain of <b>{nm(t.name)}</b> (<code>{html.escape(t.code)}</code>) is {label} 🧢\n"
        f"👥 Captains: <b>{have}/{total}</b>\n{nxt}"
        "💡 The captain (and the vice-captain) can bid for the team.")


async def removeteam(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    a = await host_auction(update)
    if not a:
        return
    t = resolve_team(a, " ".join(ctx.args)) if ctx.args else None
    if t:
        a.teams.pop(tkey(t.name), None)
    if not t:
        return await rep(update.message, f"🗑 Usage: {cmd('removeteam')} [Team_Name or Code] · see {cmd('teams')}")
    await rep(update.message, f"🗑 Team <b>{nm(t.name)}</b> removed.")


async def rmcap(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/rmcap [Team_Name or Code] - removes a team (and its captain / vice-captain / retentions)
    before the auction starts. Any sudo user may do it."""
    a = await host_auction(update, sudo_ok=True)
    if not a:
        return
    t = resolve_team(a, " ".join(ctx.args)) if ctx.args else None
    if not t:
        return await rep(update.message,
            f"🗑 <b>REMOVE A TEAM</b>\n{cmd('rmcap')} [Team_Name or Code] · see {cmd('teams')}")
    kept = sum(1 for _p, _ in t.squad)
    a.teams.pop(tkey(t.name), None)
    save_auctions(force=True)
    await update_lobby(ctx.bot, update.effective_chat.id)
    left = len(a.teams)
    await rep(update.message,
        f"🗑 Team <b>{nm(t.name)}</b> removed"
        + (f" with its {kept} retained player(s)" if kept else "") + ".\n"
        f"👥 Teams: <b>{left}/{a.team_count or '?'}</b> · add one with {cmd('addcap')} [Team_Name] [@Captain]")


async def set_vc(update: Update, ctx: ContextTypes.DEFAULT_TYPE, change: bool):
    """/addvc and /changevc [Team_Name] [Username] - owner / auctioneer, also during the auction."""
    a = await host_auction(update, lobby_only=False, sudo_ok=True)
    if not a:
        return
    me = "changevc" if change else "addvc"
    if a.status == "finished":
        return await rep(update.message, "🚫 The auction is over.")
    parsed = parse_team_args(ctx.args, a)
    if not parsed:
        return await rep(update.message,
            f"🎖 <b>{'CHANGE' if change else 'ADD'} VICE-CAPTAIN</b>\n"
            f"{cmd(me)} [Team_Code] [@Vice-Captain_Username]\n"
            f"Example: {cmd(me)} ST @amit_s   (or {cmd(me)} @amit_s Mumbai_Indians)\n📋 {cmd('teams')}")
    name, user = parsed
    t = resolve_team(a, name)
    if not t:
        return await rep(update.message, f"🚫 No team called <b>{nm(name)}</b>. See {cmd('teams')}.")
    if change and not t.vc_username:
        return await rep(update.message, f"🚫 <b>{nm(t.name)}</b> has no vice-captain yet. Use {cmd('addvc')}.")
    if not change and t.vc_username:
        return await rep(update.message,
            f"🚫 <b>{nm(t.name)}</b> already has {nm('@' + t.vc_username)} as vice-captain. "
            f"Use {cmd('changevc')} to replace.")
    other, role = who_has(a, user)
    if other is t and role == "vice-captain":
        return await rep(update.message, f"😅 {nm('@' + user)} is already the vice-captain.")
    if other:
        return await rep(update.message,
            f"🚫 {nm('@' + user)} is already the {role} of <b>{nm(other.name)}</b>.")
    old = t.vc_username
    t.vc_username, t.vc_id, t.vc_name = user, None, ""
    seen = SEEN.get(update.effective_chat.id, {}).get(user.lower())
    if seen:
        t.vc_id, t.vc_name = seen
    await rep(update.message,
        f"✅ Vice-captain of <b>{nm(t.name)}</b> "
        + (f"changed: {nm('@' + old)} ➜ {nm('@' + user)}" if change else f"is {nm('@' + user)}")
        + " 🎖\n💡 Manager and vice-captain can both bid for the team.")


async def _bidder_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE, add: bool):
    """/addbidder and /rmbidder [Team_Code] [@Username]: who may bid for a team. Only the bidding
    right changes - the captain, vice-captain and squad of the team stay exactly as they are."""
    a = await host_auction(update, lobby_only=False, sudo_ok=True)
    if not a:
        return
    me = "addbidder" if add else "rmbidder"
    msg = update.message
    if a.status == "finished":
        return await rep(msg, "🚫 The auction is over.")
    args = list(ctx.args or [])
    parsed = parse_team_args(args, a)
    if not parsed:
        t = resolve_team(a, " ".join(args)) if args else None
        if t and not add:  # /rmbidder ST -> list the team's extra bidders
            who = "\n".join(f"• {nm('@' + e['username'])}" for e in t.bidders) or "— none —"
            return await rep(msg, f"🎟 <b>BIDDERS of {nm(t.name)}</b>\n<blockquote>{who}</blockquote>"
                                  f"🗑 {cmd(me)} [Team_Code] [@Username]")
        return await rep(msg,
            f"🎟 <b>{'ADD' if add else 'REMOVE'} BIDDER</b>\n"
            f"{cmd(me)} [Team_Code] [@Username]\n"
            f"Example: {cmd(me)} ST @amit_s\n📋 {cmd('teams')}\n"
            "<i>Max 2 bidders per team. Once set, only they can bid for it (captain, VC and squad don't change). "
            "Remove them all to go back to captain + VC.</i>")
    name, user = parsed
    t = resolve_team(a, name)
    if not t:
        return await rep(msg, f"🚫 No team called <b>{nm(name)}</b>. See {cmd('teams')}.")
    low = user.lower()
    entry = next((e for e in t.bidders if (e.get("username") or "").lower() == low), None)
    if add:
        if len(t.bidders) >= 2:
            return await rep(msg, f"🚫 <b>{nm(t.name)}</b> already has <b>2 bidders</b> (the maximum). "
                                  f"Remove one first with {cmd('rmbidder')} [Team_Code] [@Username].")
        other, role = who_has(a, user)
        if other and other is not t:
            return await rep(msg, f"🚫 {nm('@' + user)} is already the {role} of <b>{nm(other.name)}</b>.")
        for ot in a.teams.values():
            if any((e.get("username") or "").lower() == low for e in ot.bidders):
                return await rep(msg, f"🚫 {nm('@' + user)} already bids for <b>{nm(ot.name)}</b>. "
                                      f"Remove them first with {cmd('rmbidder')}.")
        e = {"username": user, "id": None, "name": ""}
        seen = SEEN.get(update.effective_chat.id, {}).get(low)
        if seen:
            e["id"], e["name"] = seen
        t.bidders.append(e)
        save_auctions(force=True)
        return await rep(msg, f"✅ {nm('@' + user)} can now <b>bid for {nm(t.name)}</b> 🎟 "
                              f"(<b>{len(t.bidders)}/2</b> bidders)\n"
                              "<i>Only the bidders you set can bid now. Squad, captain and VC are unchanged.</i>")
    if not entry:
        return await rep(msg, f"🤷 {nm('@' + user)} isn't an extra bidder of <b>{nm(t.name)}</b>.")
    t.bidders.remove(entry)
    save_auctions(force=True)
    await rep(msg, f"🗑 {nm('@' + user)} can no longer bid for <b>{nm(t.name)}</b>.\n"
                   + ("<i>Captain and vice-captain bid again.</i>" if not t.bidders
                      else "<i>Squad, captain and VC are unchanged.</i>"))


async def addbidder(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await _bidder_cmd(update, ctx, add=True)


async def rmbidder(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await _bidder_cmd(update, ctx, add=False)


async def auccap(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/auccap [Team_Name] @Username - change a team's captain (owner / auctioneer, also during the auction)."""
    a = await host_auction(update, lobby_only=False, sudo_ok=True)
    if not a:
        return
    if a.status == "finished":
        return await rep(update.message, "🚫 The auction is over.")
    args = list(ctx.args or [])
    usage = (f"👑 <b>CHANGE CAPTAIN</b>\n{cmd('auccap')} [Team_Code or Team_Name] @Username\n"
             f"Example: {cmd('auccap')} Mumbai_Indians @raj_k\n📋 {cmd('teams')}")
    if len(args) < 2:
        return await rep(update.message, usage)
    if args[-1].startswith("@") or not args[0].startswith("@"):
        user, rest = args[-1], args[:-1]
    else:
        user, rest = args[0], args[1:]
    user = user.lstrip("@").strip()
    name = re.sub(r"[\s_]+", " ", " ".join(rest)).strip()
    if not name or not USER_RE.match(user):
        return await rep(update.message, usage)
    t = resolve_team(a, name)
    if not t:
        return await rep(update.message, f"🚫 No team called <b>{nm(name)}</b>. See {cmd('teams')}.")
    if t.manager_username.lower() == user.lower():
        return await rep(update.message, f"😅 {nm('@' + user)} is already the captain of <b>{nm(t.name)}</b>.")
    other, role = who_has(a, user)
    if other and other is not t:
        return await rep(update.message,
            f"🚫 {nm('@' + user)} is already the {role} of <b>{nm(other.name)}</b>.")
    promoted = bool(other is t and role == "vice-captain")
    old = t.manager_name or ("@" + t.manager_username if t.manager_username else "—")
    if promoted:  # the vice-captain moves up, the VC seat becomes free
        t.vc_username, t.vc_id, t.vc_name = "", None, ""
    t.manager_username, t.manager_id, t.manager_name = user, None, ""
    seen = SEEN.get(update.effective_chat.id, {}).get(user.lower())
    if seen:
        t.manager_id, t.manager_name = seen
    save_auctions(force=True)
    await rep(update.message,
        f"✅ <b>New captain!</b> 👑\n<blockquote>🏟 Team · <b>{nm(t.name)}</b>\n"
        f"👑 {nm(old)} ➜ <b>{nm('@' + user)}</b></blockquote>"
        + ("🎖 They were the vice-captain, so that seat is now free.\n" if promoted else "")
        + "💡 Only the new captain and the vice-captain can bid for this team now.")


async def teamcode(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/teamcode [Team_Name or Code] [NEW_CODE] - owner / auctioneer changes a team's short code."""
    a = await host_auction(update, lobby_only=False)
    if not a:
        return
    args = list(ctx.args or [])
    if len(args) < 2:
        rows = "\n".join(f"<code>{html.escape(t.code)}</code> — {nm(t.name)}" for t in a.teams.values()) or "—"
        return await rep(update.message,
            f"🔖 <b>TEAM CODES</b>\n<blockquote>{rows}</blockquote>\n"
            f"Change one: {cmd('teamcode')} ST SYD")
    new = re.sub(r"[^A-Za-z0-9]", "", args[-1]).upper()[:5]
    t = resolve_team(a, " ".join(args[:-1]))
    if not t:
        return await rep(update.message, f"🚫 No such team. See {cmd('teams')}.")
    if len(new) < 2:
        return await rep(update.message, "🚫 A code needs 2–5 letters or numbers.")
    for o in a.teams.values():
        if o is not t and (o.code.upper() == new or tkey(o.name).upper() == new):
            return await rep(update.message, f"🚫 <code>{new}</code> is already used by <b>{nm(o.name)}</b>.")
    t.code = new
    save_auctions(force=True)
    await rep(update.message, f"✅ <b>{nm(t.name)}</b> code is now <code>{new}</code> 🔖")


async def addvc(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await set_vc(update, ctx, change=False)


async def changevc(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await set_vc(update, ctx, change=True)


def pool_size(a: Auction) -> int:
    if a.status != "lobby":
        return sum(len(s["queue"]) for s in a.sets) + (1 if a.current else 0)
    return max(sum(s["total"] for s in a.reg_sets), sum(s["total"] for s in a.custom_sets))


def team_block(i: int, a: Auction, t: Team) -> str:
    cap = t.manager_name or ("@" + t.manager_username if t.manager_username else "—")
    vc = t.vc_name or ("@" + t.vc_username if t.vc_username else "")
    lines = [f"<b>{i} · {nm(t.name.upper())}</b> · <code>{html.escape(t.code)}</code>",
             f"👑 Captain: <b>{nm(cap)}</b>"]
    if vc:
        lines.append(f"🎖 Vice Captain: <b>{nm(vc)}</b>")
    lines.append(f"💰 Purse <b>{t.budget}</b> · 👥 Squad <b>{len(t.squad)}/{a.squad_size}</b>")
    return "<blockquote>" + "\n".join(lines) + "</blockquote>"


def teams_head(a: Auction) -> str:
    ready = a.team_count and len(a.teams) >= a.team_count
    state = {"lobby": ("Teams are set" if ready else f"Teams {len(a.teams)}/{a.team_count} added")
             if a.team_count else f"{len(a.teams)} teams added",
             "running": "Auction is LIVE", "finished": "Auction complete"}[a.status]
    return (f"🏆 <b>{nm(a.title)}</b>\n<i>{state}</i>\n"
            f"<b>Squad {a.squad_size} · Purse {a.budget} · Base {a.default_base}</b>\n\n"
            f"<b>Teams {len(a.teams)} · Pool {pool_size(a)}</b>\n")


async def send_blocks(bot, chat_id, head: str, blocks: list, limit: int = 3500):
    """Post blockquote cards in as few messages as fit (a card is never cut in half)."""
    chunk = head
    for b in blocks:
        if len(chunk) + len(b) + 1 > limit:
            await say(bot, chat_id, chunk)
            chunk = ""
        chunk += "\n" + b
    if chunk.strip():
        await say(bot, chat_id, chunk)


async def teams_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    a = AUCTIONS.get(update.effective_chat.id)
    if not a or not a.teams:
        return await rep(update.message, f"📭 No teams yet. Host: {cmd('addaucteam')} [Team_Name]")
    await send_blocks(ctx.bot, update.effective_chat.id, teams_head(a),
                      [team_block(i, a, t) for i, t in enumerate(a.teams.values(), 1)])


async def bind_seen(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Quietly remember who is who in the group so @usernames can be linked to ids."""
    if update.effective_chat and update.effective_user:
        remember_user(update.effective_chat.id, update.effective_user)
        a = AUCTIONS.get(update.effective_chat.id)
        if a:
            find_team(a, update.effective_user)


async def openreg(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/openreg [minutes] - asks the tournament name, group id and channel id, then opens registration.
    Used again later it just re-opens registration (/openreg setup asks the questions again)."""
    a = await group_auction(update, create=True)
    if not a:
        return
    chat_id = update.effective_chat.id
    if not is_host(a, update.effective_user.id):
        return await rep(update.message, "🚫 Only the <b>host</b> can do that.")
    if a.status != "lobby":
        return await rep(update.message, "🚫 The auction has already started.")
    if a.mode:  # lobby flow: just re-open and show the lobby again
        if a.wiz:
            return await rep(update.message, "✏️ Finish the setup question I asked first.")
        a.reg_open = True
        return await post_lobby(ctx.bot, chat_id, a)
    if not (a.reg_configured or a.teams or a.players or a.custom_sets):  # new auction
        card, kb = mode_card()
        return await send_media(ctx.bot, chat_id, "welcome", card, reply_markup=kb)
    if a.reg_open:
        return await rep(update.message, "📝 Registration is already open.")
    if a.wiz and a.wiz not in REG_WIZ:
        return await rep(update.message, "✏️ Finish the setup question I asked first.")
    a.reg_minutes = next((int(x) for x in ctx.args if x.isdigit()), 0)
    again = any(x.lower() == "setup" for x in ctx.args)
    a.wiz_user = update.effective_user.id
    if a.reg_configured and not again:
        return await open_registration(ctx, chat_id, a)
    await wiz_ask(ctx.bot, chat_id, a, "regname")  # name -> group -> channel -> number of teams -> open


async def open_registration(ctx: ContextTypes.DEFAULT_TYPE, chat_id: int, a: Auction):
    """Registration goes live: announcement + Register in DM button."""
    a.reg_open, a.reg_configured, a.wiz = True, True, ""
    cancel_jobs(ctx, f"reg-{chat_id}")
    link = f"https://t.me/{ctx.bot.username}?start=reg_{chat_id}"
    minutes = a.reg_minutes
    when = (f"⏳ Closes automatically in <b>{minutes} min</b>." if minutes
            else f"⏳ The host closes it with {cmd('closereg')}.")
    await send_media(ctx.bot, chat_id, "register",
        "📝 <b>PLAYER REGISTRATION IS OPEN!</b> 🔓\n"
        f"🏆 <b>{nm(a.title)}</b>\n{DIV}\n"
        f"<blockquote>{when}\n"
        "🧢 Cricketers — tap the button below, or send "
        f"{cmd('register')} to me in DM 👇\n"
        f"📋 You land in a set the moment you register — see them with {cmd('auctionsets')}</blockquote>",
        reply_markup=Markup([[Btn("📝 " + sc("register in dm"), url=link)]]))
    a.reg_close_at = (time.time() + minutes * 60) if minutes else 0.0
    if minutes:
        ctx.job_queue.run_once(auto_close_reg, minutes * 60, chat_id=chat_id,
                               name=f"reg-{chat_id}")
    save_auctions()


REG_WIZ = ("regname", "reggroup", "regchannel", "regteams")


async def resolve_join(bot, text: str, kind: str, here_id=None):
    """'<id | @username | t.me/name | here> [invite link]' -> ({id, title, link}, None) or (None, error)."""
    parts = text.split()
    ref = parts[0] if parts else ""
    if ref.lower() in ("here", "this") and here_id:
        ref = str(here_id)
    c = await _resolve_chat(bot, ref)
    if c is None:
        return None, ("🚫 I couldn't find that chat. Add me to it first (as admin for a channel), then "
                      f"send its numeric id, e.g. {nm('-1001234567890')}, or its @username.")
    if c.type not in (("group", "supergroup") if kind == "group" else ("channel",)):
        return None, f"🚫 That is a <b>{c.type}</b>, not a {kind}. Send the {kind}'s id."
    try:
        st = (await bot.get_chat_member(c.id, bot.id)).status
    except Exception:
        st = None
    if st not in ("member", "administrator", "creator"):
        return None, (f"🚫 I'm not in <b>{nm(c.title)}</b>. Add me there "
                      f"({'as admin' if kind == 'channel' else 'as a member or admin'}) and send the id again.")
    if kind == "channel" and st != "administrator":
        return None, (f"🚫 Make me an <b>admin</b> of <b>{nm(c.title)}</b> — otherwise I can't check "
                      "who has joined. Then send the id again.")
    link = next((x for x in parts[1:] if x.startswith("http")), "")
    if not link and c.username:
        link = f"https://t.me/{c.username}"
    if not link:
        link = getattr(c, "invite_link", "") or ""
    if not link:
        try:
            link = await bot.export_chat_invite_link(c.id)
        except Exception:
            link = ""
    if not link:  # the join button needs a link
        return None, (f"🚫 I couldn't get a join link for <b>{nm(c.title)}</b>. Either make me an admin with the "
                      "<b>Invite users</b> permission and send the id again, or send the id followed by the "
                      f"invite link, e.g. {nm('-1001234567890 https://t.me/+abc')}")
    return {"id": c.id, "title": c.title or str(c.id), "link": link}, None


async def reg_wizard_input(update: Update, ctx: ContextTypes.DEFAULT_TYPE, a: Auction) -> bool:
    """Host answers of the /openreg questions. True if the message was handled here."""
    msg, chat_id = update.message, update.effective_chat.id
    text = msg.text.strip()
    if a.wiz not in REG_WIZ:
        return False
    if text.lower() in ("cancel", "stop"):
        a.wiz = ""
        await rep(msg, f"🛑 Registration setup cancelled. Send {cmd('openreg')} to start again.")
        return True
    if a.wiz == "regname":
        a.title = text[:40]
        await rep(msg, f"✅ Tournament: <b>{nm(a.title)}</b>")
        await wiz_ask(ctx.bot, chat_id, a, "reggroup")
        return True
    if a.wiz == "regteams":
        if not text.isdigit() or not 2 <= int(text) <= 30:
            await rep(msg, "🚫 Send a number from 2 to 30.")
            return True
        if int(text) < len(a.teams):
            await rep(msg, f"🚫 You already added <b>{len(a.teams)}</b> teams. Send {len(a.teams)} or more.")
            return True
        a.team_count = int(text)
        await rep(msg, f"✅ Teams: <b>{a.team_count}</b>")
        await open_registration(ctx, chat_id, a)
        await say(ctx.bot, chat_id, flow_text(a))
        return True
    kind = "group" if a.wiz == "reggroup" else "channel"
    if text in ("-", "skip"):
        entry, err = None, None
    else:
        entry, err = await resolve_join(ctx.bot, text, kind, here_id=chat_id)
        if err:
            await rep(msg, err)
            return True
    if kind == "group":
        a.reg_group = entry
        await rep(msg, f"✅ Tournament group: <b>{nm(entry['title']) if entry else '—'}</b>"
)
        await wiz_ask(ctx.bot, chat_id, a, "regchannel")
        return True
    a.reg_channel = entry
    await rep(msg, f"✅ Tournament channel: <b>{nm(entry['title']) if entry else '—'}</b>"
)
    await wiz_ask(ctx.bot, chat_id, a, "regteams")
    return True


async def auto_close_reg(ctx: ContextTypes.DEFAULT_TYPE):
    a = AUCTIONS.get(ctx.job.chat_id)
    if a and a.reg_open:
        await close_registration(ctx, ctx.job.chat_id)


async def closereg(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    a = await group_auction(update)
    if not a:
        return await rep(update.message, f"🤷 No auction here. Use {cmd('addaucteam')} or {cmd('openreg')}.")
    if not is_host(a, update.effective_user.id):
        return await rep(update.message, "🚫 Only the <b>host</b> can do that.")
    if not a.reg_open:
        return await rep(update.message, "🚫 Registration isn't open.")
    cancel_jobs(ctx, f"reg-{update.effective_chat.id}")
    await close_registration(ctx, update.effective_chat.id)


async def close_registration(ctx: ContextTypes.DEFAULT_TYPE, chat_id: int):
    a = AUCTIONS[chat_id]
    a.reg_open, a.reg_close_at = False, 0.0
    if a.status != "lobby":  # the auction already started: nothing to rebuild, just close
        save_auctions()
        return await say(ctx.bot, chat_id,
                         "🔒 <b>REGISTRATION CLOSED!</b>\n"
                         f"<blockquote>🧢 Registered ➳ <b>{len(a.players)}</b>\n"
                         "📦 Late sign-ups were added to the upcoming sets.</blockquote>")
    sync_reg_sets(a)  # the sets were filled live while players registered - nothing is reshuffled
    sets = a.reg_sets
    save_auctions()
    if not sets:
        return await say(ctx.bot, chat_id, "🔒 Registration closed, but <b>nobody registered</b> 😢")
    total = sum(s["total"] for s in sets)
    await send_media(ctx.bot, chat_id, "sets",
        "🔒 <b>REGISTRATION CLOSED!</b>\n"
        f"🧢 Players: <b>{total}</b> · 📦 Sets: <b>{len(sets)}</b>\n"
        f"📋 Browse them with {cmd('auctionsets')} · 🔀 Host: {cmd('shufflesets')} re-deals them randomly")
    await post_sets_pager(ctx, chat_id, a)
    for i, s in enumerate(sets, 1):  # tell each player their set via DM
        for p in s["queue"]:
            try:
                await say(ctx.bot, p["uid"],
                    "🔒 <b>Registration closed!</b>\n"
                    f"📦 You're in <b>{set_label(s, i - 1)}</b>\n"
                    f"Base price: <b>{p.get('base') or a.default_base}</b>\n🍀 Good luck!")
            except Exception:
                pass


def players_text(a: "Auction") -> str:
    """The registered-players list (used in DM and in the group)."""
    state = "🔓 Open" if a.reg_open else "🔒 Closed"
    if not a.players:
        return (f"📋 <b>No players registered yet.</b>\n"
                f"<blockquote>Registration ➳ <b>{state}</b></blockquote>")
    lines = [f"📋 <b>REGISTERED PLAYERS</b>\n{DIV}\n"
             f"<blockquote>🏆 Tournament ➳ <b>{nm(a.title or TOURNAMENT)}</b>\n"
             f"🧢 Total ➳ <b>{len(a.players)}</b>\n"
             f"📝 Registration ➳ <b>{state}</b></blockquote>\n{DIV}"]
    for n, p in enumerate(a.players.values(), 1):
        lines.append(f"<b>{n}.</b> <b>{ment(p)}</b>")
    return "\n".join(lines)


async def players_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/playerlist (or /players). Everybody gets a card with a button that opens the full registered
    list in the bot's DM (the host / sudo users get the host panel version)."""
    a = await group_auction(update)
    if not a:
        return
    chat, user = update.effective_chat, update.effective_user
    if is_host(a, user.id) or is_sudo(user.id):
        state = "🔓 Open" if a.reg_open else "🔒 Closed"
        rows = [[Btn("👑 " + sc("view registered players"), style="success",
                     url=f"https://t.me/{ctx.bot.username}?start=pl_{chat.id}")]]
        if a.reg_open:
            rows.append([Btn("📝 " + sc("register players in dm"), style="primary",
                             url=f"https://t.me/{ctx.bot.username}?start=reg_{chat.id}")])
        return await rep(update.message,
            "👑 <b>PLAYER REGISTRATION · HOST PANEL</b> ✨\n"
            f"{DIV}\n"
            f"<blockquote>🏆 Tournament ➳ <b>{nm(a.title or TOURNAMENT)}</b>\n"
            f"🧢 Registered ➳ <b>{len(a.players)}</b>\n"
            f"📝 Registration ➳ <b>{state}</b></blockquote>\n"
            f"{DIV}\n"
            "🔐 <i>The full list is private: tap the button to open it in my DM.</i> 👇",
            reply_markup=Markup(rows))
    state = "🔓 Open" if a.reg_open else "🔒 Closed"  # normal players: same button, plain card
    rows = [[Btn("📋 " + sc("view registered players"), style="success",
                 url=f"https://t.me/{ctx.bot.username}?start=pl_{chat.id}")]]
    if a.reg_open:
        rows.append([Btn("📝 " + sc("register in dm"), style="primary",
                         url=f"https://t.me/{ctx.bot.username}?start=reg_{chat.id}")])
    await rep(update.message,
        "📋 <b>REGISTERED PLAYERS</b> ✨\n"
        f"{DIV}\n"
        f"<blockquote>🏆 Tournament ➳ <b>{nm(a.title or TOURNAMENT)}</b>\n"
        f"🧢 Registered ➳ <b>{len(a.players)}</b>\n"
        f"📝 Registration ➳ <b>{state}</b></blockquote>\n"
        f"{DIV}\n"
        "👇 <i>Tap the button to see the full list in my DM.</i>",
        reply_markup=Markup(rows))


async def players_dm(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """DM deep link /start pl_<chat_id> from the /players button: the registered list, for everyone."""
    user, msg = update.effective_user, update.effective_message
    try:
        chat_id = int((ctx.args or [""])[0][3:])
    except ValueError:
        return
    a = AUCTIONS.get(chat_id)
    if not a:
        return await rep(msg, "📭 <b>That auction no longer exists.</b>")
    await send_long(ctx.bot, user.id, players_text(a))
    await rep(msg, "✨ <b>That's everyone registered so far.</b>\n"
                   f"🔁 Send /players in the group again to get a fresh list.")


# ======================================================================
#  GROUP: start / cancel / info
# ======================================================================
# ---------- sets:  "1. Name | Username | Userid" ----------
def clean_set_name(name: str, default: str) -> str:
    cleaned = re.sub(r"[^\w \-'.]", "", name).strip()[:30]
    return cleaned or default


SET_RE = re.compile(r"^\s*set\b\s*(\d*)\s*[:\-]?\s*(.*)$", re.I)
NUM_RE = re.compile(r"^\s*\d+\s*[.)]\s*")
USER_RE = re.compile(r"^[A-Za-z0-9_]{3,32}$")
NO_USER = {"", "-", "none", "na", "n/a", "null", "nil"}
SET_EXAMPLE = ("1. Virat Kohli | @imVkohli | 123456789\n2. Rohit Sharma | @ImRo45 | 987654321\n"
               "3. Jasprit Bumrah | - | 555555555")


def parse_player_line(line: str, budget: int):
    """'1. Name | Username | Userid [| Base [| Note]]' -> player dict, or None if invalid."""
    parts = [x.strip() for x in NUM_RE.sub("", line, count=1).split("|", 4)]
    if len(parts) < 3 or not parts[0]:
        return None
    name, user, uid = parts[0][:40], parts[1].lstrip("@").strip(), parts[2]
    if user.lower() in NO_USER:
        user = ""
    elif not USER_RE.match(user):
        return None
    if not (uid.isdigit() and int(uid) > 0):
        return None
    base = None
    if len(parts) > 3 and parts[3]:
        if not (parts[3].isdigit() and 0 < int(parts[3]) <= budget):
            return None
        base = int(parts[3])
    return {"name": name, "username": user, "uid": int(uid), "base": base, "role": "PL",
            "note": parts[4][:100] if len(parts) > 4 else ""}


def parse_groups(body: str, budget: int):
    """Text -> ([{num, title, players}], bad_lines). 'Set 2' / 'Set: Marquee' lines start a set."""
    groups, errors, cur = [], [], None
    for raw in body.splitlines():
        line = raw.strip()
        if not line:
            continue
        m = SET_RE.match(line)
        if m and "|" not in line:
            cur = {"num": int(m.group(1)) if m.group(1) else None,
                   "title": clean_set_name(m.group(2), ""), "players": []}
            groups.append(cur)
            continue
        p = parse_player_line(line, budget)
        if not p:
            errors.append(line[:30])
            continue
        if cur is None:
            cur = {"num": None, "title": "", "players": []}
            groups.append(cur)
        cur["players"].append(p)
    return [g for g in groups if g["players"]], errors


def rows_to_groups(rows, budget: int):
    """CSV/JSON rows (set, name, username, userid, base, note) -> same shape as parse_groups."""
    groups, errors = {}, []
    for r in rows:
        r = {str(k or "").strip().lower(): v for k, v in dict(r).items()}
        line = " | ".join(str(r.get(k) or "").strip() for k in ("name", "username", "userid", "base", "note"))
        p = parse_player_line(line.rstrip(" |"), budget)
        if not p:
            errors.append(str(r.get("name") or "?")[:30])
            continue
        raw = str(r.get("set") or "").strip()
        key = int(raw) if raw.isdigit() else raw
        g = groups.setdefault(key, {"num": key if isinstance(key, int) else None,
                                    "title": "" if isinstance(key, int) else clean_set_name(raw, ""),
                                    "players": []})
        g["players"].append(p)
    return list(groups.values()), errors


def parse_custom_file(filename: str, data: bytes, budget: int):
    text = data.decode("utf-8-sig", errors="replace")
    if filename.lower().endswith(".json"):
        rows = json.loads(text)
        if isinstance(rows, dict):
            rows = rows.get("players", [])
        return rows_to_groups(rows, budget)
    return rows_to_groups(csv.DictReader(io.StringIO(text)), budget)


def build_custom_sets(groups: dict):
    sets, pid = [], 1
    for num in sorted(groups):
        g, queue = groups[num], []
        for p in g["players"]:
            p = dict(p)
            p["id"] = pid
            pid += 1
            queue.append(p)
        name = f"Set {num}" + (f" - {g['title']}" if g.get("title") else "")
        sets.append({"num": num, "name": name, "queue": queue, "total": len(queue),
                     "announced": False})
    return sets


def refresh_custom(a: Auction):
    a.custom_sets = build_custom_sets(a.custom_groups)


def add_group(a: Auction, num: int, title: str, players: list):
    """Save/replace set `num`. A Telegram userid can only be in one set. Returns skipped names."""
    seen = {p["uid"] for n, g in a.custom_groups.items() if n != num for p in g["players"]}
    keep, dups = [], []
    for p in players:
        if p["uid"] in seen:
            dups.append(p["name"])
        else:
            seen.add(p["uid"])
            keep.append(p)
    if keep:
        a.custom_groups[num] = {"title": title, "players": keep}
        refresh_custom(a)
    return dups


def set_lines(a: Auction, sets) -> list:
    lines = []
    for i, s in enumerate(sets):
        lines.append(f"📦 <b>{set_label(s, i).upper()}</b> ({s['total']})")
        for n, p in enumerate(s["queue"], 1):
            lines.append(f"   {n}. {ROLE_EMOJI[p['role']]} <b>{pname(p)}</b> · Base {p.get('base') or a.default_base}")
        lines.append("")
    return lines


async def host_auction(update: Update, lobby_only: bool = True, sudo_ok: bool = False):
    """Auction for this group, only if the sender is the host/owner (and still in the lobby).
    sudo_ok=True: any sudo user may do it (captains / retentions), not just the host."""
    a = await group_auction(update, create=True)
    if not a:
        return None
    if not (is_host(a, update.effective_user.id) or (sudo_ok and is_sudo(update.effective_user.id))):
        await rep(update.message, "🚫 Only the <b>host</b> can do that.")
        return None
    if lobby_only and a.status != "lobby":
        await rep(update.message, "🚫 The auction has already started.")
        return None
    return a


def bad_lines_note(errors, dups=()) -> str:
    out = ""
    if errors:
        out += f"\n⚠️ Skipped {len(errors)} bad line(s): {nm('; '.join(errors[:5]))}"
    if dups:
        out += f"\n⚠️ Already in another set (skipped): {nm('; '.join(dups[:5]))}"
    return out


async def addaucset(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Reply to a set message with /addaucset [Set_Number]."""
    a = await host_auction(update)
    if not a:
        return
    msg = update.message
    src = msg.reply_to_message
    text = ((src.text or src.caption or "") if src else "").strip()
    if not (ctx.args and ctx.args[0].isdigit() and 0 < int(ctx.args[0]) < 1000 and text):
        return await rep(msg,
            "📦 <b>ADD A SET</b>\n" +
            "1️⃣ Send the set as a message (one player per line):\n"
            f"<pre>{nm(SET_EXAMPLE)}</pre>\n"
            f"2️⃣ <b>Reply</b> to that message with {cmd('addset')} [Set_Number] [Set_Name]\n"
            f"Example: {cmd('addset')} 1 Marquee\n\n"
            "Format: <i>Name | Username | Userid</i> (optional: <i>| Base | Note</i>). "
            "Use <b>-</b> if a player has no username.")
    num = int(ctx.args[0])
    groups, errors = parse_groups(text, a.budget)
    players = [p for g in groups for p in g["players"]]
    if not players:
        return await rep(msg,
            "🚫 I couldn't find any valid player lines in that message.\n"
            f"Each line must look like:\n<pre>{nm('1. Name | Username | Userid')}</pre>" + bad_lines_note(errors))
    title = clean_set_name(" ".join(ctx.args[1:]), "") or next((g["title"] for g in groups if g["title"]), "")
    dups = add_group(a, num, title, players)
    if num not in a.custom_groups:
        return await rep(msg, "🚫 All of those players are already in other sets." + bad_lines_note([], dups))
    g = a.custom_groups[num]
    s = next(x for x in a.custom_sets if x["num"] == num)
    lines = [f"✅ <b>{s['name'].upper()} SAVED</b> 📦 — <b>{len(g['players'])}</b> players",
             "<blockquote>" + "\n".join(
                 f"<b>{n}.</b> <b>{pname(p)}</b> · Base <b>{p.get('base') or a.default_base}</b>"
                 for n, p in enumerate(g["players"], 1)) + "</blockquote>"]
    lines.append(bad_lines_note(errors, dups).strip())
    total = sum(x["total"] for x in a.custom_sets)
    lines.append(f"\n📚 Sets: <b>{len(a.custom_sets)}</b> · 🧢 Players: <b>{total}</b>\n"
                 f"➕ Add another: {cmd('addset')} · 📋 {cmd('aucsets')} · 🔨 {cmd('startauction')} "
                 "(I'll ask the purse and base price first)")
    out = "\n".join(l for l in lines if l)
    if len(out) <= 3800:  # one message, so the quote block is never cut in half
        await say(ctx.bot, update.effective_chat.id, out)
    else:
        await send_long(ctx.bot, update.effective_chat.id, out)


ADDSET_KB = Markup([
    [Btn("📋 " + sc("import set from registered list"), callback_data="su:sets_reg")],
    [Btn("✍️ " + sc("add set manually"), callback_data="su:sets_manual")]])


async def addset(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/addset - choose how to add players: manually, or import the registered players.
    Replying to a set message with /addset [Set_Number] [Set_Name] saves that set directly."""
    if update.message.reply_to_message and ctx.args:
        return await addaucset(update, ctx)
    a = await host_auction(update)
    if not a:
        return
    await rep(update.message, "📦 <b>ADD SETS</b>\nHow do you want to add the players?", reply_markup=ADDSET_KB)


async def delaucset(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    a = await host_auction(update)
    if not a:
        return
    if not (ctx.args and ctx.args[0].isdigit()):
        return await rep(update.message, f"🗑 Usage: {cmd('delaucset')} [Set_Number]")
    if a.custom_groups.pop(int(ctx.args[0]), None) is None:
        return await rep(update.message, "🤷 There's no such set.")
    refresh_custom(a)
    await rep(update.message, f"🗑 Set <b>{int(ctx.args[0])}</b> removed.")


def _hit(p, q: str) -> bool:
    un = (p.get("username") or "").lower()
    return bool(q) and (un == q or (not un and q in pname(p).lower()) or q == pname(p).lower())


def find_in_sets(a: Auction, q: str) -> list:
    """Where is this player? Returns lines like 'Set 3 · #4 of 10' for every place they appear."""
    q = q.lstrip("@").strip().lower()
    out, seen = [], set()
    def add(who, line):
        key = (who.get("username") or pname(who), line)
        if key not in seen:
            seen.add(key)
            out.append((who, line))
    if a.status == "lobby":
        pools = [(a.reg_sets, "📋 Registered"), (a.custom_sets, "🧩 Added")]
        for sets, tag in pools:
            for i, s in enumerate(sets):
                for k, p in enumerate(s["queue"], 1):
                    if _hit(p, q):
                        add(p, f"📦 <b>{nm(set_label(s, i))}</b> · player <b>{k}</b> of <b>{len(s['queue'])}</b> · {tag}")
        return out
    if a.current and _hit(a.current, q):
        add(a.current, f"🔨 <b>On the block right now</b> · {nm(a.current.get('set_name', ''))}")
    for i, s in enumerate(a.sets):
        for k, p in enumerate(s["queue"], 1):
            if _hit(p, q):
                add(p, f"📦 <b>{nm(set_label(s, i))}</b> · still to come · <b>{k}</b> of <b>{len(s['queue'])}</b> left")
    for t in a.teams.values():
        for p, price in t.squad:
            if _hit(p, q):
                add(p, f"✅ Sold to <b>{nm(t.name)}</b> for <b>{price}</b>" +
                    (f" · {nm(p['set_name'])}" if p.get("set_name") else ""))
    for p in a.unsold:
        if _hit(p, q):
            add(p, "❌ <b>Unsold</b>" + (f" · {nm(p['set_name'])}" if p.get("set_name") else ""))
    return out


async def aucsets(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Show every imported set (registered players) and every manually added set.
    /aucsets @Username  -> which set that player is in."""
    a = await group_auction(update)
    if a:
        sync_reg_sets(a)
    if not a or not (a.reg_sets or a.custom_sets):
        return await rep(update.message,
                         f"📭 No sets yet. Players join sets as they register, or reply to a set message "
                         f"with {cmd('addset')} [Set_Number].")
    if ctx.args:
        q = ctx.args[0].lstrip("@")
        if not q:
            return await rep(update.message, f"🔎 {cmd('aucsets')} @Username — find the set a player is in")
        hits = find_in_sets(a, q)
        if not hits:
            return await rep(update.message, f"🤷 <b>{nm(ctx.args[0])}</b> isn't in any set. "
                                             f"They may not be registered yet, or the username is different.")
        rows = [f"👤 <b>{nm(pname(p))}</b>" + (f" (@{nm(p['username'])})" if p.get("username") else "") +
                (f" · {ROLE_EMOJI.get(p.get('role'), '')}" if p.get("role") in ROLE_EMOJI else "") +
                f"\n{line}" for p, line in hits[:6]]
        return await rep(update.message, "🔎 <b>SET FINDER</b>\n<blockquote>" + "\n\n".join(rows) + "</blockquote>")
    head = []
    for title, sets in (("📋 IMPORTED · REGISTERED PLAYERS", a.reg_sets), ("🧩 ADDED SETS", a.custom_sets)):
        if sets:
            head.append(f"<b>{title}</b> · 📚 <b>{len(sets)}</b> sets · <b>{sum(x['total'] for x in sets)}</b> players")
    await say(ctx.bot, update.effective_chat.id, "\n".join(head))
    await post_sets_pager(ctx, update.effective_chat.id, a, update.effective_user.id)


def view_pool(a: Auction) -> list:
    """Sets people may browse: [(kind, set)]. Lobby = registered + added sets, later = what is left."""
    if a.status == "lobby":
        return [("reg", s) for s in a.reg_sets] + [("custom", s) for s in a.custom_sets]
    return [("live", s) for s in a.sets]


def sets_page(a: Auction, chat_id: int, idx: int, owner: int, bot_username: str):
    pool = view_pool(a)
    n = len(pool)
    idx %= n
    kind, s = pool[idx]
    label = set_label(s, idx).upper()
    if kind == "custom" and a.reg_sets:
        label = "ADDED · " + label
    if a.status == "lobby":
        reg = "🔓 Open" if a.reg_open else "🔒 Closed"
        meta = (f"🧢 Players ➳ <b>{len(s['queue'])}</b>\n"
                f"📝 Registration ➳ <b>{reg}</b> · 👥 Registered ➳ <b>{len(a.players)}</b>")
    else:
        meta = (f"🧢 Still to come ➳ <b>{len(s['queue'])}</b> of <b>{s['total']}</b>\n"
                f"🔨 Auction ➳ <b>{'Running' if a.status == 'running' else 'Finished'}</b>")
    rows = [f"<b>{k}.</b> {ROLE_EMOJI[p['role']]} <b>{pname(p)}</b> · Base <b>{p.get('base') or a.default_base}</b>"
            for k, p in enumerate(s["queue"], 1)] or ["<i>all players of this set are done</i>"]
    text = (f"📦 <b>{label}</b> · <b>{idx + 1}/{n}</b>\n🏆 <b>{nm(a.title)}</b>\n{DIV}\n"
            f"<blockquote>{meta}</blockquote>\n{DIV}\n<blockquote>" + "\n".join(rows) + "</blockquote>")
    nav = [Btn("⬅️ " + sc("prev"), callback_data=f"as:{(idx - 1) % n}:{owner}"),
           Btn(f"{idx + 1}/{n}", callback_data="as:x"),
           Btn(sc("next") + " ➡️", callback_data=f"as:{(idx + 1) % n}:{owner}")]
    kb = [nav] if n > 1 else []
    if a.reg_open and a.status == "lobby":
        kb.append([Btn("📝 " + sc("register"), url=f"https://t.me/{bot_username}?start=reg_{chat_id}")])
    return text, Markup(kb) if kb else None


async def post_sets_pager(ctx, chat_id: int, a: Auction, owner: int = None, start: int = 0):
    """Post the sets as ONE message that shows a single set, with prev / next buttons to flip
    through the others (instead of dumping every set in one long text)."""
    if not view_pool(a):
        return
    text, kb = sets_page(a, chat_id, start, owner or a.host, ctx.bot.username)
    await say(ctx.bot, chat_id, text, reply_markup=kb)


async def auctionsets_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/auctionsets - EVERYONE can browse every set (first set shown, next / previous buttons)."""
    chat = update.effective_chat
    if chat.type == "private":
        return await rep(update.message, "👥 Send this in the <b>auction group</b>.")
    a = AUCTIONS.get(chat.id)
    if a:
        sync_reg_sets(a)
    if not a or not view_pool(a):
        return await rep(update.message, "📭 <b>No sets yet.</b>\n"
                                         "They appear here as players register 📝")
    text, kb = sets_page(a, chat.id, 0, update.effective_user.id, ctx.bot.username)
    await say(ctx.bot, chat.id, text, reply_markup=kb)


async def on_sets_page(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    parts = q.data.split(":")
    if parts[1] == "x":
        return await q.answer()
    try:
        idx, owner = int(parts[1]), int(parts[2])
    except (IndexError, ValueError):
        return await q.answer()
    if q.from_user.id != owner:  # the message is shared, so only who opened it can flip pages
        return await q.answer(sc("send /auctionsets to get your own copy."), show_alert=True)
    chat_id = q.message.chat_id
    a = AUCTIONS.get(chat_id)
    if not a:
        return await q.answer(sc("no auction here any more."), show_alert=True)
    sync_reg_sets(a)
    if not view_pool(a):
        return await q.answer(sc("no sets any more."), show_alert=True)
    text, kb = sets_page(a, chat_id, idx, owner, ctx.bot.username)
    await q.answer()
    try:
        await q.edit_message_text(fancy(text), parse_mode=ParseMode.HTML, reply_markup=kb)
    except Exception as e:  # "message is not modified" etc.
        log.debug("sets page edit skipped: %s", e)


async def shufflesets(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/shufflesets - host: deal every registered player into fresh random sets (and DM them)."""
    a = await host_auction(update)
    if not a:
        return
    if not a.players:
        return await rep(update.message, "📭 Nobody has registered yet.")
    a.reg_sets = build_sets(list(a.players.values()), a.set_size)
    save_auctions()
    await rep(update.message, f"🔀 <b>SETS RE-DEALT</b> — {len(a.players)} players in "
                              f"<b>{len(a.reg_sets)}</b> random sets. See them with {cmd('auctionsets')}")
    for s in a.reg_sets:
        for p in s["queue"]:
            if p.get("uid"):
                try:
                    await say(ctx.bot, p["uid"], f"🔀 <b>Sets were re-dealt!</b>\n📦 You're now in <b>{s['name']}</b>")
                except Exception:
                    pass


async def save_custom(ctx, chat_id, a: Auction, groups, errors, owner: int = None):
    """Replace ALL manual sets with the parsed groups (used by /customsets and file upload)."""
    if not groups:
        return await say(ctx.bot, chat_id,
            f"🚫 I couldn't find any valid players. Format: <b>1. Name | Username | Userid</b> "
            f"(send {cmd('customsets')} for an example)." + bad_lines_note(errors))
    a.custom_groups, dups, nxt = {}, [], 1
    for g in groups:
        num = g["num"] or nxt
        while num in a.custom_groups:
            num += 1
        nxt = max(nxt, num) + 1
        dups += add_group(a, num, g["title"], g["players"])
    refresh_custom(a)
    total = sum(x["total"] for x in a.custom_sets)
    lines = [f"✅ <b>SETS SAVED</b> 🧩 — <b>{len(a.custom_sets)}</b> sets, <b>{total}</b> players"]
    lines.append(bad_lines_note(errors, dups).strip())
    lines.append(f"📋 Flip through the sets below · 🔨 Start with {cmd('startauction')}")
    await say(ctx.bot, chat_id, "\n".join(l for l in lines if l))
    await post_sets_pager(ctx, chat_id, a, owner, start=len(a.reg_sets))


async def customsets(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Bulk: /customsets + several sets in one message (replaces all manual sets)."""
    a = await host_auction(update)
    if not a:
        return
    parts = (update.message.text or "").split("\n", 1)
    body = parts[1] if len(parts) > 1 else ""
    if ctx.args and ctx.args[0].lower() == "clear" and not body.strip():
        a.custom_groups = {}
        refresh_custom(a)
        return await rep(update.message, "🧹 All sets cleared.")
    if not body.strip():
        return await rep(update.message,
            "🧩 <b>BULK SETS</b>\n"
            "Send several sets in one message, one player per line: "
            "<i>Name | Username | Userid</i>. This <b>replaces</b> all current sets.\n\n"
            f"<pre>{nm('/customsets' + chr(10) + SET_EXAMPLE + chr(10) + 'Set 2' + chr(10) + '1. Hardik Pandya | @hardik | 111222333')}</pre>\n"
            f"➕ To add or replace <b>one</b> set use {cmd('addset')} [Set_Number] (reply to the set).\n"
            f"📎 Or upload a <b>.csv / .json</b> with the caption {cmd('customsets')} "
            "(columns: set, name, username, userid, base, note).\n"
            f"🧹 {cmd('customsets')} clear — remove all sets")
    groups, errors = parse_groups(body, a.budget)
    await save_custom(ctx, update.effective_chat.id, a, groups, errors, update.effective_user.id)


async def customsets_file(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    a = await host_auction(update)
    if not a:
        return
    doc = update.message.document
    if doc.file_size and doc.file_size > 1_000_000:
        return await rep(update.message, "🚫 File too large (max 1 MB).")
    try:
        f = await doc.get_file()
        data = bytes(await f.download_as_bytearray())
        groups, errors = parse_custom_file(doc.file_name or "", data, a.budget)
    except Exception as e:
        log.warning("custom file failed: %s", e)
        return await rep(update.message, "🚫 I couldn't read that file. Use .csv or .json (set, name, username, userid).")
    await save_custom(ctx, update.effective_chat.id, a, groups, errors, update.effective_user.id)


# ======================================================================
#  SETTINGS: the auctioneer edits these live (no code changes)
# ======================================================================
# key -> (attribute, label, min, max, only before the auction starts, unit)
SETTINGS = {
    "budget": ("budget", "💰 Purse", 1, 100000, True, "pts per team"),
    "squad": ("squad_size", "👥 Maximum players", 1, 50, False, "players per team (max)"),
    "min": ("min_players", "👥 Minimum players", 1, 50, False, "players per team (min)"),
    "timer": ("bid_timer", "⏱ Bid timer", 5, 300, False, "seconds after the last bid"),
    "gap": ("gap", "⏳ Gap between lots", 1, 120, False, "seconds"),
    "base": ("default_base", "Default base price", 1, 100000, True, "pts (for set lines with no base)"),
    "setsize": ("set_size", "📦 Players per set", 1, 100, True, "players (registered / default sets are random)"),
    "wait": ("set_wait", "📌 Pause after pinning a set", 0, 600, False, "seconds before its first lot"),
    "retain": ("retentions", "🔒 Retentions", 0, 10, True, "per team, captain not counted"),
}


def settings_text(a: Auction) -> str:
    rows = [f"🏆 Tournament: <b>{nm(a.title)}</b>",
            f"🏟 Teams: <b>{a.team_count or len(a.teams)}</b>"]
    for key, (attr, label, lo, hi, _, unit) in SETTINGS.items():
        rows.append(f"{label}: <b>{getattr(a, attr) or '—'}</b>")
    return ("⚙️ <b>AUCTION SETTINGS</b>\n" + "\n".join(rows) +
            f"\n\n✏️ Change anything with {cmd('editauc')}")


EDIT_BUTTONS = [("name", "✏️", "name"), ("teams", "🏟", "teams"), ("budget", "💰", "purse"),
                ("squad", "👥", "max players"), ("min", "👥", "min players"), ("base", "🏷", "base price"),
                ("setsize", "📦", "players per set"), ("timer", "⏱", "timer"), ("gap", "⏳", "gap"),
                ("wait", "📌", "set pause"), ("retain", "🔒", "retentions")]


def edit_menu(a: Auction):
    text = settings_text(a).rsplit("\n\n", 1)[0] + "\n\n👇 <b>Tap what you want to change</b> — I'll ask for the new value."
    btns = [Btn(f"{e} " + sc(lbl), callback_data=f"ed:{k}") for k, e, lbl in EDIT_BUTTONS]
    return text, Markup([btns[i:i + 2] for i in range(0, len(btns), 2)])


async def on_edit_button(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """A button of the /editauc menu: ask the host for the new value."""
    q = update.callback_query
    chat, key = q.message.chat, q.data.split(":")[1]
    a = AUCTIONS.get(chat.id)
    if not a or not is_host(a, q.from_user.id):
        return await q.answer(sc("🚫 only the host can do that."), show_alert=True)
    await q.answer()
    if key == "name":
        title, how = "✏️ <b>TOURNAMENT NAME</b>", "Send the new tournament name"
        cur = f"\nNow: <b>{nm(a.title)}</b>"
    else:
        title, how = SETUP_PROMPTS[key]
        now = a.team_count or len(a.teams) if key == "teams" else getattr(a, SETTINGS[key][0])
        cur = f"\nNow: <b>{now}</b>"
    ctx.user_data["setup"] = (chat.id, key, "edit")
    await say(ctx.bot, chat.id, f"{title}\n{how}{cur}\n<i>(send the value in this chat · send “cancel” to stop)</i>")


EDIT_ALIASES = {"purse": "budget", "budget": "budget", "max": "squad", "squad": "squad",
                "maximum": "squad", "min": "min", "minimum": "min", "base": "base",
                "baseprice": "base", "gap": "gap", "timer": "timer", "setsize": "setsize",
                "wait": "wait", "setwait": "wait", "pause": "wait"}


async def editauc(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/editauc [what] [value] - change any auction setting."""
    a = await group_auction(update)
    if not a:
        return await rep(update.message, "📭 No auction in this group yet. Tap <b>Auction</b> in /start.")
    if not is_host(a, update.effective_user.id):
        return await rep(update.message, "🚫 Only the <b>host</b> can do that.")
    if len(ctx.args) < 2:  # no value given: the menu with change buttons
        text, kb = edit_menu(a)
        return await rep(update.message, text, reply_markup=kb)
    what, value = ctx.args[0].lower(), " ".join(ctx.args[1:])
    if what in ("name", "title", "tournament"):
        if a.status != "lobby":
            return await rep(update.message, "🚫 That can only be changed <b>before</b> the auction starts.")
        a.title = value.strip()[:40]
        return await rep(update.message, f"✅ Tournament name: <b>{nm(a.title)}</b>")
    if what == "teams":
        if a.status != "lobby":
            return await rep(update.message, "🚫 That can only be changed <b>before</b> the auction starts.")
        if not (value.isdigit() and 2 <= int(value) <= 30 and int(value) >= len(a.teams)):
            return await rep(update.message,
                f"🚫 Send a number from 2 to 30 (not below the <b>{len(a.teams)}</b> teams already created).")
        a.team_count = int(value)
        return await rep(update.message, f"✅ Teams: <b>{a.team_count}</b>")
    key = EDIT_ALIASES.get(what.replace("_", ""))
    if not key:
        text, kb = edit_menu(a)
        return await rep(update.message, "🤷 I don't know that setting.\n\n" + text, reply_markup=kb)
    await make_setter(key)(update, ArgCtx(ctx, [value.split()[0]]))


async def settings_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    a = await group_auction(update)
    await rep(update.message, settings_text(a or Auction(host=0)))


def make_setter(key: str):
    attr, label, lo, hi, lobby_only, unit = SETTINGS[key]

    async def setter(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
        a = await group_auction(update, create=True)
        if not a:
            return
        if not is_host(a, update.effective_user.id):
            return await rep(update.message, "🚫 Only the <b>host</b> can do that.")
        if not ctx.args or not ctx.args[0].isdigit():
            return await rep(update.message,
                f"{label}: <b>{getattr(a, attr)}</b> ({unit})\n"
                f"Change it: {cmd('set' + key)} [{lo}-{hi}]\n📋 All settings: {cmd('settings')}")
        val = int(ctx.args[0])
        if not lo <= val <= hi:
            return await rep(update.message, f"🚫 {label} must be between <b>{lo}</b> and <b>{hi}</b>.")
        if lobby_only and a.status != "lobby":
            return await rep(update.message, "🚫 That can only be changed <b>before</b> the auction starts.")
        if key == "budget":
            top = max([p.get("base") or 0 for g in a.custom_groups.values() for p in g["players"]]
                      + [p.get("base") or 0 for p in a.players.values()] + [a.default_base])
            if val < top:
                return await rep(update.message,
                    f"🚫 A player's base price is <b>{top}</b>, which is above that budget. "
                    "Lower the base prices first.")
            for t in a.teams.values():
                t.budget = val
        if key == "min" and val > a.squad_size:
            return await rep(update.message, f"🚫 Minimum can't be above the maximum (<b>{a.squad_size}</b>).")
        if key == "retain" and (val >= a.squad_size or any(retained_count(t) > val for t in a.teams.values())):
            return await rep(update.message, "🚫 Retentions must be below the squad size and not below "
                                             "what a team has already retained.")
        if key == "squad" and a.status != "lobby":
            big = max(a.teams.values(), key=lambda x: len(x.squad), default=None)
            if big is not None and len(big.squad) > val:
                return await rep(update.message,
                    f"🚫 <b>{nm(big.name)}</b> already has <b>{len(big.squad)}</b> players. "
                    f"Maximum can't be below that.")
        if key == "squad" and a.min_players and val < a.min_players:
            return await rep(update.message, f"🚫 Maximum can't be below the minimum (<b>{a.min_players}</b>).")
        if key == "base" and val > a.budget:
            return await rep(update.message, f"🚫 Base price can't be higher than the budget (<b>{a.budget}</b>).")
        setattr(a, attr, val)
        redeal = ""
        if key == "setsize" and a.status == "lobby" and a.reg_sets:
            a.reg_sets = build_sets(list(a.players.values()), val)
            redeal = f"\n🔀 Registered players re-dealt into <b>{len(a.reg_sets)}</b> sets of up to {val}."
        if key == "budget":
            a.purse_set = True
        elif key == "base":
            a.base_set = True
        elif key == "squad":
            a.max_set = True
        elif key == "min":
            a.min_set = True
        await rep(update.message, f"✅ {label} set to <b>{val}</b> {unit}{redeal}")

    return setter


# ======================================================================
#  /addfile: replace GIFs / images / video without touching the code
# ======================================================================
def media_from_message(msg):
    """(file object, kind, extension) for a photo / GIF / video message, else None."""
    if msg is None:
        return None
    if msg.animation:
        return msg.animation, "animation", "mp4"
    if msg.video:
        return msg.video, "video", "mp4"
    if msg.photo:
        return msg.photo[-1], "photo", "jpg"
    d = msg.document
    if d and d.mime_type:  # sent "as file" = original quality
        if d.mime_type == "image/gif":
            return d, "animation", "gif"
        if d.mime_type in ("image/png", "image/jpeg"):
            return d, "photo", "png" if d.mime_type == "image/png" else "jpg"
        if d.mime_type.startswith("video/"):
            return d, "video", "mp4"
    return None


async def media_scope(update: Update):
    """'global' (owner in DM) or this group's id (host) - None if not allowed."""
    chat, user = update.effective_chat, update.effective_user
    if chat.type == "private":
        if user.id in OWNER_IDS:
            return "global"
        await rep(update.message, f"🚫 Use {cmd('addfile')} in your <b>group</b> (host only).")
        return None
    a = await group_auction(update, create=True)
    if not a:
        return None
    if not is_host(a, user.id):
        await rep(update.message, "🚫 Only the <b>host</b> can do that.")
        return None
    return str(chat.id)


def slot_menu(scope: str):
    mine = MEDIA_DATA.get(scope, {})
    lines = ["🗂 <b>ADD / CHANGE MEDIA</b>",
             "Tap a place below, then send the photo / GIF / video.",
             "💡 Send it <b>as a file</b> (not compressed) for the best quality.\n"]
    for slot, (label, where) in MEDIA_SLOTS.items():
        mark = "✅ yours" if slot in mine else "⚙️ default"
        lines.append(f"{label} — {where} ({mark})")
    lines.append(f"\n⚡ Quick way: reply to any file with {cmd('addfile')} sold  (or put it in the caption)")
    lines.append(f"♻️ Go back to default: {cmd('delfile')} sold  /  {cmd('delfile')} all")
    rows, row = [], []
    for slot, (label, _) in MEDIA_SLOTS.items():
        row.append(Btn(sc(label.split(" ", 1)[1]), callback_data=f"af:{slot}"))
        if len(row) == 2:
            rows.append(row)
            row = []
    if row:
        rows.append(row)
    return "\n".join(lines), Markup(rows)


async def store_media(update: Update, ctx, scope: str, slot: str, msg) -> bool:
    got = media_from_message(msg)
    if not got:
        await rep(update.message, "🚫 That isn't a photo, GIF or video. Send one (as a file for best quality).")
        return False
    obj, kind, ext = got
    if getattr(obj, "file_size", 0) and obj.file_size > 20 * 1024 * 1024:
        await rep(update.message, "🚫 File too big — Telegram bots can read up to <b>20 MB</b>.")
        return False
    try:
        CUSTOM_DIR.mkdir(parents=True, exist_ok=True)
        name = f"{scope.replace('-', 'n')}_{slot}_{int(time.time())}.{ext}"
        f = await obj.get_file()
        await f.download_to_drive(CUSTOM_DIR / name)
    except Exception as e:
        log.warning("addfile failed: %s", e)
        await rep(update.message, "🚫 I couldn't download that file. Try again.")
        return False
    slots = MEDIA_DATA.setdefault(scope, {})
    old = slots.get(slot)
    slots[slot] = {"file": name, "kind": kind}
    if old:
        (CUSTOM_DIR / old["file"]).unlink(missing_ok=True)
    _save_cfg()
    label = MEDIA_SLOTS[slot][0]
    await rep(update.message, f"✅ {label} updated! It will be used from now on.\n"
                              f"➕ Add another with {cmd('addfile')} · ♻️ {cmd('delfile')} {slot} to undo")
    return True


async def addfile(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    scope = await media_scope(update)
    if not scope:
        return
    msg = update.message
    slot = ctx.args[0].lower() if ctx.args else None
    slot = SLOT_ALIAS.get(slot, slot)
    if slot == "cancel":
        ctx.user_data.pop("addfile", None)
        return await rep(msg, "🛑 Cancelled.")
    if slot not in MEDIA_SLOTS:
        text, kb = slot_menu(scope)
        pre = f"🚫 Unknown place <b>{nm(slot)}</b>.\n\n" if slot else ""
        return await rep(msg, pre + text, reply_markup=kb)
    if media_from_message(msg.reply_to_message):
        return await store_media(update, ctx, scope, slot, msg.reply_to_message)
    ctx.user_data["addfile"] = (scope, slot)
    await rep(msg, f"📤 Now send the file for <b>{MEDIA_SLOTS[slot][0]}</b> "
                   f"(photo, GIF or video). {cmd('addfile')} cancel to stop.")


async def addfile_caption(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """A photo/GIF/video sent with the caption '/addfile <place>'."""
    scope = await media_scope(update)
    if not scope:
        return
    parts = (update.message.caption or "").split()
    slot = parts[1].lower() if len(parts) > 1 else None
    slot = SLOT_ALIAS.get(slot, slot)
    if slot not in MEDIA_SLOTS:
        text, kb = slot_menu(scope)
        return await rep(update.message, "🚫 Add the place to the caption, e.g. <b>/addfile sold</b>\n\n" + text,
                         reply_markup=kb)
    await store_media(update, ctx, scope, slot, update.message)


async def on_addfile_pick(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    chat, uid = q.message.chat, q.from_user.id
    slot = q.data.split(":")[1]
    if chat.type == "private":
        ok, scope = uid in OWNER_IDS, "global"
    else:
        a = AUCTIONS.get(chat.id)
        ok, scope = bool(a and is_host(a, uid)), str(chat.id)
    if slot not in MEDIA_SLOTS or not ok:
        return await q.answer(sc("🚫 only the host can do that."), show_alert=True)
    ctx.user_data["addfile"] = (scope, slot)
    await q.answer()
    await say(ctx.bot, chat.id, f"📤 Now send the file for <b>{MEDIA_SLOTS[slot][0]}</b> "
                                f"(photo, GIF or video). {cmd('addfile')} cancel to stop.")


async def media_receiver(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Catches the file the host sends after choosing a place."""
    pend = ctx.user_data.get("addfile")
    msg = update.message
    if not pend or not msg:
        return
    scope, slot = pend
    chat = update.effective_chat
    if scope != ("global" if chat.type == "private" else str(chat.id)):
        return
    if await store_media(update, ctx, scope, slot, msg):
        ctx.user_data.pop("addfile", None)


async def delfile(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    scope = await media_scope(update)
    if not scope:
        return
    arg = ctx.args[0].lower() if ctx.args else ""
    arg = SLOT_ALIAS.get(arg, arg)
    slots = MEDIA_DATA.get(scope, {})
    if arg == "all":
        targets = list(slots)
    elif arg in MEDIA_SLOTS:
        targets = [arg] if arg in slots else []
    else:
        return await rep(update.message, f"♻️ Usage: {cmd('delfile')} [place] or {cmd('delfile')} all\n"
                                         f"Places: {nm(', '.join(MEDIA_SLOTS))}")
    if not targets:
        return await rep(update.message, "🤷 Nothing custom there — already using the default.")
    for t in targets:
        (CUSTOM_DIR / slots.pop(t)["file"]).unlink(missing_ok=True)
    _save_cfg()
    await rep(update.message, f"♻️ Back to default media for: <b>{nm(', '.join(targets))}</b>")


# ======================================================================
#  /auc_help: the full guide
# ======================================================================
async def auc_help(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await send_long(ctx.bot, update.effective_chat.id,
        "📖 <b>HOW TO RUN AN AUCTION</b>\n\n"
        "1️⃣ Send /start in your group, tap <b>Auction</b>, then pick <b>Player Registration + Auction</b> "
        "or <b>Only Auction</b>. I ask the name, number of teams, squad size and retentions, then post the "
        "lobby (renewed every hour).\n\n"
        f"2️⃣ Teams and captains: {cmd('addauccap')} [Team_Name] [@Username or User_ID]\n\n"
        f"3️⃣ Retentions: {cmd('retain')} [Team_Code] [@Player]. The 1st becomes vice-captain. "
        f"Undo with {cmd('unretain')}.\n"
        f"Players join with {cmd('register')} or <b>Enter as Player</b> and leave with {cmd('unregister')}. "
        f"Mid-auction: {cmd('addaucpool')} [@Username].\n\n"
        f"4️⃣ Add the players with {cmd('addset')}. I ask: <b>add manually</b> or <b>import from registered players</b>.\n"
        "Manual: send a message, one player per line:\n"
        f"<pre>{nm(SET_EXAMPLE)}</pre>"
        f"then <b>reply</b> to it with {cmd('addset')} [Set_Number] [Set_Name], e.g. {cmd('addset')} 1 Marquee. "
        f"Same number again replaces the set · {cmd('delaucset')} N removes · {cmd('aucsets')} shows all.\n"
        "Optional extras per line: <i>| Base | Note</i>. Use <b>-</b> when a player has no username.\n\n"
        f"5️⃣ Send {cmd('next')} — I ask the <b>total purse</b>, <b>base price</b>, <b>minimum players</b>, "
        f"<b>maximum players</b> and the <b>set order</b> (e.g. 2,5,4,1,3). "
        f"Then send {cmd('startauction')}. ({cmd('setpurse')} · {cmd('setbase')} also work.)\n\n"
        "6️⃣ Before every set I post the <b>full list of its players and pin it</b>; bidding starts "
        f"<b>1 minute</b> later ({cmd('setwait')} [seconds] changes it). Each player card carries the player's "
        f"profile picture. Bid with {cmd('bid')} [points] — the timer resets on every bid (with calls at 10s, going once / twice / thrice), and a team can never bid more "
        "than it needs to still reach the minimum squad.\n\n"
        f"7️⃣ Finish: {cmd('end_auction')} — posts the final squads and sends a squad PDF per team "
        "(DM only: owner, auctioneer and captains/VCs) and the unsold list PDF.\n\n"
        f"⚙️ {cmd('editauc')} — change tournament name, teams, purse, max / min players, base price, gap, timer, set pause.\n"
        f"🖼 {cmd('addfile')} [key] — change the GIFs / images. Keys: aucwelcome, aucregister, aucsets, aucintro, "
        f"auclive, aucsold, aucunsold, auctrophy, auclobby (picture on the lobby card), aucplayer (picture for players with no profile photo). "
        f"Reply to a file with {cmd('addfile')} aucsold · {cmd('files')} lists every key.\n"
        f"🛡 Owner: {cmd('addsudo')} / {cmd('rmsudo')} / {cmd('sudo')} · {cmd('setlog')}")


# ---------- start the auction ----------
PRE_STEPS = ("purse", "base", "min", "max", "order")
PRE_FLAG = {"purse": "purse_set", "base": "base_set", "min": "min_set", "max": "max_set",
            "order": "order_set"}


def pool_counts(a: Auction) -> list:
    """Number of sets of each player pool the host has built (registered / added)."""
    return sorted({len(x) for x in (a.reg_sets, a.custom_sets) if x})


def next_pre(a: Auction) -> str:
    """The first purse / base / max / min question that hasn't been answered yet ('' = all done)."""
    steps = ("order", "purse", "base", "min", "max") if a.mode else PRE_STEPS
    for step in steps:
        if step == "order" and not any(n > 1 for n in pool_counts(a)):
            continue  # nothing to reorder
        if not getattr(a, PRE_FLAG[step]):
            return step
    return ""


async def next_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/next - after the sets are imported: asks purse, base price, min / max players and the set order."""
    chat_id = update.effective_chat.id
    a = await group_auction(update)
    if not a or a.status != "lobby":
        return await rep(update.message, "🚫 Set up an auction first.")
    if not is_host(a, update.effective_user.id):
        return await rep(update.message, "🚫 Only the <b>host</b> can do that.")
    if a.wiz and a.wiz not in PRE_STEPS:
        return await rep(update.message, "✏️ Finish the setup questions first (tournament name / teams).")
    if not (a.reg_sets or a.custom_sets):
        return await rep(update.message, f"📦 Add the players first with {cmd('addset')}, then send {cmd('next')}.")
    a.purse_set = a.base_set = a.min_set = a.max_set = a.order_set = False  # ask everything again
    a.set_order, a.start_after_wiz, a.wiz_user = [], False, update.effective_user.id
    await wiz_ask(ctx.bot, chat_id, a, next_pre(a))


async def setorder(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/setorder 1 2 5 4 - choose which sets are auctioned first (before /startauction).
    Sets you don't list follow afterwards in their normal order. /setorder reset = as added."""
    a = await host_auction(update)
    if not a:
        return
    counts = pool_counts(a)
    n = max(counts) if counts else 0
    if not n:
        return await rep(update.message, f"📦 No sets yet. Add players first with {cmd('addset')}.")
    text = " ".join(ctx.args or []).strip().lower()
    cur = (" → ".join(map(str, a.set_order)) + " → <i>then the rest</i>") if a.set_order else "as added"
    if not text:
        return await rep(update.message,
            f"🔀 <b>SET ORDER</b>\n<blockquote>Now: <b>{cur}</b>\nSets available: <b>1–{n}</b></blockquote>"
            f"{cmd('setorder')} 1 2 5 4 — auction these sets first, in this order\n"
            f"{cmd('setorder')} reset — back to the order they were added\n📋 {cmd('aucsets')}")
    if text in ("reset", "clear", "default", "-"):
        a.set_order, a.order_set = [], True
        save_auctions(force=True)
        return await rep(update.message, "✅ Set order: <b>as added</b>")
    nums = [int(x) for x in re.findall(r"\d+", text)]
    if not nums:
        return await rep(update.message, f"🚫 Send set numbers, e.g. {cmd('setorder')} 1 2 5 4")
    bad = [x for x in nums if not 1 <= x <= n]
    if bad:
        return await rep(update.message, f"🚫 No set <b>{bad[0]}</b>. Sets go from <b>1</b> to <b>{n}</b>.")
    if len(set(nums)) != len(nums):
        return await rep(update.message, "🚫 Each set number can be used only once.")
    a.set_order, a.order_set = nums, True
    save_auctions(force=True)
    rest = [i for i in range(1, n + 1) if i not in nums]
    await rep(update.message,
        f"✅ <b>SET ORDER SAVED</b> 🔀\n<blockquote>🥇 First: <b>{' → '.join(map(str, nums))}</b>"
        + (f"\n📦 Then: <b>{' → '.join(map(str, rest))}</b>" if rest else "") + "</blockquote>"
        f"🔨 Start with {cmd('startauction')}")


async def startauction(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    chat_id = update.effective_chat.id
    a = await group_auction(update)
    if not a or a.status != "lobby":
        return await rep(update.message, f"🚫 Tap <b>Auction</b> in /start and set it up first.")
    if not is_host(a, update.effective_user.id):
        return await rep(update.message, "🚫 Only the <b>host</b> can start.")
    if GAME_BUSY and GAME_BUSY(chat_id):
        return await rep(update.message,
            "🏏 <b>A cricket match is running in this group.</b>\n"
            f"Let it finish (or {cmd('endgame')}), then send {cmd('startauction')}. "
            "Games stay available until the auction actually starts.")
    if a.wiz and a.wiz not in PRE_STEPS:
        return await rep(update.message, "✏️ Finish the setup questions first (tournament name / teams).")
    if len(a.teams) < 2:
        return await rep(update.message, f"🚫 Need at least <b>2 teams</b> ({cmd('addaucteam')}).")
    if a.team_count and len(a.teams) < a.team_count:
        return await rep(update.message,
            f"🚫 <b>{len(a.teams)}/{a.team_count}</b> teams added. Add the rest with {cmd('addaucteam')} "
            f"or lower the number: {cmd('editauc')} teams [number]")
    nocap = [t for t in a.teams.values() if not (t.manager_username or t.manager_id)]
    if nocap:
        rows = "\n".join(f"<code>{html.escape(t.code)}</code> — {nm(t.name)}" for t in nocap)
        return await rep(update.message,
            f"🚫 <b>{len(nocap)}</b> team(s) still have no captain:\n<blockquote>{rows}</blockquote>"
            f"Set one with {cmd('addcap')} [Team_Code] [@Username or User_ID] (or reply to his message).")
    wants_demo = bool(ctx.args and ctx.args[0].lower() == "default")
    if not (a.reg_sets or a.custom_sets or wants_demo):
        return await rep(update.message,
            f"📦 Add the players first with {cmd('addset')} (manual or import registered players).")
    step = next_pre(a)
    if step:  # purse / base price / max / min are asked here, then the auction starts by itself
        a.start_after_wiz, a.start_args, a.wiz_user = True, list(ctx.args), update.effective_user.id
        return await wiz_ask(ctx.bot, chat_id, a, step)
    await proceed_start(ctx, chat_id, list(ctx.args))


async def proceed_start(ctx: ContextTypes.DEFAULT_TYPE, chat_id: int, args: list):
    """Pick the player pool and begin (all checks were done by startauction)."""
    a = AUCTIONS.get(chat_id)
    if not a or a.status != "lobby":
        return
    avail = [k for k, v in (("registered", a.reg_sets), ("custom", a.custom_sets)) if v]
    pick = args[0].lower() if args else None
    if pick in ("registered", "custom") and pick not in avail:
        return await say(ctx.bot, chat_id, f"🚫 No <b>{pick}</b> players yet.")
    if pick not in ("registered", "custom", "default"):
        if len(avail) == 1:
            pick = avail[0]
        elif not avail:
            return await say(ctx.bot, chat_id, f"📦 Add the players first with {cmd('addset')}.")
        else:  # both exist: let the host choose
            reg_n = sum(s["total"] for s in a.reg_sets)
            cus_n = sum(s["total"] for s in a.custom_sets)
            rows = [[btn(f"📋 registered players ({reg_n})", callback_data="src:registered")],
                    [btn(f"🧩 my added sets ({cus_n})", callback_data="src:custom")]]
            return await say(ctx.bot, chat_id,
                "🎯 <b>CHOOSE THE PLAYER POOL</b>\nYou have both registered players and added sets. "
                "Which one should I use?", reply_markup=Markup(rows))
    await begin_auction(ctx, chat_id, pick)


async def on_source(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    chat_id = q.message.chat_id
    a = AUCTIONS.get(chat_id)
    if not a or a.status != "lobby":
        return await q.answer(sc("⌛ too late."), show_alert=True)
    if not is_host(a, q.from_user.id):
        return await q.answer(sc("🚫 only the host can choose."), show_alert=True)
    pick = q.data.split(":")[1]
    if (pick == "registered" and not a.reg_sets) or (pick == "custom" and not a.custom_sets):
        return await q.answer(sc("🚫 nothing saved for that option."), show_alert=True)
    await q.answer()
    try:
        await q.edit_message_reply_markup(reply_markup=None)
    except Exception:
        pass
    await begin_auction(ctx, chat_id, pick)


async def begin_auction(ctx: ContextTypes.DEFAULT_TYPE, chat_id: int, source: str):
    a = AUCTIONS.get(chat_id)
    if not a or a.status != "lobby":
        return
    sync_reg_sets(a)  # anyone who registered while the setup questions were running is included
    if source == "registered":
        sets = copy.deepcopy(a.reg_sets)
    elif source == "custom":
        sets = copy.deepcopy(a.custom_sets)
    else:
        sets = build_sets(load_fallback_players(), a.set_size)
    if a.set_order:  # the order chosen in /next or /setorder; sets not listed follow in their normal order
        order = []
        for i in a.set_order:
            if 1 <= i <= len(sets) and i not in order:
                order.append(i)
        order += [i for i in range(1, len(sets) + 1) if i not in order]
        sets = [sets[i - 1] for i in order]
    for st in sets:  # players without their own base price get the auctioneer's default
        for p in st["queue"]:
            p["base"] = p.get("base") or a.default_base
    total = sum(s["total"] for s in sets)
    need = sum(max((a.min_players or a.squad_size) - len(t.squad), 0) for t in a.teams.values())
    if total < need:
        return await say(ctx.bot, chat_id,
            f"🚫 Only <b>{total}</b> players but <b>{need}</b> needed to fill every team to "
            f"{a.min_players or a.squad_size}.\n🧢 Add more players!")
    a.sets, a.status, a.set_idx = sets, "running", 0
    if a.mode:  # new flow: late players only come in through /addaucpool
        a.reg_open = False
        cancel_jobs(ctx, f"reg-{chat_id}")
    a.wiz, a.start_after_wiz = "", False  # no setup question stays open once the auction runs
    save_auctions()
    label = {"registered": "📋 Registered players", "custom": "🧩 Added sets",
             "default": "🎲 Default pool"}[source]
    await send_media(ctx.bot, chat_id, "intro" if find_media("intro", chat_id) else "live",
        "🔔 <b>THE AUCTION BEGINS!</b> 🎉\n" + (f"🏷 <b>{nm(a.title)}</b>\n" if a.title else "") +
        f"🏟 Teams: <b>{len(a.teams)}</b> · 🧢 Players: <b>{total}</b> · 📦 Sets: <b>{len(sets)}</b>\n"
        f"💰 Purse: <b>{a.budget}</b> pts · 👥 Players: <b>{a.min_players or a.squad_size}–{a.squad_size}</b>\n"
        f"⏱ Timer: <b>{a.bid_timer}s</b> · ⏳ Gap: <b>{a.gap}s</b>\n"
        f"🎯 Pool: <b>{label}</b>\n"
        "🏏 Cricket games are on hold until the auction ends.\n\n📌 The first set is posted and pinned in 3 seconds — "
        f"bidding starts <b>{a.set_wait}s</b> after that.")
    ctx.job_queue.run_once(nominate, 3, chat_id=chat_id, name=f"next-{chat_id}")


async def auctions_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Owner only: list every running auction."""
    if update.effective_user.id not in OWNER_IDS:
        return
    if not AUCTIONS:
        return await rep(update.message, "📭 No active auctions.")
    lines = ["👑 <b>ACTIVE AUCTIONS</b>"]
    for cid, a in AUCTIONS.items():
        lines.append(f"• <code>{cid}</code> · {a.status} · 💼 {len(a.teams)} · "
                     f"🧢 {len(a.players)} · 🧩 {sum(s['total'] for s in a.custom_sets)}")
    await rep(update.message, "\n".join(lines))


async def cancel(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/cancelauc - the host (or a sudo user) cancels the whole auction. Asks to confirm first."""
    chat_id = update.effective_chat.id
    a = AUCTIONS.get(chat_id)
    if not a:
        return await rep(update.message, "🤷 No auction here.")
    uid = update.effective_user.id
    if not (is_host(a, uid) or is_sudo(uid)):
        return await rep(update.message, "🚫 Only the <b>host</b> or a <b>sudo user</b> can cancel the auction.")
    state = {"lobby": "Setting up", "running": "Running", "paused": "Paused"}.get(a.status, str(a.status).title())
    await rep(update.message,
        "🛑 <b>CANCEL THE AUCTION?</b>\n"
        f"{DIV}\n<blockquote>📍 Status ➳ <b>{state}</b>\n"
        f"🏟 Teams ➳ <b>{len(a.teams)}</b>\n"
        f"🧢 Registered players ➳ <b>{len(a.players)}</b></blockquote>\n"
        "⚠️ Teams, squads, sets and registrations are all deleted. This can't be undone.",
        reply_markup=Markup([[Btn("🛑 " + sc("yes, cancel it"), callback_data="aucx:y"),
                              Btn("↩️ " + sc("no, keep it"), callback_data="aucx:n")]]))


async def on_cancel_auction(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    chat_id = q.message.chat.id
    a = AUCTIONS.get(chat_id)
    if not a:
        await q.answer()
        return await edit_card(q.message, "🤷 There is no auction here any more.")
    if not (is_host(a, q.from_user.id) or is_sudo(q.from_user.id)):
        return await q.answer(sc("🚫 only the host or a sudo user can do that."), show_alert=True)
    await q.answer()
    if q.data.endswith(":n"):
        return await edit_card(q.message, "✅ <b>Kept.</b> The auction goes on.")
    for n in ("lot", "next", "reg"):
        cancel_jobs(ctx, f"{n}-{chat_id}")
    AUCTIONS.pop(chat_id, None)
    save_auctions(force=True)
    await edit_card(q.message, "🛑 <b>Auction cancelled.</b>")


def render_team(a: Auction, t: Team) -> str:
    rows = [f"{n}. {ROLE_EMOJI[p['role']]} <b>{pname(p)}</b> · 💸 {price}"
            for n, (p, price) in enumerate(t.squad, 1)]
    return (f"🏟 <b>{nm(t.name)}</b> · <code>{html.escape(t.code)}</code>\n{people_line(t)}\n"
            f"<blockquote>💰 Left <b>{t.budget}</b> · 💸 Spent <b>{a.budget - t.budget}</b>"
            f" · 👥 <b>{len(t.squad)}/{a.squad_size}</b></blockquote>\n"
            f"<blockquote>" + ("\n".join(rows) or "<i>no players yet</i>") + "</blockquote>")


async def team(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Your team (manager or vice-captain). The host can pass a team name: /team Mumbai_Indians."""
    a = AUCTIONS.get(update.effective_chat.id)
    if not a:
        return await rep(update.message, "🤷 No auction here.")
    t, _ = find_team(a, update.effective_user)
    if ctx.args and is_host(a, update.effective_user.id):
        t = resolve_team(a, " ".join(ctx.args)) or t
    if not t:
        return await rep(update.message, "🚫 You're not a manager or vice-captain in this auction.")
    await rep(update.message, render_team(a, t))


async def aucteams(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/aucteams - the auctioneer sees every team at once: captain, VC, purse, slots and squad."""
    a = AUCTIONS.get(update.effective_chat.id)
    if not a:
        return await rep(update.message, "🤷 No auction here.")
    if not is_host(a, update.effective_user.id):
        return await rep(update.message, "🚫 Only the <b>auctioneer</b> can do that.")
    if not a.teams:
        return await rep(update.message, f"📭 No teams yet. Host: {cmd('addaucteam')} [Team_Name]")
    blocks = []
    for i, t in enumerate(a.teams.values(), 1):
        cap = t.manager_name or ("@" + t.manager_username if t.manager_username else "—")
        vc = t.vc_name or ("@" + t.vc_username if t.vc_username else "—")
        squad = "\n".join(f"{n}. {ROLE_EMOJI[p['role']]} {nm(pname(p))} · 💸 {price}"
                          for n, (p, price) in enumerate(t.squad, 1)) or "<i>no players yet</i>"
        blocks.append(
            f"<b>{i} · {nm(t.name.upper())}</b> · <code>{html.escape(t.code)}</code>\n"
            f"<blockquote>👑 Captain: <b>{nm(cap)}</b>\n🎖 Vice Captain: <b>{nm(vc)}</b>\n"
            f"💰 Purse left <b>{t.budget}</b> · 💸 Spent <b>{a.budget - t.budget}</b> · "
            f"👥 Slots <b>{len(t.squad)}/{a.squad_size}</b></blockquote>"
            f"<blockquote expandable>{squad}</blockquote>")
    await send_blocks(ctx.bot, update.effective_chat.id, teams_head(a), blocks)


async def find_user_by_username(bot, a: Auction, chat_id: int, username: str):
    """Find (user_id, name) for an @username without the person having to write in the group first:
    people the bot has seen, sudo users, registered players, team captains / VCs, then group admins."""
    un = username.lstrip("@").lower()
    seen = SEEN.get(chat_id, {}).get(un)
    if seen:
        return seen[0], seen[1]
    e = sudo_entry(un)
    if e and e.get("id"):
        return e["id"], e.get("name") or "@" + username
    for r in a.players.values():
        if (r.get("username") or "").lower() == un and r.get("uid"):
            return r["uid"], r.get("name") or "@" + username
    for t in a.teams.values():
        if (t.manager_username or "").lower() == un and t.manager_id:
            return t.manager_id, t.manager_name or "@" + username
        if (t.vc_username or "").lower() == un and t.vc_id:
            return t.vc_id, t.vc_name or "@" + username
    try:
        for m in await bot.get_chat_administrators(chat_id):
            if (m.user.username or "").lower() == un and not m.user.is_bot:
                return m.user.id, m.user.full_name
    except Exception:
        pass
    return None


async def changeauctioneer(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/changeauctionner [Username] (or reply to the new auctioneer's message): hand the auction over.
    The current auctioneer or the bot owner can do it; the owner at any time (lobby, running, paused,
    finished)."""
    chat_id, msg = update.effective_chat.id, update.message
    if update.effective_chat.type == "private":
        return await rep(msg, "👥 Please use this command in your <b>group</b>.")
    a = AUCTIONS.get(chat_id)
    if not a:
        return await rep(msg, "🤷 There is no auction in this group.")
    if not is_host(a, update.effective_user.id):
        return await rep(msg, "🚫 Only the <b>auctioneer</b> or the bot owner can do that.")
    tid, tname, tuser = None, "", ""
    if msg.reply_to_message and msg.reply_to_message.from_user and not ctx.args:
        u = msg.reply_to_message.from_user
        if u.is_bot:
            return await rep(msg, "🤖 A bot can't run the auction.")
        tid, tname, tuser = u.id, u.full_name, (u.username or "")
    elif ctx.args and USER_RE.match(ctx.args[0].lstrip("@")):
        tuser = ctx.args[0].lstrip("@")
        found = await find_user_by_username(ctx.bot, a, chat_id, tuser)
        if found:
            tid, tname = found
    else:
        return await rep(msg,
            f"👑 <b>CHANGE AUCTIONEER</b>\n{cmd('changeauctionner')} [Username]\n"
            f"Example: {cmd('changeauctionner')} @raj_k\n<i>or reply to their message with the command</i>")
    if not tid:
        return await rep(msg, f"🤷 I haven't seen {nm('@' + tuser)} in this group yet. Ask them to send a "
                              f"message here, or reply to their message with {cmd('changeauctionner')}.")
    if tid == a.host:
        return await rep(msg, "😅 They are already the auctioneer.")
    if not is_sudo(tid):
        return await rep(msg, f"🚫 {nm(tname or '@' + tuser)} needs <b>sudo</b> to run an auction. "
                              f"The owner can add them with {cmd('addsudo')} first.")
    old = a.host_name or "the previous auctioneer"
    a.host, a.host_name = tid, tname or ("@" + tuser)
    save_auctions(force=True)
    await rep(msg, f"✅ <b>New auctioneer!</b> 👑\n<blockquote>{nm(old)} ➜ <b>{nm(a.host_name)}</b></blockquote>"
                   f"They now control this auction. The owner always keeps access.")


async def addauctioneer(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/addauctioneer [@Username] (or reply to their message): the auctioneer adds another auctioneer
    who can then use every auctioneer command of this auction. The owner can do it too."""
    chat_id, msg = update.effective_chat.id, update.message
    if update.effective_chat.type == "private":
        return await rep(msg, "👥 Please use this command in your <b>group</b>.")
    a = AUCTIONS.get(chat_id)
    if not a:
        return await rep(msg, "🤷 There is no auction in this group.")
    if not is_host(a, update.effective_user.id):
        return await rep(msg, "🚫 Only the <b>auctioneer</b> or the bot owner can do that.")
    tid, tname, tuser = None, "", ""
    if msg.reply_to_message and msg.reply_to_message.from_user and not ctx.args:
        u = msg.reply_to_message.from_user
        if u.is_bot:
            return await rep(msg, "🤖 A bot can't run the auction.")
        tid, tname, tuser = u.id, u.full_name, (u.username or "")
    elif ctx.args and USER_RE.match(ctx.args[0].lstrip("@")):
        tuser = ctx.args[0].lstrip("@")
        found = await find_user_by_username(ctx.bot, a, chat_id, tuser)
        if found:
            tid, tname = found
    else:
        return await rep(msg,
            f"👑 <b>ADD AUCTIONEER</b>\n{cmd('addauctioneer')} [@Username]\n"
            f"Example: {cmd('addauctioneer')} {nm('@raj_k')}\n"
            "<i>or reply to their message with the command</i>\n"
            f"🗑 {cmd('rmauctioneer')} — remove one")
    if not tid:
        return await rep(msg, f"🤷 I haven't seen {nm('@' + tuser)} in this group yet. Ask them to send a "
                              f"message here, or reply to their message with {cmd('addauctioneer')}.")
    if tid == a.host or is_owner(tid):
        return await rep(msg, "😅 They already control this auction.")
    if is_cohost(a, tid):
        return await rep(msg, f"😅 {nm(tname or '@' + tuser)} is already an auctioneer here.")
    a.co_hosts.append({"id": tid, "username": tuser, "name": tname or ("@" + tuser)})
    save_auctions(force=True)
    await rep(msg, f"✅ <b>New auctioneer added!</b> 👑\n<blockquote>{nm(tname or '@' + tuser)} can now use "
                   f"<b>all auctioneer commands</b> in this auction.</blockquote>"
                   f"🗑 {cmd('rmauctioneer')} — remove one")


async def rmauctioneer(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/rmauctioneer [@Username] (or reply): take a co-auctioneer's access away again."""
    chat_id, msg = update.effective_chat.id, update.message
    if update.effective_chat.type == "private":
        return await rep(msg, "👥 Please use this command in your <b>group</b>.")
    a = AUCTIONS.get(chat_id)
    if not a:
        return await rep(msg, "🤷 There is no auction in this group.")
    if not is_host(a, update.effective_user.id):
        return await rep(msg, "🚫 Only the <b>auctioneer</b> or the bot owner can do that.")
    target = None
    if msg.reply_to_message and msg.reply_to_message.from_user and not ctx.args:
        u = msg.reply_to_message.from_user
        target = next((e for e in a.co_hosts if e.get("id") == u.id), None)
    elif ctx.args:
        un = ctx.args[0].lstrip("@").lower()
        target = next((e for e in a.co_hosts if (e.get("username") or "").lower() == un), None)
    else:
        if not a.co_hosts:
            return await rep(msg, f"📭 No extra auctioneers yet. Add one with {cmd('addauctioneer')}.")
        names = "\n".join(f"• {nm(e.get('name') or '@' + e.get('username', ''))}" for e in a.co_hosts)
        return await rep(msg, f"👑 <b>AUCTIONEERS</b>\n<blockquote>Main ➳ {nm(a.host_name or a.host)}\n{names}</blockquote>"
                              f"🗑 {cmd('rmauctioneer')} [@Username]")
    if not target:
        return await rep(msg, "🤷 That person isn't an extra auctioneer here.")
    a.co_hosts.remove(target)
    save_auctions(force=True)
    await rep(msg, f"🗑 {nm(target.get('name') or '@' + target.get('username', ''))} is no longer an auctioneer.")


async def auctioncard(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/auctioncard - YOUR auction card, any time: in a group or in DM, with or without an auction.
    Nothing in any auction is changed."""
    chat_id, msg = update.effective_chat.id, update.message
    a = AUCTIONS.get(chat_id)
    if not a:  # no auction here: use one you are registered in (mainly for DM), else a blank one
        a = next((x for x in AUCTIONS.values()
                  if x.status != "finished" and find_registered(x, update.effective_user)), None)
    if not a:
        a = Auction(**{f.name: None for f in dataclasses.fields(Auction)
                       if f.default is dataclasses.MISSING and f.default_factory is dataclasses.MISSING})
    # the card of the person who typed the command: his registered entry if he has one (role, base,
    # set, lot number), otherwise built from his Telegram profile - with his own profile picture
    u = update.effective_user
    uname = (u.username or "").lower()

    def mine(x) -> bool:
        return bool(x) and ((x.get("uid") and x.get("uid") == u.id)
                            or (uname and (x.get("username") or "").lower() == uname))

    player, src_set, pos = None, None, 0
    if a.current and mine(a.current):
        player, src_set = a.current, (a.sets[a.set_idx] if a.sets and a.set_idx < len(a.sets) else None)
        pos = (src_set["total"] - len(src_set["queue"]) - 1) if src_set else 0
    if not player:
        for pool in ([a.sets[a.set_idx:]] if a.sets else []) + [a.custom_sets, a.reg_sets]:
            for st in pool:
                for i, x in enumerate(st.get("queue", [])):
                    if mine(x):
                        player, src_set, pos = x, st, i
                        break
                if player:
                    break
            if player:
                break
    if not player:
        player = next((x for x in a.players.values() if mine(x)), None)
    player = dict(player) if player else {"name": u.full_name, "username": u.username or "", "role": "PL"}
    player["uid"] = u.id
    player["name"] = player.get("name") or u.full_name
    player["role"] = norm_role(player)
    player["base"] = player.get("base") or a.default_base
    position = (f"{nm(src_set.get('name', 'Set 1'))} · position {pos + 1}/{max(src_set.get('total') or 0, pos + 1)}"
                if src_set else "Auction position not assigned")
    text = preview_text(player, player["base"], position)
    # a throw-away copy of the auction: only used to fetch the profile picture
    v = dataclasses.replace(a, current=player, photo_ids=dict(a.photo_ids))
    attempts = []
    photo = await player_photo(ctx.bot, v, player)
    if photo:
        attempts.append(("lot", await small_photo(ctx.bot, photo) or photo))
    if find_media("player", chat_id):
        attempts.append(("player", None))
    sent = None
    for key, src in attempts:
        sent, _ = await send_media(ctx.bot, chat_id, key, text, source=src, strict=True)
        if sent:
            break
    if not sent:
        await rep(msg, text)


async def purse(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    a = AUCTIONS.get(update.effective_chat.id)
    if not a:
        return await rep(update.message, "🤷 No auction here.")
    if not a.teams:
        return await rep(update.message, f"📭 No teams yet. Host: {cmd('addaucteam')} [Team_Name]")
    rows = [f"<b>{i}. {nm(t.name.upper())}</b>\n    💰 Purse <b>{t.budget}</b> · 👥 Slots <b>{len(t.squad)}/{a.squad_size}</b>"
            for i, t in enumerate(a.teams.values(), 1)]
    head = (f"💰 <b>TEAM PURSES</b>\n<i>{len(a.teams)} teams · starting purse {a.budget} · "
            f"{'auction is LIVE' if a.status == 'running' else 'auction finished' if a.status == 'finished' else 'before the auction'}"
            f"</i>\n\n")
    await send_long(ctx.bot, update.effective_chat.id, head + "<blockquote>" + "\n".join(rows) + "</blockquote>")


# ======================================================================
#  DM: player registration
# ======================================================================
# ---------- tournament group + channel (set by the owner; players must join before registering) ----------
TCFG_FILE = DATA / "auction_tournament.json"


def _load_tcfg() -> dict:
    d = _db().load_json("auction_tournament", {})
    return d if isinstance(d, dict) else {}


TCFG: dict = _load_tcfg()  # {"group": {"id","title","link"}, "channel": {...}}


def _save_tcfg():
    _db().save_json("auction_tournament", TCFG)


async def _resolve_chat(bot, ref: str):
    ref = ref.strip()
    m = re.match(r"^(?:https?://)?t\.me/([A-Za-z][A-Za-z0-9_]{3,})/?$", ref)
    if m:
        ref = "@" + m.group(1)
    elif re.fullmatch(r"-?\d{5,}", ref):
        ref = int(ref)
    elif re.fullmatch(r"@?[A-Za-z][A-Za-z0-9_]{3,}", ref):
        ref = "@" + ref.lstrip("@")
    else:
        return None
    try:
        return await bot.get_chat(ref)
    except Exception as e:
        log.info("get_chat(%s) failed: %s", ref, e)
        return None


def join_status() -> str:
    rows = []
    for kind, icon in (("group", "👥 Group"), ("channel", "📢 Channel")):
        e = TCFG.get(kind)
        rows.append(f"{icon}: " + (f"<b>{nm(e['title'])}</b>" if e else "<i>not set</i>"))
    return "\n".join(rows)


async def _set_join(update: Update, ctx: ContextTypes.DEFAULT_TYPE, kind: str):
    """/setaucgroup | /setaucchannel  [@username | chat_id | t.me/username] [invite_link]  (owner only)."""
    msg, chat = update.message, update.effective_chat
    me = {"group": "setaucgroup", "channel": "setaucchannel", "log": "setlog"}[kind]
    if not is_owner(update.effective_user.id):
        return await rep(msg, "🚫 Only the <b>owner</b> can set the tournament " + kind + ".")
    args = ctx.args
    if args and args[0].lower() in ("off", "remove", "clear", "none"):
        TCFG.pop(kind, None)
        _save_tcfg()
        return await rep(msg, f"🗑 Tournament {kind} removed — players won't be asked to join it.")
    if not args:
        if kind in ("group", "log") and chat.type != "private":
            ref = str(chat.id)  # sent inside the group itself: use this chat
        else:
            return await rep(msg,
                f"🔗 <b>TOURNAMENT {kind.upper()}</b>\n{join_status()}\n\n"
                f"Set it: {cmd(me)} [@username or chat_id]"
                + (f"\n💡 Or send {cmd(me)} inside the group itself." if kind == "group" else "")
                + f"\nPrivate {kind}? Add the id, then the invite link: {cmd(me)} -1001234567890 https://t.me/+abc\n"
                f"🗑 Remove: {cmd(me)} off\n\n"
                "⚠️ Add me to it first (as <b>admin</b> for a channel) so I can check who has joined.")
    else:
        ref = args[0]
    c = await _resolve_chat(ctx.bot, ref)
    if c is None:
        return await rep(msg,
            "🚫 I couldn't find that chat. Add me to it first (admin for a channel), then use its "
            f"@username or numeric id, e.g. {nm('-1001234567890')}.\n"
            "Private invite links can't be looked up — send the id, then the link as a second value.")
    ok_types = {"group": ("group", "supergroup"), "channel": ("channel",),
                "log": ("channel", "group", "supergroup")}[kind]
    if c.type not in ok_types:
        return await rep(msg, f"🚫 That is a <b>{c.type}</b>, not a {kind}.")
    try:  # I must be in there to see members
        st = (await ctx.bot.get_chat_member(c.id, ctx.bot.id)).status
    except Exception:
        st = None
    if kind == "log":
        TCFG["log"] = {"id": c.id, "title": c.title or str(c.id), "link": ""}
        _save_tcfg()
        try:
            await ctx.bot.send_message(c.id, fancy("✅ <b>Registration log connected.</b> New player registrations will appear here."), parse_mode=ParseMode.HTML)
        except Exception as ex:
            TCFG.pop("log", None)
            _save_tcfg()
            return await rep(msg, f"🚫 I can't post in <b>{nm(c.title)}</b> ({nm(ex)}). Make me an admin there and try again.")
        return await rep(msg, f"✅ Log channel set to <b>{nm(c.title)}</b>.")
    if st not in ("member", "administrator", "creator"):
        return await rep(msg, f"🚫 I'm not in <b>{nm(c.title)}</b>. Add me there "
                              f"({'as admin' if kind == 'channel' else 'as a member or admin'}), then try again.")
    link = next((x for x in args[1:] if x.startswith("http")), "")
    if not link:
        link = f"https://t.me/{c.username}" if c.username else (getattr(c, "invite_link", "") or "")
    TCFG[kind] = {"id": c.id, "title": c.title or str(c.id), "link": link}
    _save_tcfg()
    warn = ""
    if kind == "channel" and st != "administrator":
        warn += "\n⚠️ Make me an <b>admin</b> of the channel, otherwise I can't see its members."
    if not link:
        warn += (f"\n⚠️ No join link found. Add one: {cmd(me)} {c.id} https://t.me/+abc")
    await rep(msg, f"✅ Tournament {kind} set to <b>{nm(c.title)}</b>.\n\n{join_status()}\n"
                   f"👥 Players must join before they can register.{warn}")


async def setgroup(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await _set_join(update, ctx, "group")


async def setchannel(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await _set_join(update, ctx, "channel")


async def setlog(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await _set_join(update, ctx, "log")


def log_chat_id():
    """Log channel: /setlog (saved) or LOG_CHANNEL_ID in .env."""
    e = TCFG.get("log")
    if e:
        return e["id"]
    v = os.getenv("LOG_CHANNEL_ID", "").strip()
    return int(v) if re.fullmatch(r"-?\d+", v) else (v or None)


async def send_reg_log(bot, a, user, r, updated: bool):
    cid = log_chat_id()
    if not cid:
        log.warning("registration not logged: no log channel (use /setlog or LOG_CHANNEL_ID)")
        return
    un = f"@{r['username']}" if r["username"] else "—"
    text = (("🔁 <b>PLAYER REGISTRATION UPDATED</b>" if updated else "🆕 <b>NEW PLAYER REGISTRATION</b>") + "\n\n"
            f"🏆 Tournament: <b>{nm(a.title or TOURNAMENT)}</b>\n"
            f"👤 Username: <b>{nm(un)}</b>\n"
            f"🧢 Name: <b>{nm(r['name'])}</b>\n"
            f"🆔 Telegram ID: {nm(user.id)}\n"
            f"👥 Total registered: <b>{len(a.players)}</b>\n"
            f"🕒 {nm(time.strftime('%d %b %Y, %I:%M %p'))}")
    try:
        await say(bot, cid, text)
    except Exception as e:
        log.warning("could not post to log channel %s: %s", cid, e)


async def missing_joins(bot, user_id: int, a: Auction) -> list:
    """[(kind, entry, 'no' | 'error')] for each required chat the user is not in (or can't be checked)."""
    out = []
    for kind, e in (("group", a.reg_group), ("channel", a.reg_channel)):
        if not e:
            continue
        try:
            m = await bot.get_chat_member(e["id"], user_id)
            ok = m.status in ("member", "administrator", "creator") or \
                 (m.status == "restricted" and getattr(m, "is_member", False))
            state = None if ok else "no"
        except Exception as ex:
            log.warning("membership check of %s in %s failed: %s", user_id, e["id"], ex)
            state = "error"
        if state:
            out.append((kind, e, state))
    return out


async def ask_join(message, chat_id: int):
    """Step 1: Join Channel + Join Group buttons and a Verify Membership button."""
    a = AUCTIONS[chat_id]
    bot = message.get_bot()
    rows = []
    for e, icon, word in ((a.reg_channel, "📢", "tournament channel"), (a.reg_group, "👥", "tournament group")):
        if not e:
            continue
        if not e.get("link"):  # no stored link: try to make one now
            try:
                e["link"] = await bot.export_chat_invite_link(e["id"])
            except Exception:
                e["link"] = ""
        if e["link"]:
            rows.append([Btn(f"{icon} " + sc(f"join {word}"), url=e["link"])])
    rows.append([Btn("✅ " + sc("verify membership"), callback_data=f"reg:check:{chat_id}")])
    what = " and ".join(w for e, w in ((a.reg_channel, "channel"), (a.reg_group, "group")) if e)
    both = "BOTH the" if a.reg_group and a.reg_channel else "the"
    await rep(message, "🔐 <b>MANDATORY STEP</b>\n"
                       f"<b>Member Verification</b>\n{DIV}\n"
                       f"<blockquote>Before registration, join <b>{both}</b> official <b>{nm(a.title)}</b> "
                       f"tournament <b>{what}</b>. Then tap <b>Verify Membership</b> — "
                       "I take your name and username from your Telegram profile automatically.</blockquote>",
              reply_markup=Markup(rows))


async def reg_check(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Verify Membership button: re-check, then carry on with the registration."""
    q = update.callback_query
    try:
        chat_id = int(q.data.split(":")[2])
    except (IndexError, ValueError):
        await q.answer()
        return ConversationHandler.END
    a = AUCTIONS.get(chat_id)
    if not a or not a.reg_open:
        await q.answer(sc("🔒 registration is closed."), show_alert=True)
        return ConversationHandler.END
    if await missing_joins(ctx.bot, q.from_user.id, a):
        await q.answer(sc("❌ you haven't joined yet. join, then tap verify again."), show_alert=True)
        return ConversationHandler.END
    await q.answer(sc("✅ verified"))
    try:
        await q.edit_message_text(fancy("🔐 Membership: <b>Verified</b> ✅"), parse_mode=ParseMode.HTML)
    except Exception:
        pass
    return await begin_reg(update, ctx, chat_id, checked=True, edit=True)


async def reg_edit(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """'Edit my details' under the Already Registered message."""
    q = update.callback_query
    await q.answer()
    try:
        chat_id = int(q.data.split(":")[2])
    except (IndexError, ValueError):
        return ConversationHandler.END
    return await begin_reg(update, ctx, chat_id, edit=True)


async def start_payload(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """DM deep link from the group's Register button: /start reg_<chat_id> (or /start register)
    behaves exactly like typing /register."""
    arg = (ctx.args or [""])[0]
    if arg.startswith("reg_"):
        try:
            return await begin_reg(update, ctx, int(arg[4:]))
        except ValueError:
            pass
    return await register_cmd(update, ctx)


USERNAME, NAME, ROLE = range(3)
REG_STEPS = 3


async def private_start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/start in the bot's DM: welcome + the Player Registration button."""
    if ctx.args and ctx.args[0].startswith("reg_"):  # the "register in dm" link from a group
        try:
            return await begin_reg(update, ctx, int(ctx.args[0][4:]))
        except ValueError:
            pass
    await send_media(ctx.bot, update.effective_chat.id, "welcome",
        f"🏏 <b>{nm(BRAND)}</b> 🏆\n🏆 <b>{nm(TOURNAMENT)}</b>\n\n"
        "🧢 <b>Cricketers:</b> tap <b>Player Registration</b> below to sign up for an auction.\n"
        f"👑 <b>Hosts:</b> add me to your group and send {cmd('start')} there to set up the auction "
        "(sudo access needed — ask the owner).\n"
        f"📖 {cmd('help')} — all commands",
        reply_markup=Markup([[Btn("📝 " + sc("player registration"), callback_data="reg:start")]]))
    return ConversationHandler.END


async def register_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/register and the Player Registration button: join the auction whose registration is open."""
    q = update.callback_query
    if q:
        await q.answer()
    msg = update.effective_message
    chat = update.effective_chat
    if chat.type != "private":  # in a group: only the auction of this group / its tournament group
        here = AUCTIONS.get(chat.id)
        if here and not q:  # /register @Username | User_ID | reply: the host registers someone else
            staff = is_host(here, update.effective_user.id) or is_sudo(update.effective_user.id)
            replied = msg.reply_to_message and msg.reply_to_message.from_user
            if ctx.args or (staff and replied and not replied.is_bot
                            and replied.id != update.effective_user.id):
                await staff_register(update, ctx, here, staff)
                return ConversationHandler.END
        if here and here.mode and here.status == "lobby":  # lobby flow: register right in the group
            _ok, text = await lobby_join(ctx.bot, chat.id, update.effective_user)
            await rep(msg, text)
            await update_lobby(ctx.bot, chat.id)
            return ConversationHandler.END
        linked = [c for c, a in AUCTIONS.items()
                  if c == chat.id or (a.reg_group and a.reg_group.get("id") == chat.id)]
        if not linked:
            return ConversationHandler.END  # a group with no auction: stay silent
        open_chats = [c for c in linked if AUCTIONS[c].reg_open]
    else:
        open_chats = [c for c, a in AUCTIONS.items() if a.reg_open]
    if not open_chats:
        await rep(msg, "🔒 <b>No registration is open right now.</b>\n"
                       "Ask your host to open it, then tap <b>Player Registration</b> again 🙏")
        return ConversationHandler.END
    last = ctx.user_data.get("reg_chat")
    if len(open_chats) == 1 or (last in open_chats and not q):
        return await begin_reg(update, ctx, open_chats[0] if len(open_chats) == 1 else last)
    rows = []
    for c in open_chats:  # several auctions are taking players: let the player choose
        try:
            label = (await ctx.bot.get_chat(c)).title
        except Exception:
            label = AUCTIONS[c].title
        rows.append([Btn("🏏 " + (label or f"Auction {c}")[:40], callback_data=f"reg:pick:{c}")])
    await rep(msg, "🏏 <b>Which auction do you want to join?</b>", reply_markup=Markup(rows))
    return ConversationHandler.END


async def reg_pick(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    try:
        chat_id = int(q.data.split(":")[2])
    except (IndexError, ValueError):
        return ConversationHandler.END
    return await begin_reg(update, ctx, chat_id)


async def begin_reg(update: Update, ctx: ContextTypes.DEFAULT_TYPE, chat_id: int, checked: bool = False,
                    edit: bool = False):
    msg = update.effective_message
    a = AUCTIONS.get(chat_id)
    if not a or not a.reg_open:
        await rep(msg, "🔒 Registration isn't open for that auction.")
        return ConversationHandler.END
    user = update.effective_user
    if a.mode and is_locked(a, user.username or "", user.id):
        await rep(msg, "🚫 You're already in a team (captain / vice-captain / retained).")
        return ConversationHandler.END
    mine = find_registered(a, user)
    if mine and not (checked or edit):  # already in: a private "Already Registered" message
        await rep(msg,
            "✅ <b>ALREADY REGISTERED</b>\n"
            f"🏆 <b>{nm(a.title)}</b>\n{DIV}\n"
            f"<blockquote>🧢 Name ➳ <b>{nm(mine['name'])}</b>\n"
            f"👤 Username ➳ <b>{nm('@' + mine['username']) if mine.get('username') else '—'}</b></blockquote>\n"
            f"{spot_line(a, mine)}",
            reply_markup=Markup([[Btn("🔄 " + sc("refresh my details"), callback_data=f"reg:edit:{chat_id}")]]))
        return ConversationHandler.END
    if not (checked or edit) and (a.reg_group or a.reg_channel):  # join the group + channel and verify
        await ask_join(msg, chat_id)
        return ConversationHandler.END
    # no name / username questions: both are taken from the player's Telegram profile
    ctx.user_data["reg_chat"] = chat_id
    ctx.user_data["reg"] = {"name": (user.full_name or user.first_name or "Player")[:40],
                            "username": user.username or ""}
    await send_media(ctx.bot, update.effective_chat.id, "register",
                     "📝 <b>PLAYER REGISTRATION</b> 🏏" + (f"\n🏆 <b>{nm(a.title)}</b>" if a.title else ""),
                     media_chat=chat_id)
    return await finish_reg(update, ctx)


async def ask_name(message, user, prefix: str = ""):
    """Step 2: the name shown in the auction."""
    await rep(message, prefix + f"<b>2/{REG_STEPS}</b> 🧢 What <b>name</b> should appear in the auction?\n"
                                f"Type it, or tap below. ({cmd('cancelreg')} to stop)",
              reply_markup=Markup([[Btn("✅ " + sc("use") + f' "{user.full_name}"',
                                        callback_data="name_default")]]))
    return NAME


async def ask_username(message, user):
    """Step 3: the Telegram username."""
    if user.username:
        how = (f"Type it (e.g. {nm('@' + user.username)}) or tap below.")
        kb = Markup([[Btn("✅ " + sc("use") + f" @{user.username}", callback_data="un_default")]])
    else:
        how = "You don't seem to have one — send <b>-</b> to continue without."
        kb = None
    await rep(message, f"<b>3/{REG_STEPS}</b> 👤 What's your Telegram <b>username</b>?\n" + how, reply_markup=kb)
    return USERNAME


async def name_default(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    ctx.user_data.setdefault("reg", {})["name"] = q.from_user.full_name
    await q.edit_message_text(fancy(f"<b>2/{REG_STEPS}</b> 🧢 Name: <b>{nm(q.from_user.full_name)}</b> ✅"), parse_mode=ParseMode.HTML)
    return await ask_username(q.message, q.from_user)


async def name_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    name = update.message.text.strip()[:40]
    ctx.user_data.setdefault("reg", {})["name"] = name
    await rep(update.message, f"🧢 Name: <b>{nm(name)}</b> ✅")
    return await ask_username(update.message, update.effective_user)


async def username_default(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    un = q.from_user.username or ""
    ctx.user_data.setdefault("reg", {})["username"] = un
    await q.edit_message_text(fancy(f"<b>3/{REG_STEPS}</b> 👤 Username: <b>{nm('@' + un) if un else '—'}</b> ✅"), parse_mode=ParseMode.HTML)
    return await finish_reg(update, ctx)


async def username_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    raw = update.message.text.strip().lstrip("@")
    if raw.lower() in NO_USER:
        un = ""
    elif USER_RE.match(raw):
        un = raw
    else:
        await rep(update.message, "🚫 A username uses only letters, numbers and _ (3-32 characters).\n"
                                  "Try again, or send <b>-</b> if you have none.")
        return USERNAME
    ctx.user_data.setdefault("reg", {})["username"] = un
    await rep(update.message, f"👤 Username: <b>{nm('@' + un) if un else '—'}</b> ✅")
    return await finish_reg(update, ctx)


async def finish_reg(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    msg = update.effective_message
    a = AUCTIONS.get(ctx.user_data.get("reg_chat"))
    if not a or not a.reg_open:
        await rep(msg, "🔒 Registration has closed, nothing was saved.")
        return ConversationHandler.END
    r, user = ctx.user_data.get("reg", {}), update.effective_user
    if not all(k in r for k in ("username", "name")):
        await rep(msg, "⚠️ Something went wrong, please send /register again.")
        return ConversationHandler.END
    r["role"] = "PL"  # no role question any more
    for k, q in list(a.players.items()):  # added by hand with /addplayerreg before: merge, no duplicate
        if not q.get("uid") and user.username and (q.get("username") or "").lower() == user.username.lower():
            a.players.pop(k, None)
    updated = user.id in a.players
    # no base price is asked: the auctioneer's default base price applies at the auction
    a.players[user.id] = {"uid": user.id, "username": r["username"], "name": r["name"], "role": "PL",
                          "base": None, "note": ""}
    if a.status == "running":  # auction already started: the new player joins an upcoming set
        add_live_player(a, a.players[user.id])
    await rep(msg,
        "✅ <b>REGISTRATION DONE!</b> 🎉\n"
        f"🏆 <b>{nm(a.title)}</b>\n{DIV}\n"
        f"<blockquote>🧢 Name ➳ <b>{nm(r['name'])}</b>\n"
        f"👤 Username ➳ <b>{nm('@' + r['username']) if r['username'] else '—'}</b></blockquote>\n"
        f"{spot_line(a, a.players[user.id])}\n"
        f"🔁 Send {cmd('register')} again to edit your details.")
    sync_reg_sets(a)
    save_auctions(force=True)  # the registration is on disk AND in the Telegram backup within seconds
    if BACKUP_SOON:
        BACKUP_SOON(3)
    await send_reg_log(ctx.bot, a, user, r, updated)
    return ConversationHandler.END


def live_spot(a: Auction, r: dict):
    """(set, position) of a player inside the RUNNING auction's sets, or None."""
    k = reg_key(r)
    for s in a.sets:
        for j, p in enumerate(s["queue"], 1):
            if reg_key(p) == k:
                return s, j
    for j, p in enumerate(a.unsold, 1):  # waiting in the unsold list
        if reg_key(p) == k:
            return {"name": "🔁 Unsold list", "total": len(a.unsold)}, j
    return None


def add_live_player(a: Auction, r: dict):
    """A player registers while the auction is running (registration still open): he joins a random
    upcoming set that has room, else any set that hasn't been announced yet, else the end of the
    auction. A player who is already in (queued, up now, sold or unsold) only gets his details
    refreshed. Returns the set he is in, or None."""
    k = reg_key(r)
    for _state, q, _t in auction_players(a):
        if reg_key(q) == k:
            q["name"], q["username"] = r["name"], r.get("username") or ""
            return None
    for q in a.unsold:
        if reg_key(q) == k:
            q["name"], q["username"] = r["name"], r.get("username") or ""
            return None
    p = dict(r)
    p["role"] = norm_role(r)
    p["base"] = r.get("base") or a.default_base
    p["id"] = 1 + max([q.get("id", 0) for _st, q, _t in auction_players(a)] + [0])
    if a.sets_done:  # all sets are over: the unsold list is the next thing to be auctioned
        a.unsold.append(p)
        return {"name": "🔁 Unsold list", "queue": a.unsold, "total": len(a.unsold)}
    upcoming = [s for s in a.sets[a.set_idx:] if not s.get("announced")]
    room = [s for s in upcoming if len(s["queue"]) < max(int(a.set_size or SET_SIZE), 1)]
    pool = room or upcoming
    if pool:
        s = random.choice(pool)
        s["queue"].append(p)
        s["total"] += 1
    else:
        queue_at_end(a, p)
        s = a.sets[-1]
    return s


def spot_line(a: Auction, r: dict) -> str:
    if a.status == "running":
        sp = live_spot(a, r)
        if not sp:
            return "📦 You are already in the auction."
        s, j = sp
        return f"📦 You're in <b>{s['name']}</b> · spot <b>{j}/{s['total']}</b> — the auction is live!"
    sync_reg_sets(a)
    sp = reg_spot(a, r)
    if not sp:
        return "📦 You'll be placed in a set automatically."
    i, j, s = sp
    return (f"📦 You're in <b>{s['name']}</b> · spot <b>{j}/{s['total']}</b>\n"
            f"👀 Everyone can see the sets with {cmd('auctionsets')} in the group.")


async def cancelreg(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await rep(update.message, "🛑 Registration cancelled (nothing saved).")
    return ConversationHandler.END


# ======================================================================
#  AUCTION FLOW
# ======================================================================
STATS_LOOKUP = None  # set by register(): user_id -> {"matches", "runs", "wickets", "eco"}


def stats_block(uid) -> str:
    """Career stats from the cricket bot; '' when it has not been connected."""
    if not STATS_LOOKUP or not uid:
        return ""
    try:
        d = STATS_LOOKUP(uid) or {}
    except Exception as e:
        log.warning("stats lookup failed: %s", e)
        return ""
    if not d:
        return ""
    eco = d.get("eco")
    eco = f"{eco:.2f}" if isinstance(eco, (int, float)) else "—"
    return (f"🎽 <b>Matches:</b> {d.get('matches', 0)}  •  <b>Runs:</b> {d.get('runs', 0)}\n"
            f"🎯 <b>Wickets:</b> {d.get('wickets', 0)}  •  <b>Eco:</b> {eco}\n")


def preview_text(player: dict, base: int, position: str) -> str:
    stats = stats_block(player.get("uid")) or "🎽 <b>Matches:</b> —  •  <b>Runs:</b> —\n🎯 <b>Wickets:</b> —  •  <b>Eco:</b> —\n"
    return (f"🪞 <b>AUCTION CARD PREVIEW</b>\n  👤 <b>{ment(player)}</b>\n🎟 {position}\n\n"
            f"{stats}\n💵 <b>BASE</b> · {base}\n<i>Preview only · not a live bidding card</i>")


def lot_text(a: Auction) -> str:
    """Premium player card: bold headings + quoted blocks (the profile picture is attached above it)."""
    p, s = a.current, a.sets[a.set_idx]
    lot_no = s["total"] - len(s["queue"])
    who = ((f"<b>{nm(a.teams[a.bidder].name)}</b>"
            + (f" · 🙋 <b>{nm(a.bidder_by)}</b>" if a.bidder_by else ""))
           if a.bidder else "<b>No bids yet</b>")
    role = "" if p["role"] == "PL" else f" · <b>{ROLE_PLAIN[p['role']]}</b>"
    note = f"<blockquote><i>{nm(p['note'])}</i></blockquote>\n" if p.get("note") else ""
    return (f"🔨 <b>NOW ON THE BLOCK</b> · <b>LOT {lot_no}/{s['total']}</b>\n{DIV}\n"
            f"<blockquote>{ROLE_EMOJI[p['role']]} <b>{ment(p)}</b>{role}\n"
            f"📦 {set_label(s, a.set_idx)}</blockquote>\n"
            f"{stats_block(p.get('uid'))}"
            f"{note}"
            f"<blockquote>💎 Base Price ➳ <b>{p['base']}</b>\n"
            f"💰 Current Bid ➳ <b>{a.bid or '—'}</b>\n"
            f"👑 Leading ➳ {who}</blockquote>\n{DIV}\n"
            f"<blockquote>⌨️ Bid with <b>{cmd('bid')} [points]</b> · minimum <b>{bid_floor(a)}</b>\n"
            f"⏱ Sold <b>{a.bid_timer}s</b> after the last bid</blockquote>")


def bid_floor(a: Auction) -> int:
    return a.current["base"] if not a.bidder else a.bid + 1


def bid_keyboard(a: Auction, chat_id: int | None = None):
    """Bidding buttons are OFF (captains and vice-captains bid with /bid [points]); the only button
    is the link that opens the live auction in the mini app (needs MINIAPP_URL + MINIAPP_SHORTNAME)."""
    try:
        import miniapp
        mk = miniapp.auction_markup(chat_id) if chat_id else None
        if not mk:
            return None
        b = mk.inline_keyboard[0][0]
        return Markup([[Btn("📺 " + sc("watch auction live"), url=b.url, web_app=b.web_app,
                            style="success")]])
    except Exception:
        return None
    if not a.current:
        return None
    floor, inc = bid_floor(a), max(1, a.budget // 50)
    amounts = []
    for x in (floor, floor + inc, floor + 3 * inc):
        if x not in amounts:
            amounts.append(x)
    lot = a.current.get("lot", 0)
    icons = ("🔨", "🔥", "🚀")
    return Markup([[Btn(f"{icons[i]} " + sc("bid") + f" {x}", callback_data=f"bd:{lot}:{x}")
                    for i, x in enumerate(amounts)]])


async def refresh_lot(bot, chat_id, a: Auction):
    text, kb = fancy(lot_text(a)), bid_keyboard(a, chat_id)
    try:
        if a.lot_media:
            await bot.edit_message_caption(chat_id=chat_id, message_id=a.msg_id,
                                           caption=text, parse_mode=ParseMode.HTML, reply_markup=kb)
        else:
            await bot.edit_message_text(text, chat_id=chat_id, message_id=a.msg_id,
                                        parse_mode=ParseMode.HTML, reply_markup=kb)
    except Exception as e:
        log.debug("lot edit skipped: %s", e)


async def player_photo(bot, a: Auction, p: dict):
    """file_id of the player's Telegram profile picture, or None (no picture / hidden by privacy)."""
    uid = p.get("uid")
    if not uid:
        return None
    if uid not in a.photo_ids:
        fid = ""
        try:
            ph = await bot.get_user_profile_photos(uid, limit=1)
            if ph.total_count and ph.photos:
                fid = ph.photos[0][-1].file_id
        except Exception as e:
            log.info("profile photo of %s not available: %s", uid, e)
        a.photo_ids[uid] = fid
    return a.photo_ids[uid] or None


async def small_photo(bot, file_id: str, size: int = 320):
    """Shrink the profile picture so the player card stays small in the chat (needs Pillow)."""
    try:
        from PIL import Image
        f = await bot.get_file(file_id)
        raw = await f.download_as_bytearray()
        im = Image.open(io.BytesIO(bytes(raw))).convert("RGB")
        im.thumbnail((size, size))
        out = io.BytesIO()
        im.save(out, "JPEG", quality=85)
        out.seek(0)
        out.name = "player.jpg"
        return out
    except Exception as e:  # no Pillow / download failed: the normal picture is used
        log.info("small photo skipped: %s", e)
        return None


def fmt_wait(sec: int) -> str:
    if sec and sec % 60 == 0:
        m = sec // 60
        return f"{m} minute" + ("s" if m != 1 else "")
    return f"{sec} seconds"


async def announce_set(ctx: ContextTypes.DEFAULT_TYPE, chat_id: int, a: Auction, s: dict):
    """Post the FULL set (every player) and pin it."""
    lines = [f"📌 <b>{set_label(s, a.set_idx).upper()}</b> · <b>{a.set_idx + 1}/{len(a.sets)}</b> ✦ <b>UP NEXT</b>", DIV,
             f"<blockquote>🧢 Players ➳ <b>{s['total']}</b>\n"
             f"⏱ Bidding starts in ➳ <b>{fmt_wait(a.set_wait)}</b></blockquote>", DIV,
             "<blockquote>"]
    for n, p in enumerate(s["queue"], 1):
        lines.append(f"<b>{n}.</b> {ROLE_EMOJI[p['role']]} <b>{ment(p)}</b> · Base <b>{p.get('base') or a.default_base}</b>")
    lines.append("</blockquote>")
    text = "\n".join(lines)
    if len(text) <= 900 and find_media("live", chat_id):
        msg, _ = await send_media(ctx.bot, chat_id, "live", text)
    else:
        msg = None
        for chunk in [text[i:i + 3800] for i in range(0, len(text), 3800)]:
            m = await say(ctx.bot, chat_id, chunk)
            msg = msg or m
    if a.pin_id:  # drop the previous set's pin
        try:
            await ctx.bot.unpin_chat_message(chat_id, a.pin_id)
        except Exception:
            pass
        a.pin_id = None
    try:
        await ctx.bot.pin_chat_message(chat_id, msg.message_id, disable_notification=False)
        a.pin_id = msg.message_id
    except Exception as e:
        log.info("pin failed: %s", e)
        await say(ctx.bot, chat_id, "⚠️ I couldn't pin the set — make me an admin with the <b>Pin messages</b> permission.")


async def nominate(ctx: ContextTypes.DEFAULT_TYPE):
    chat_id = ctx.job.chat_id
    a = AUCTIONS.get(chat_id)
    if not a or a.status != "running" or a.paused:
        return
    open_teams = [t for t in a.teams.values() if len(t.squad) < a.squad_size]
    while a.set_idx < len(a.sets) and not a.sets[a.set_idx]["queue"]:
        a.set_idx += 1
    if a.sets_done:  # paused: the auctioneer decides (/startunsold or /end_auction)
        return
    if a.set_idx >= len(a.sets) and open_teams and a.unsold:
        a.sets_done = True
        a.current = None
        if a.pin_id:
            try:
                await ctx.bot.unpin_chat_message(chat_id, a.pin_id)
            except Exception:
                pass
            a.pin_id = None
        save_auctions(force=True)
        return await say(ctx.bot, chat_id,
            f"🏁 <b>ALL SETS ARE DONE!</b>\n<blockquote>❌ Unsold players ➳ <b>{len(a.unsold)}</b>\n"
            f"🏟 Teams with open slots ➳ <b>{len(open_teams)}</b></blockquote>"
            f"🔁 {cmd('startunsold')} — auction the unsold players once again\n"
            f"🏁 {cmd('end_auction')} — end the auction and get the PDFs\n"
            f"<i>Only the auctioneer or the bot owner can use these.</i>")
    if a.set_idx >= len(a.sets) or not open_teams:
        return await finish(ctx, chat_id)
    s = a.sets[a.set_idx]
    if not s["announced"]:  # new set: post + pin the full list, bidding starts after the pause
        s["announced"] = True
        await announce_set(ctx, chat_id, a, s)
        ctx.job_queue.run_once(nominate, a.set_wait, chat_id=chat_id, name=f"next-{chat_id}")
        return
    a.current, a.bid, a.bidder, a.bidder_by = s["queue"].pop(0), 0, None, ""
    a.current["set_name"] = s["name"]
    p = a.current
    a.bid_at = time.time()  # the lot clock starts now
    feed_add(a, "lot", f"{p['name']} is up · base {p['base']}")
    p["lot"] = int(time.time() * 1000) % 1_000_000_000  # stale bid buttons of an old lot are rejected
    # picture order: the player's Telegram profile picture -> the common picture set with
    # /addfile player -> a generated lot card -> plain text
    attempts = []
    photo = await player_photo(ctx.bot, a, p)
    if photo:
        attempts.append(("lot", await small_photo(ctx.bot, photo) or photo))
    if find_media("player", chat_id):
        attempts.append(("player", None))
    if lot_card:
        try:
            attempts.append(("lot", lot_card(p["name"], ROLE_PLAIN[p["role"]], p["base"], s["name"],
                                             s["total"] - len(s["queue"]), s["total"],
                                             username=p.get("username", ""))))
        except Exception as e:
            log.warning("lot card failed: %s", e)
    msg, a.lot_media = None, False
    for key, src in attempts:
        msg, a.lot_media = await send_media(ctx.bot, chat_id, key, lot_text(a),
                                            source=src, strict=True, reply_markup=bid_keyboard(a, chat_id))
        if msg:
            break
    if not msg:
        msg, a.lot_media = await send_media(ctx.bot, chat_id, "lot", lot_text(a),
                                            reply_markup=bid_keyboard(a, chat_id))
    a.msg_id = msg.message_id
    save_auctions()
    arm_lot(ctx, chat_id, a)


# (seconds left, call) - after a bid the bot counts the lot down like a real auctioneer
COUNTDOWN = [
    (10, "⏳ <b>10 SECONDS LEFT!</b>"),
    (3, "🔨 <b>GOING ONCE!</b>"),
    (2, "🔨🔨 <b>GOING TWICE!</b>"),
    (1, "🔨🔨🔨 <b>GOING THRICE!</b>"),
]


def arm_lot(ctx, chat_id: int, a: Auction):
    """(Re)start the lot clock. With a bid on the table the countdown calls are scheduled too
    (10s left, going once / twice / thrice at 3 / 2 / 1s), then close_lot sells the player."""
    cancel_jobs(ctx, f"lot-{chat_id}")
    if a.paused:  # frozen: /resumeauction re-arms the clock
        return
    total = a.bid_timer
    if a.bidder:
        for left, _ in COUNTDOWN:
            if total - left > 0:  # short timers simply skip the calls that don't fit
                ctx.job_queue.run_once(lot_call, total - left, chat_id=chat_id,
                                       name=f"lot-{chat_id}", data=left)
    ctx.job_queue.run_once(close_lot, total, chat_id=chat_id, name=f"lot-{chat_id}")


async def lot_call(ctx: ContextTypes.DEFAULT_TYPE):
    chat_id = ctx.job.chat_id
    a = AUCTIONS.get(chat_id)
    if not a or not a.current or not a.bidder or a.paused:
        return
    text = dict(COUNTDOWN)[ctx.job.data]
    await say(ctx.bot, chat_id,
              f"{text}\n<blockquote>{ROLE_EMOJI[a.current['role']]} <b>{pname(a.current)}</b>\n"
              f"💰 Bid ➳ <b>{a.bid}</b> · 👑 <b>{nm(a.teams[a.bidder].name)}</b></blockquote>")


async def do_bid(ctx, chat_id: int, user, amount: int):
    """Shared by /bid and the bid buttons. Returns an error text (HTML) or None when the bid is in."""
    a = AUCTIONS.get(chat_id)
    if not a or a.status != "running" or not a.current:
        return "⌛ <b>No player is up for bidding right now.</b>"
    if a.paused:
        return f"⏸ <b>The auction is paused.</b> Wait for the host to {cmd('resumeauction')}."
    remember_user(chat_id, user)
    t = find_bidder_team(a, user)  # captain / VC, or the 2 bidders set with /addbidder
    if not t:
        return "🚫 <b>Only a team's bidders can bid (its captain and vice-captain, or the 2 set with /addbidder).</b>"
    if len(t.squad) >= a.squad_size:
        return "✅ <b>Your squad is full.</b>"
    if tkey(t.name) == a.bidder:
        return "👑 <b>Your team already has the top bid.</b>"
    floor = bid_floor(a)
    if amount < floor:
        return f"⚡ <b>Your bid must be at least {floor}.</b>"
    if amount > max_bid(a, t):
        return f"💸 <b>Your max bid is {max_bid(a, t)}</b> (you must afford a full squad)."
    a.bid, a.bidder, a.bidder_by = amount, tkey(t.name), user.full_name
    a.bid_at = time.time()
    feed_add(a, "bid", f"{t.name} bid {amount}", team=t.code, amt=amount, by=user.full_name)
    save_auctions()
    arm_lot(ctx, chat_id, a)
    # uses the picture / GIF saved with /addfile aucbid (plain text if none is saved)
    await send_media(ctx.bot, chat_id, "bid", bid_text(a.current, t, user, amount))
    await refresh_lot(ctx.bot, chat_id, a)
    return None


async def bid_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/bid [points] - a team manager / vice-captain bids on the player that is up."""
    msg, user, chat = update.message, update.effective_user, update.effective_chat
    if not msg or chat.type == "private":
        return await rep(msg, "🚫 <b>Use /bid inside the auction group.</b>")
    amount = ctx.args[0] if ctx.args else ""
    if not amount.isdigit():
        return await rep(msg, f"⌨️ <b>Usage:</b> {cmd('bid')} [points]  e.g. {cmd('bid')} 5")
    err = await do_bid(ctx, chat.id, user, int(amount))
    if err:
        await rep(msg, err)


async def on_bid_button(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """One-tap bid under the player card: bd:<lot>:<amount>."""
    q = update.callback_query
    try:
        _, lot, amount = q.data.split(":")
        lot, amount = int(lot), int(amount)
    except ValueError:
        return await q.answer()
    chat_id = q.message.chat_id
    # bid buttons were switched off: bids are placed with /bid only (this catches old messages)
    return await q.answer(sc("bid buttons are off. use /bid [points] in the group."), show_alert=True)
    a = AUCTIONS.get(chat_id)
    if not a or a.status != "running" or not a.current or a.current.get("lot") != lot:
        return await q.answer(sc("⌛ that player is already done."), show_alert=True)
    err = await do_bid(ctx, chat_id, q.from_user, amount)
    if err:
        return await q.answer(re.sub(r"<[^>]+>", "", err), show_alert=True)
    await q.answer(sc(f"✅ bid {amount} placed!"))


async def notify_sold(bot, a: Auction, p: dict, t: Team):
    """DM the player that he was sold (silently skipped if he never started the bot)."""
    if not p.get("uid"):
        return
    cap = (f"@{t.manager_username}" if t.manager_username else t.manager_name) or "—"
    try:
        await say(bot, p["uid"],
                  f"🎉 <b>YOU'VE BEEN SOLD!</b> 🔨\n{DIV}\n"
                  f"<blockquote>You are sold in <b>{nm(a.title)}</b> to <b>{nm(t.name)}</b>\n"
                  f"👑 Captain ➳ <b>{nm(cap)}</b></blockquote>")
    except Exception as e:
        log.info("sold DM to %s failed: %s", p.get("uid"), e)


async def close_lot(ctx: ContextTypes.DEFAULT_TYPE):
    chat_id = ctx.job.chat_id
    a = AUCTIONS.get(chat_id)
    if not a or not a.current or a.paused:
        return
    p, bidder, price = a.current, a.bidder, a.bid
    a.current = None  # late /bid commands are now rejected
    try:
        await ctx.bot.edit_message_reply_markup(chat_id, a.msg_id, reply_markup=None)  # buttons off
    except Exception:
        pass
    if bidder:
        t = a.teams[bidder]
        t.budget -= price
        t.squad.append((p, price))
        feed_add(a, "sold", f"{p['name']} SOLD to {t.name} for {price}", team=t.code, amt=price)
        await send_media(ctx.bot, chat_id, "sold",
            f"🎉 <b>SOLD!</b> 🔨\n{DIV}\n"
            f"<blockquote>{ROLE_EMOJI[p['role']]} PLAYER ➳ <b>{ment(p)}</b>"
            f"{'' if p['role'] == 'PL' else ' (<b>' + ROLE_PLAIN[p['role']] + '</b>)'}\n"
            f"🏆 TEAM ➳ <b>{nm(t.name)}</b>"
            + (f"\n🎯 BIDDER ➳ <b>{nm(a.bidder_by)}</b>" if a.bidder_by else "") +
            f"</blockquote>\n{DIV}\n"
            f"<blockquote>💰 FINAL PRICE ➳ <b>{price}</b> pts\n"
            f"🏦 PURSE LEFT ➳ <b>{t.budget}</b>\n"
            f"👥 SQUAD ➳ <b>{len(t.squad)}/{a.squad_size}</b></blockquote>")
        await notify_sold(ctx.bot, a, p, t)
    else:
        a.unsold.append(p)
        feed_add(a, "unsold", f"{p['name']} went UNSOLD")
        await send_media(ctx.bot, chat_id, "unsold",
            f"❌ <b>UNSOLD</b>\n{DIV}\n"
            f"<blockquote>{ROLE_EMOJI[p['role']]} PLAYER ➳ <b>{pname(p)}</b>\n"
            f"😔 <b>No team placed a bid.</b></blockquote>")
    save_auctions()  # the sale is in the database before anything else can happen
    ctx.job_queue.run_once(nominate, a.gap, chat_id=chat_id, name=f"next-{chat_id}")


# ======================================================================
#  LIVE CONTROLS: /addaucplayer  /skip  /resold  (host only, auction running)
# ======================================================================
def auction_players(a: Auction):
    """Every player the auction knows about: (state, player, team|None)."""
    for st in a.sets:
        for p in st["queue"]:
            yield "queued", p, None
    if a.current:
        yield "live", a.current, None
    for t in a.teams.values():
        for p, _price in t.squad:
            yield "sold", p, t
    for p in a.unsold:
        yield "unsold", p, None


def same_player(p: dict, username: str, uid) -> bool:
    if uid and p.get("uid") == uid:
        return True
    return bool(username) and (p.get("username") or "").lower() == username.lower()


def in_unsold_phase(a: Auction) -> bool:
    """All sets are over (waiting for /startunsold) or the unsold round is the set being auctioned."""
    return a.status == "running" and (a.sets_done or bool(
        a.sets and a.sets[-1].get("unsold") and a.set_idx >= len(a.sets) - 1))


def queue_at_end(a: Auction, p: dict):
    """Put a player at the very end of the auction (the last set's queue)."""
    last = a.sets[-1]
    last["queue"].append(p)
    last["total"] += 1


def live_target(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """(username, uid, full_name) from '@Username' or from the replied-to message, else None."""
    arg = next((x for x in (ctx.args or []) if not x.isdigit() or int(x) > 100000), "")
    bare = arg.lstrip("@")
    if bare.isdigit() and int(bare) > 100000:  # Telegram User ID, with or without @
        return "", int(bare), ""
    if arg:
        un = arg.lstrip("@").strip()
        return (un, None, "") if USER_RE.match(un) else None
    r = update.message.reply_to_message
    if r and r.from_user and not r.from_user.is_bot:
        u = r.from_user
        return (u.username or "", u.id, u.full_name)
    return None


async def live_host_auction(update: Update):
    """The running auction of this group, only for its host / the owner."""
    a = await group_auction(update)
    if not a:
        return None
    if not is_host(a, update.effective_user.id):
        await rep(update.message, "🚫 <b>Only the host can do that.</b>")
        return None
    if a.status != "running":
        await rep(update.message, "🚫 <b>This works only while the auction is running.</b>")
        return None
    return a


async def add_player_lobby(ctx, msg, chat_id: int, a: Auction, un: str, uid, full: str, base):
    """/addaucplayer before the auction starts: the player goes straight into the sets."""
    for r in a.players.values():
        if same_player(r, un, uid):
            return await rep(msg, f"🚫 <b>{pname(r)}</b> is already registered.")
    for s in a.custom_sets:
        for q in s["queue"]:
            if same_player(q, un, uid):
                return await rep(msg, f"🚫 <b>{pname(q)}</b> is already in <b>{s['name']}</b>.")
    seen = SEEN.get(chat_id, {}).get(un.lower()) if un else None
    uid = uid or (seen[0] if seen else None)
    name = (full or (seen[1] if seen else un) or "Player")[:40]
    p = {"uid": uid, "username": un, "name": name, "role": "PL", "base": base, "note": ""}
    if a.custom_sets and not a.reg_sets and not a.players:  # the host works with his own sets
        num = max(a.custom_groups) if a.custom_groups else 1
        g = a.custom_groups.setdefault(num, {"title": "", "players": []})
        g["players"].append(p)
        refresh_custom(a)
        where = next((s for s in a.custom_sets if s["num"] == num), None)
        spot = f"<b>{where['name']}</b> · spot <b>{where['total']}/{where['total']}</b>" if where else "a set"
    else:  # registered pool: same as a registration, sets are dealt automatically
        a.players[uid or ("u:" + un.lower() if un else "n:" + name.lower())] = p
        sync_reg_sets(a)
        sp = reg_spot(a, p)
        spot = f"<b>{sp[2]['name']}</b> · spot <b>{sp[1]}/{sp[2]['total']}</b>" if sp else "a set"
    save_auctions()
    await rep(msg, f"➕ <b>PLAYER ADDED</b>\n{DIV}\n"
                   f"<blockquote>{ROLE_EMOJI['PL']} Player ➳ <b>{pname(p)}</b>\n"
                   f"📦 Set ➳ {spot}"
                   + (f"\n💎 Base Price ➳ <b>{base}</b>" if base else "") + "</blockquote>")


async def addaucplayer(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/addaucplayer @Username [base] - before /startauction the player joins the sets; during the
    auction he is added at the END."""
    a = await group_auction(update)
    if not a:
        return
    if not is_host(a, update.effective_user.id):
        return await rep(update.message, "🚫 <b>Only the host can do that.</b>")
    if a.status == "finished":
        return await rep(update.message, "🚫 <b>The auction is over.</b>")
    msg, chat_id = update.message, update.effective_chat.id
    tgt = live_target(update, ctx)
    if not tgt:
        return await rep(msg, f"➕ <b>Usage:</b> {cmd('addaucplayer')} [@Username] [base]  "
                              "(or reply to the player's message)")
    un, uid, full = tgt
    base = next((int(x) for x in ctx.args if x.isdigit() and int(x) <= 100000), None)
    if uid and not full:
        try:
            u = (await ctx.bot.get_chat_member(chat_id, uid)).user
            un, full = u.username or "", u.full_name
        except Exception:
            pass
    if is_locked(a, un, uid):
        return await rep(msg, "🚫 That person is already a captain, vice-captain or retained player.")
    if base is not None and not 1 <= base <= a.budget:
        return await rep(msg, f"🚫 <b>Base price must be from 1 to {a.budget}.</b>")

    if a.status == "lobby":
        return await add_player_lobby(ctx, msg, chat_id, a, un, uid, full, base)

    p = None
    for state, q, team in auction_players(a):
        if not same_player(q, un, uid):
            continue
        if state in ("queued", "live"):
            return await rep(msg, f"🚫 <b>{pname(q)}</b> is already in the auction "
                                  f"({'up for bidding now' if state == 'live' else 'still to come'}).")
        if state == "sold":
            return await rep(msg, f"🚫 <b>{pname(q)}</b> is already sold to <b>{nm(team.name)}</b>. "
                                  f"Use {cmd('resold')} to take the player back.")
        a.unsold.remove(q)  # unsold earlier: goes back into the auction
        p = q
        break
    if p is None:
        reg = next((r for r in a.players.values() if same_player(r, un, uid)), None)
        seen = SEEN.get(chat_id, {}).get(un.lower()) if un else None
        if reg:
            p = {"uid": reg.get("uid"), "username": reg.get("username", ""), "name": reg["name"],
                 "role": norm_role(reg), "note": ""}
        else:
            p = {"uid": uid or (seen[0] if seen else None), "username": un,
                 "name": full or (seen[1] if seen else un) or "Player", "role": "PL", "note": ""}
        p["id"] = 1 + max([q.get("id", 0) for _s, q, _t in auction_players(a)] + [0])
    p["base"] = base or p.get("base") or a.default_base
    if a.sets_done:  # no normal set is left to join: he waits in the unsold list for /startunsold
        a.unsold.append(p)
        where = f"📍 <b>All sets are over</b> — added to the unsold list for the {cmd('startunsold')} round."
    else:  # normal behaviour: the end of the last set (or of the unsold round if that is running)
        queue_at_end(a, p)
        where = "📍 <b>Comes up at the end of the auction.</b>"
    await rep(msg, f"➕ <b>PLAYER ADDED</b>\n{DIV}\n"
                   f"<blockquote>{ROLE_EMOJI[p['role']]} Player ➳ <b>{pname(p)}</b>\n"
                   f"Base Price ➳ <b>{p['base']}</b></blockquote>\n" + where)
    save_auctions()


# ======================================================================
#  MANUAL REGISTRATION: /addplayerreg  /deregister  (host or sudo users, registration open)
# ======================================================================
async def reg_staff_auction(update: Update):
    """The auction of this group, only for its host / the owner / any sudo user, with registration open."""
    a = await group_auction(update)
    if not a:
        return None
    uid = update.effective_user.id
    if not (is_host(a, uid) or is_sudo(uid)):
        await rep(update.message, "🚫 Only the <b>host</b> or a <b>sudo user</b> can do that.")
        return None
    if a.status != "lobby":
        await rep(update.message, "🚫 The auction has already started.")
        return None
    if not a.reg_open:
        await rep(update.message, f"🔒 Registration isn't open. Use {cmd('openreg')} to open it first.")
        return None
    return a


def bulk_targets(msg, args) -> list:
    """[(username, uid, name)] from a list typed after the command, or in the replied-to message."""
    r = msg.reply_to_message
    text = " ".join(args or []) or ((r.text or r.caption or "") if r else "")
    found = []
    if r and not args:  # tagged people who have no @username
        for e in (r.entities or r.caption_entities or []):
            if e.type == "text_mention" and e.user and not e.user.is_bot:
                found.append((e.user.username or "", e.user.id, e.user.full_name))
    for line in text.splitlines():
        start = 0
        for m in re.finditer(r"(?<![\w@])(?:@([A-Za-z0-9_]{4,32})|@?(\d{6,15}))(?![\w@])", line):
            if m.group(1) and not m.group(1).isdigit():
                found.append((m.group(1), None, ""))
            else:  # "Sag 8198171224": the words before the ID are the name
                name = line[start:m.start()].strip(" -:,.|()")
                found.append(("", int(m.group(1) or m.group(2)), name))
            start = m.end()
    out, seen = [], set()
    for un, uid, name in found:
        key = un.lower() or uid
        if key not in seen:
            seen.add(key)
            out.append((un, uid, name))
    return out


def needs_name(r: dict) -> bool:
    name = str(r.get("name") or "")
    return bool(r.get("uid")) and (name in ("", "Player") or name == str(r["uid"]) or name == f"ID {r['uid']}")


def pool_records(a: "Auction"):
    yield from a.players.values()
    for g in a.custom_groups.values():
        yield from g["players"]


def stored_name(uid: int) -> str:
    """A name the bot already has: from career stats or from messages it has seen."""
    try:
        name = (STATS_LOOKUP(uid) or {}).get("name") if STATS_LOOKUP else ""
    except Exception:
        name = ""
    if name and str(name) != str(uid):
        return str(name)
    return next((v[1] for chat in SEEN.values() for v in chat.values() if v[0] == uid and v[1]), "")


async def fetch_person(bot, chat_id: int, uid: int):
    """(username, full_name) for a Telegram id, or ('', '') if Telegram won't tell the bot."""
    try:
        u = (await bot.get_chat_member(chat_id, uid)).user
        return u.username or "", u.full_name or ""
    except Exception:
        pass
    try:
        c = await bot.get_chat(uid)  # works if they have messaged the bot before
        return c.username or "", c.full_name or ""
    except Exception as e:
        log.info("no name for %s: %s", uid, e)
        return "", stored_name(uid)


async def fill_names(bot, chat_id: int, a: Auction):
    """Give real names to players added by ID whose name is still the number or 'Player'."""
    changed = False
    for r in list(pool_records(a)):
        if needs_name(r) or (r.get("uid") and not r.get("username")):
            un, full = await fetch_person(bot, chat_id, r["uid"])
            if full and needs_name(r):
                r["name"], changed = full[:40], True
            if un and un != r.get("username"):
                r["username"], changed = un, True
    if changed:
        sync_reg_sets(a)
        save_auctions(force=True)


def pool_label(p: dict) -> str:
    """The player's name in blue, opening their profile when tapped."""
    name, un, uid = str(p.get("name") or ""), p.get("username") or "", p.get("uid")
    real = name and name != "Player" and name.lower() != un.lower() and name not in (str(uid), f"ID {uid}")
    label = nm(name) if real else nm("@" + un if un else f"ID {uid}" if uid else name)
    # a username link opens for everyone; an ID link depends on that person's privacy settings
    url = f"https://t.me/{un}" if un else f"tg://user?id={uid}" if uid else ""
    return f'<a href="{url}">{label}</a>' if url else label


async def add_reg_bulk(ctx, msg, chat_id: int, a: Auction, targets: list):
    added, skipped, logs, renamed = [], [], [], []
    for un, uid, full in targets:
        old = next((r for r in pool_records(a) if uid and r.get("uid") == uid), None)
        if old and full:  # already in: just set the name
            old["name"] = full[:40]
            renamed.append(full)
            continue
        known = SEEN.get(chat_id, {}).get(un.lower()) if un else None
        if known:
            uid, full = uid or known[0], full or known[1]
        if uid and not un:  # added by ID: ask Telegram for the real name
            found_un, found_name = await fetch_person(ctx.bot, chat_id, uid)
            un, full = found_un, full or found_name  # a name typed by the host wins
        label = "@" + un if un else (full or str(uid))
        if (uid and uid in a.players) or any(same_player(r, un, uid) for r in a.players.values()):
            skipped.append(label)
            continue
        name = (full or un or str(uid))[:40]
        a.players[uid or "u:" + un.lower()] = {"uid": uid, "username": un, "name": name,
                                                "role": "PL", "base": None, "note": ""}
        added.append(label)
        logs.append((uid, {"username": un, "name": name}))
    if added or renamed:
        sync_reg_sets(a)
        save_auctions(force=True)
    lines = [f"✅ <b>BULK REGISTRATION</b>\n{DIV}", f"➕ Added: <b>{len(added)}</b>"]
    lines += [f"{n}. {nm(x)}" for n, x in enumerate(added, 1)]
    if renamed:
        lines.append(f"\n✏️ Name set: <b>{len(renamed)}</b>")
        lines += [f"• {nm(x)}" for x in renamed]
    if skipped:
        lines.append(f"\n⏭ Already registered: <b>{len(skipped)}</b>")
        lines += [f"• {nm(x)}" for x in skipped]
    lines.append(f"\n👥 Total ➳ <b>{len(a.players)}</b>")
    await send_long(ctx.bot, chat_id, "\n".join(lines))
    if added or renamed:
        await update_lobby(ctx.bot, chat_id)

    async def send_logs():  # spaced out so Telegram doesn't rate-limit the bot
        for uid, r in logs:
            try:
                await send_reg_log(ctx.bot, a, type("U", (), {"id": uid or "unknown"})(), r, False)
            except Exception as e:
                log.info("registration log failed: %s", e)
            await asyncio.sleep(3)

    ctx.application.create_task(send_logs())


async def addplayerreg(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/addplayerreg [@Username] (or reply to the player's message) - register a player by hand."""
    a = await reg_staff_auction(update)
    if not a:
        return
    msg, chat_id = update.message, update.effective_chat.id
    targets = bulk_targets(msg, ctx.args)
    named = bool(ctx.args) and len(targets) == 1 and bool(targets[0][1] and targets[0][2])  # "Name 123456"
    if len(targets) > 1 or named:  # a list (typed or replied to): register everyone at once
        return await add_reg_bulk(ctx, msg, chat_id, a, targets)
    tgt = live_target(update, ctx)
    if not tgt:
        return await rep(msg, f"➕ <b>Usage:</b> {cmd('addplayerreg')} [@Username]  "
                              "(or reply to the player's message)\n"
                              f"🗑 Remove: {cmd('deregister')} [@Username]")
    un, uid, full = tgt
    if not uid:  # use what we know from this group; if nothing, register by @username anyway
        seen = SEEN.get(chat_id, {}).get(un.lower())
        if seen:
            uid, full = seen
    if uid and not full:
        found_un, full = await fetch_person(ctx.bot, chat_id, uid)
        un = un or found_un
    if (uid and uid in a.players) or any(same_player(r, un, uid) for r in a.players.values()):
        return await rep(msg, f"🚫 {nm('@' + un) if un else nm(full)} is already registered.")
    r = {"username": un, "name": (full or un or str(uid))[:40]}
    # no Telegram id known (never seen in this group): still registered, keyed by @username
    a.players[uid or "u:" + un.lower()] = {"uid": uid, "username": r["username"], "name": r["name"],
                                            "role": "PL", "base": None, "note": ""}
    sync_reg_sets(a)
    save_auctions()
    await rep(msg, "✅ <b>PLAYER REGISTERED</b>\n"
                   f"{DIV}\n<blockquote>🧢 Name ➳ <b>{nm(r['name'])}</b>\n"
                   f"👤 Username ➳ <b>{nm('@' + un) if un else '—'}</b>\n"
                   f"👥 Total ➳ <b>{len(a.players)}</b></blockquote>")
    try:  # same registration log as a normal sign-up
        await send_reg_log(ctx.bot, a, type("U", (), {"id": uid or "unknown"})(), r, False)
    except Exception:
        pass


async def deregister(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/deregister [@Username] (or reply to the player's message) - remove a registered player."""
    a = await reg_staff_auction(update)
    if not a:
        return
    tgt = live_target(update, ctx)
    if not tgt:
        return await rep(update.message, f"🗑 <b>Usage:</b> {cmd('deregister')} [@Username]  "
                                         "(or reply to the player's message)")
    un, uid, full = tgt
    key = next((k for k, r in a.players.items() if same_player(r, un, uid)), None)
    if key is None:
        return await rep(update.message, f"🤷 {nm('@' + un) if un else nm(full)} isn't registered.")
    r = a.players.pop(key)
    sync_reg_sets(a)
    save_auctions()
    await rep(update.message, "🗑 <b>PLAYER REMOVED</b>\n"
                              f"{DIV}\n<blockquote>🧢 <b>{nm(r['name'])}</b>"
                              + (f" ({nm('@' + r['username'])})" if r.get("username") else "")
                              + f"\n👥 Total ➳ <b>{len(a.players)}</b></blockquote>")


_LIST_LINE = re.compile(r"^\s*\d+\s*[.)]\s+(.+?)\s*$")
_LIST_USER = re.compile(r"\s*\(@([A-Za-z0-9_]{3,})\)\s*$")


async def resetregistration(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/resetregistration (reply to an old REGISTERED PLAYERS list) - put those players back.
    Run it again on the next part of the list to add the rest: players are only ever added,
    nobody is registered twice."""
    a = await reg_staff_auction(update)
    if not a:
        return
    msg, chat_id = update.message, update.effective_chat.id
    src = msg.reply_to_message
    text = (src.text or src.caption or "") if src else ""
    if not text:
        return await rep(msg, f"♻️ <b>Usage:</b> reply to an old <b>Registered Players</b> list with "
                              f"{cmd('resetregistration')}.\nIf the list came in several messages, reply "
                              "to each one in turn, the players are added on top of the ones already in.")
    seen_un = {(r.get("username") or "").lower() for r in a.players.values() if r.get("username")}
    seen_nm = {(r.get("name") or "").strip().lower() for r in a.players.values() if not r.get("username")}
    added = dup = 0
    for line in text.splitlines():
        m = _LIST_LINE.match(line)
        if not m:
            continue
        body = m.group(1)
        u = _LIST_USER.search(body)
        un = u.group(1) if u else ""
        name = (body[:u.start()] if u else body).strip() or un or "Player"
        if un:
            if un.lower() in seen_un:
                dup += 1
                continue
            seen = SEEN.get(chat_id, {}).get(un.lower())
            uid = seen[0] if seen else None
            if uid and uid in a.players:
                dup += 1
                continue
            a.players[uid or "u:" + un.lower()] = {"uid": uid, "username": un, "name": name[:40],
                                                   "role": "PL", "base": None, "note": ""}
            seen_un.add(un.lower())
        else:  # no @username in the list: keep him by name
            if name.lower() in seen_nm:
                dup += 1
                continue
            a.players["n:" + name.lower()] = {"uid": None, "username": "", "name": name[:40],
                                              "role": "PL", "base": None, "note": ""}
            seen_nm.add(name.lower())
        added += 1
    if not added and not dup:
        return await rep(msg, "🤷 I couldn't find any players in that message.\n"
                              "Reply to the list that has lines like <code>1. Name (@username)</code>.")
    sync_reg_sets(a)
    save_auctions()
    await rep(msg, "♻️ <b>REGISTRATION RESTORED</b>\n"
                   f"{DIV}\n<blockquote>✅ Added ➳ <b>{added}</b>\n"
                   f"⏭ Already registered ➳ <b>{dup}</b>\n"
                   f"👥 Total ➳ <b>{len(a.players)}</b></blockquote>\n"
                   f"Got more of the list? Reply to the next part with {cmd('resetregistration')}.")


async def skip_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/skip - drop the player who is up for bidding (no sale, goes to the unsold list)."""
    a = await live_host_auction(update)
    if not a:
        return
    chat_id = update.effective_chat.id
    if not a.current:
        return await rep(update.message, "⌛ <b>No player is up for bidding right now.</b>")
    p, had_bid = a.current, bool(a.bidder)
    a.current = None  # late /bid commands are rejected from here on
    cancel_jobs(ctx, f"lot-{chat_id}")
    a.unsold.append(p)
    await rep(update.message,
              f"⏭ <b>SKIPPED</b>\n{DIV}\n"
              f"<blockquote>{ROLE_EMOJI[p['role']]} Player ➳ <b>{pname(p)}</b>"
              + ("\n🚫 <b>The bid was discarded.</b>" if had_bid else "") + "</blockquote>\n"
              f"📋 <b>Moved to the unsold list</b> · add the player back with {cmd('addaucplayer')}")
    ctx.job_queue.run_once(nominate, a.gap, chat_id=chat_id, name=f"next-{chat_id}")


async def resold(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/resold @Username - take a sold player off his team, refund the price, auction him again."""
    a = await live_host_auction(update)
    if not a:
        return
    tgt = live_target(update, ctx)
    if not tgt:
        return await rep(update.message, f"♻️ <b>Usage:</b> {cmd('resold')} [@Username]  "
                                         "(or reply to the player's message)")
    un, uid, _full = tgt
    for t in a.teams.values():
        for i, (p, price) in enumerate(t.squad):
            if same_player(p, un, uid):
                t.squad.pop(i)
                t.budget += price
                queue_at_end(a, p)
                return await rep(update.message,
                    f"♻️ <b>RESOLD</b>\n{DIV}\n"
                    f"<blockquote>{ROLE_EMOJI[p['role']]} Player ➳ <b>{pname(p)}</b>\n"
                    f"🏆 Removed from ➳ <b>{nm(t.name)}</b></blockquote>\n"
                    f"<blockquote>💰 Refunded ➳ <b>{price}</b> pts\n"
                    f"🏦 Purse now ➳ <b>{t.budget}</b></blockquote>\n"
                    "📍 <b>Back in the auction, at the end.</b>")
    await rep(update.message, "🤷 <b>That player isn't in any team's squad.</b>")


async def removeauc(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/removeauc [Team_Code] [Player_Number] - take a bought player off a team (number as shown in /team)
    and refund the price. Only the team changes: the queue, unsold list, current lot and timers are untouched."""
    a = await live_host_auction(update)
    if not a:
        return
    usage = (f"🗑 <b>REMOVE PLAYER</b>\n{cmd('removeauc')} [Team_Code] [Player_Number]\n"
             f"Example: {cmd('removeauc')} ST 2\n<i>See the numbers with {cmd('team')} [Team_Code]</i>")
    args = ctx.args or []
    if len(args) < 2 or not args[-1].isdigit():
        return await rep(update.message, usage)
    t = resolve_team(a, " ".join(args[:-1]))
    if not t:
        return await rep(update.message, f"🚫 No team called <b>{nm(' '.join(args[:-1]))}</b>. See {cmd('teams')}.")
    n = int(args[-1])
    if not 1 <= n <= len(t.squad):
        return await rep(update.message,
                         f"🚫 <b>{nm(t.name)}</b> has {len(t.squad)} player(s). "
                         f"Pick a number from 1 to {len(t.squad)}." if t.squad
                         else f"📭 <b>{nm(t.name)}</b> has no players yet.")
    p, price = t.squad.pop(n - 1)
    t.budget += price
    save_auctions(force=True)
    await rep(update.message,
        f"🗑 <b>PLAYER REMOVED</b>\n{DIV}\n"
        f"<blockquote>{ROLE_EMOJI[p['role']]} Player ➳ <b>{pname(p)}</b>\n"
        f"🏆 Removed from ➳ <b>{nm(t.name)}</b></blockquote>\n"
        f"<blockquote>💰 Refunded ➳ <b>{price}</b> pts\n"
        f"🏦 Purse now ➳ <b>{t.budget}</b>\n"
        f"👥 Squad ➳ <b>{len(t.squad)}/{a.squad_size}</b></blockquote>\n"
        "▶️ <b>The running auction is not affected.</b>")


async def addauction(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/addauction [Team_Code] [Username] [Price] - put a player straight into a team's squad during the
    auction (price optional, default 0 = free; it is taken from the team's purse). Only the team changes:
    the queue, current lot and timers are untouched."""
    a = await live_host_auction(update)
    if not a:
        return
    usage = (f"➕ <b>ADD PLAYER TO TEAM</b>\n{cmd('addauction')} [Team_Code] [Username] [Price]\n"
             f"Example: {cmd('addauction')} ST @raj_k   (free)\n"
             f"Example: {cmd('addauction')} ST @raj_k 5   (costs 5 pts)")
    args = ctx.args or []
    if len(args) < 2 or not USER_RE.match(args[1].lstrip("@")):
        return await rep(update.message, usage)
    t = resolve_team(a, args[0])
    if not t:
        return await rep(update.message, f"🚫 No team called <b>{nm(args[0])}</b>. See {cmd('teams')}.")
    un = args[1].lstrip("@").strip()
    price = 0
    if len(args) > 2:
        if not args[2].isdigit():
            return await rep(update.message, usage)
        price = int(args[2])
    if len(t.squad) >= a.squad_size:
        return await rep(update.message, f"🚫 <b>{nm(t.name)}</b> squad is already full "
                                         f"(<b>{len(t.squad)}/{a.squad_size}</b>).")
    if price > t.budget:
        return await rep(update.message, f"🚫 <b>{nm(t.name)}</b> has only <b>{t.budget}</b> pts left.")
    # never break the live auction: the team must still be able to pay for a lot it is leading on,
    # and keep enough points / slots to finish its squad
    left_after = t.budget - price
    need_after = max((a.min_players or a.squad_size) - (len(t.squad) + 1), 0) * MIN_BASE
    if left_after < need_after:
        return await rep(update.message,
            f"🚫 <b>{nm(t.name)}</b> would not have enough points left to finish its squad "
            f"(needs at least <b>{need_after}</b>, would have <b>{left_after}</b>).")
    if a.current and a.bidder == tkey(t.name) and (left_after < a.bid or len(t.squad) + 1 >= a.squad_size):
        return await rep(update.message,
            f"⏳ <b>{nm(t.name)}</b> holds the top bid on the player up now. "
            f"Add after this lot closes so the live auction isn't affected.")
    p = None
    for state, q, team in auction_players(a):
        if not same_player(q, un, None):
            continue
        if state in ("queued", "live"):
            return await rep(update.message,
                f"🚫 <b>{pname(q)}</b> is still in the auction "
                f"({'up for bidding now' if state == 'live' else 'still to come'}). "
                f"Let him be sold, or remove him first.")
        if state == "sold":
            return await rep(update.message, f"🚫 <b>{pname(q)}</b> is already in <b>{nm(team.name)}</b>. "
                                             f"Use {cmd('removeauc')} first.")
        a.unsold.remove(q)  # was unsold: he joins the team now
        p = q
        break
    if p is None:
        chat_id = update.effective_chat.id
        reg = next((r for r in a.players.values() if same_player(r, un, None)), None)
        seen = SEEN.get(chat_id, {}).get(un.lower())
        if reg:
            p = {"uid": reg.get("uid"), "username": reg.get("username", ""), "name": reg["name"],
                 "role": norm_role(reg), "note": ""}
        else:
            p = {"uid": seen[0] if seen else None, "username": un,
                 "name": (seen[1] if seen else un) or "Player", "role": "PL", "note": ""}
        p["id"] = 1 + max([q.get("id", 0) for _s, q, _t in auction_players(a)] + [0])
        p["base"] = a.default_base
    t.budget -= price
    t.squad.append((p, price))
    save_auctions(force=True)
    await rep(update.message,
        f"➕ <b>PLAYER ADDED TO TEAM</b>\n{DIV}\n"
        f"<blockquote>{ROLE_EMOJI[p['role']]} Player ➳ <b>{pname(p)}</b>\n"
        f"🏆 Team ➳ <b>{nm(t.name)}</b></blockquote>\n"
        f"<blockquote>💰 Price ➳ <b>{price}</b> pts\n"
        f"🏦 Purse now ➳ <b>{t.budget}</b>\n"
        f"👥 Squad ➳ <b>{len(t.squad)}/{a.squad_size}</b> (#{len(t.squad)})</blockquote>\n"
        "▶️ <b>The running auction is not affected.</b>")
    await notify_sold(ctx.bot, a, p, t)


async def removeplayer(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/removeplayer [@Username] (or reply to his message) - take a player who has NOT been sold out of the
    running auction: a later set or the unsold list. The live lot, timers and teams are untouched."""
    chat = update.effective_chat
    a0 = AUCTIONS.get(chat.id)
    if a0 and a0.status == "lobby" and is_host(a0, update.effective_user.id):
        return await rep(update.message, f"ℹ️ The auction hasn't started: use {cmd('deregister')} [@Username] "
                                         f"(or {cmd('delaucset')} [Set_Number]).")
    a = await live_host_auction(update)
    if not a:
        return
    tgt = live_target(update, ctx)
    if not tgt:
        return await rep(update.message, f"🗑 <b>Usage:</b> {cmd('removeplayer')} [@Username]  "
                                         "(or reply to the player's message)")
    un, uid, full = tgt
    for st in a.sets:
        for q in st["queue"]:
            if same_player(q, un, uid):
                st["queue"].remove(q)
                st["total"] = max(st["total"] - 1, 0)
                where = f"📍 Removed from <b>{nm(st['name'])}</b> (not yet auctioned)."
                break
        else:
            continue
        break
    else:
        q = next((x for x in a.unsold if same_player(x, un, uid)), None)
        if q is not None:
            a.unsold.remove(q)
            where = "📍 Removed from the <b>unsold list</b>."
        else:
            if a.current and same_player(a.current, un, uid):
                return await rep(update.message, f"🚫 <b>{pname(a.current)}</b> is up for bidding right now. "
                                                 f"Use {cmd('skip')} after the lot, or wait for it to close.")
            for t in a.teams.values():
                if any(same_player(x, un, uid) for x, _pr in t.squad):
                    return await rep(update.message, f"🚫 He is already sold to <b>{nm(t.name)}</b>. "
                                                     f"Use {cmd('removeauc')} [Team_Code] [Player_Number].")
            return await rep(update.message, f"🤷 {nm('@' + un) if un else nm(full)} isn't in this auction.")
    save_auctions(force=True)
    await rep(update.message,
        f"🗑 <b>PLAYER REMOVED</b>\n{DIV}\n<blockquote>{ROLE_EMOJI[q['role']]} Player ➳ <b>{pname(q)}</b>\n"
        f"{where}</blockquote>\n▶️ <b>The running auction is not affected.</b>")


async def pauseauction(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/pauseauction - freeze bidding and all timers (host only). /resumeauction continues."""
    a = await live_host_auction(update)
    if not a:
        return
    chat_id = update.effective_chat.id
    if a.paused:
        return await rep(update.message, f"⏸ <b>Already paused.</b> Use {cmd('resumeauction')} to continue.")
    a.paused = True
    cancel_jobs(ctx, f"lot-{chat_id}")   # lot timer + going once/twice/thrice calls
    cancel_jobs(ctx, f"next-{chat_id}")  # the next player being called
    save_auctions(force=True)
    await rep(update.message,
              f"⏸ <b>AUCTION PAUSED</b>\n{DIV}\n"
              "<blockquote>"
              + (f"{ROLE_EMOJI[a.current['role']]} On the block ➳ <b>{pname(a.current)}</b>\n"
                 + (f"💰 Top bid ➳ <b>{a.bid}</b> · 👑 <b>{nm(a.teams[a.bidder].name)}</b>\n" if a.bidder
                    else "💰 No bids yet\n") if a.current else "")
              + "🚫 Bidding and timers are frozen.</blockquote>\n"
              f"▶️ {cmd('resumeauction')} to continue.")


async def resumeauction(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/resumeauction - continue a paused auction (the open lot gets a fresh full timer)."""
    a = await live_host_auction(update)
    if not a:
        return
    chat_id = update.effective_chat.id
    if not a.paused:
        return await rep(update.message, "▶️ <b>The auction isn't paused.</b>")
    a.paused = False
    cancel_jobs(ctx, f"next-{chat_id}")  # never two "next player" jobs at once
    if a.current:
        a.bid_at = time.time()
        arm_lot(ctx, chat_id, a)
    else:
        ctx.job_queue.run_once(nominate, a.gap, chat_id=chat_id, name=f"next-{chat_id}")
    save_auctions(force=True)
    await rep(update.message,
              f"▶️ <b>AUCTION RESUMED</b>\n{DIV}\n<blockquote>"
              + (f"{ROLE_EMOJI[a.current['role']]} <b>{pname(a.current)}</b> is back on the block"
                 f" · ⏱ timer reset to <b>{a.bid_timer}s</b>" if a.current
                 else "⏭ The next player will be called shortly.") + "</blockquote>")


# ======================================================================
#  SAVED SQUADS: every finished auction keeps its squads under the tournament name
# ======================================================================
SQUADS_FILE = DATA / "auction_squads.json"


def _load_squads() -> dict:
    d = _db().load_json("auction_squads", {})
    return d if isinstance(d, dict) else {}


SQUADS: dict = _load_squads()  # tournament id -> {"title", "chat_id", "saved", "teams": [...]}


def _make_tour_code(title: str, taken: set) -> str:
    """Tour code from the title: Matrix Champions League -> MCL (one word -> first 3 letters).
    A code that is already used gets a number: MCL2, MCL3 ..."""
    words = re.findall(r"[A-Za-z0-9]+", title or "")
    base = "".join(w[0] for w in words).upper() if len(words) > 1 else (words[0][:3].upper() if words else "TOUR")
    code, n = base, 2
    while code in taken:
        code, n = f"{base}{n}", n + 1
    return code


def _ensure_tour_codes() -> bool:
    """Give every saved tournament a tour code (also the ones saved before codes existed)."""
    changed = False
    taken = {v.get("code") for v in SQUADS.values() if v.get("code")}
    for v in SQUADS.values():
        if not v.get("code"):
            v["code"] = _make_tour_code(v.get("title", ""), taken)
            taken.add(v["code"])
            changed = True
    return changed


if _ensure_tour_codes():
    try:
        _db().save_json("auction_squads", SQUADS)
    except Exception as _e:
        log.warning("could not save the tour codes: %s", _e)


def save_squads(chat_id: int, a: Auction) -> bool:
    """Store the final squads of `a` under its tournament name (same group + name = replaced)."""
    try:
        tid = next((k for k, v in SQUADS.items()
                    if v.get("chat_id") == chat_id and v.get("title", "").lower() == a.title.lower()), None)
        tid = tid or "".join(random.choices(string.ascii_uppercase + string.digits, k=6))
        old_trade = (SQUADS.get(tid) or {}).get("trade")
        old_size = (SQUADS.get(tid) or {}).get("size")
        code = (SQUADS.get(tid) or {}).get("code") or _make_tour_code(
            a.title, {v.get("code") for k, v in SQUADS.items() if k != tid})
        SQUADS[tid] = {
            "title": a.title, "code": code, "chat_id": chat_id, "saved": time.strftime("%d %b %Y"),
            "teams": [{"name": t.name, "code": t.code, "logo": t.logo,
                       "captain": t.manager_username, "vc": t.vc_username,
                       "captain_name": t.manager_name, "vc_name": t.vc_name,
                       "captain_id": t.manager_id, "vc_id": t.vc_id,
                       "left": t.budget, "purse": a.budget, "max": a.squad_size,
                       "players": [{"name": p["name"], "username": p.get("username", ""),
                                    "uid": p.get("uid"), "price": price} for p, price in t.squad]}
                      for t in a.teams.values()]}
        if old_trade:
            SQUADS[tid]["trade"] = old_trade
        if old_size:
            SQUADS[tid]["size"] = old_size
        _db().save_json("auction_squads", SQUADS)
        return True
    except Exception as e:  # never break the auction because of this
        log.warning("could not save squads: %s", e)
        return False


def _visible(chat) -> dict:
    """Saved squads are global: every chat (any group or DM) sees the squads of every tournament."""
    return dict(SQUADS)


def _close_row(extra=None):
    return [Btn("✖ " + sc("close"), callback_data="sq:X" + (f":{extra}" if extra else ""))]


def squads_home(chat):
    tours = _visible(chat)
    if not tours:
        return "📭 No saved squads yet. They appear here after an auction ends.", None
    n = sum(len(v["teams"]) for v in tours.values())
    rows = [[Btn(f"🏆 {v['title']} [{v.get('code', '')}] ({len(v['teams'])})", callback_data=f"sq:T:{k}")]
            for k, v in tours.items()]
    rows.append(_close_row())
    return (f"📚 <b>SAVED SQUADS</b>\n{len(tours)} tournament(s) · {n} squads\n"
            "Pick a tournament to see its teams."), Markup(rows)


def squads_teams(tid: str):
    v = SQUADS.get(tid)
    if not v:
        return None, None
    rows = [[Btn(f"🏟 {t['name']} ({len(t['players'])})", callback_data=f"sq:M:{tid}:{i}")]
            for i, t in enumerate(v["teams"])]
    rows.append([Btn("⬅ " + sc("tournaments"), callback_data="sq:L"), *_close_row()])
    return (f"🏆 <b>{nm(v['title'])}</b> ({nm(v.get('code', ''))})\n📅 Saved: {v['saved']} · 🏟 Teams: <b>{len(v['teams'])}</b>\n"
            "Pick a team to see its squad."), Markup(rows)


def _who(un: str, name: str) -> str:
    """How a person is shown in a squad: his @username, or his name when he has no username."""
    return "@" + un if un else (name or "—")


def _squad_entries(t: dict) -> list:
    """Numbered squad of a saved team: #1 = Captain, #2 = Vice-Captain (when set), then the players.
    Returns [(kind, shown, index into t['players'] or None)] - kind is 'cap', 'vc' or 'p'.
    Everyone is shown by @username, or by name when he has no username."""
    cap, vc = (t.get("captain") or "").lower(), (t.get("vc") or "").lower()
    cap_name, vc_name = t.get("captain_name") or "", t.get("vc_name") or ""
    has_cap, has_vc = bool(cap or cap_name), bool(vc or vc_name)
    out = []
    if has_cap:
        out.append(("cap", _who(t.get("captain") or "", cap_name), None))
    if has_vc:
        out.append(("vc", _who(t.get("vc") or "", vc_name), None))
    for i, p in enumerate(t["players"]):
        un, pn = (p.get("username") or "").lower(), (p.get("name") or "").lower()
        is_cap = has_cap and ((cap and un == cap) or (not cap and not un and pn and pn == cap_name.lower()))
        is_vc = has_vc and ((vc and un == vc) or (not vc and not un and pn and pn == vc_name.lower()))
        if is_cap or is_vc:
            continue  # already shown as Captain / Vice-Captain
        out.append(("p", _who(p.get("username") or "", p.get("name") or ""), i))
    return out


def _squad_count(t: dict) -> int:
    """People in a saved squad, Captain and Vice-Captain included."""
    return len(_squad_entries(t))


def _squad_limit(v: dict, t: dict) -> int:
    """Squad size of a saved team, Captain and Vice-Captain included: /squadsize, else the auction's
    maximum players + the Captain and Vice-Captain."""
    if v.get("size"):
        return int(v["size"])
    return t["max"] + sum(1 for k, _s, _i in _squad_entries(t) if k in ("cap", "vc"))


def squads_team(tid: str, i: int, extra=None):
    """One team's saved squad in the 'SQUAD - Name (CODE)' style. Returns (text, keyboard, logo file_id).
    `extra` = message id of the logo photo when the list had to go in a separate message."""
    v = SQUADS.get(tid)
    if not v or not 0 <= i < len(v["teams"]):
        return None, None, ""
    t = v["teams"][i]
    ents = _squad_entries(t)
    cap_show = next((x[1] for x in ents if x[0] == "cap"), "")
    vc_show = next((x[1] for x in ents if x[0] == "vc"), "")
    rows = []
    for n, (kind, pname_, _idx) in enumerate(_squad_entries(t), 1):
        mark = " 🧢" if kind == "cap" else " 🎖" if kind == "vc" else ""
        rows.append(f"   {n:02d}. {nm(pname_)}{mark}")
    label = f"{nm(t['name'])} ({nm(t['code'])})" if t.get("code") else nm(t["name"])
    lead = (f"🧢 Captain: <b>{nm(cap_show)}</b>\n" if cap_show else "") + \
           (f"🎖 Vice-Captain: <b>{nm(vc_show)}</b>\n" if vc_show else "")
    text = (f"🪪 <b>SQUAD - {label}</b>\n🏆 Tour: <b>{nm(v['title'])}</b> ({nm(v.get('code', ''))})\n\n"
            + (lead + "\n" if lead else "")
            + f"👥 Squad: <b>{_squad_count(t)}/{_squad_limit(v, t)}</b>\n"
            + ("\n".join(rows) or "   <i>no players</i>"))
    kb = Markup([[Btn("⬅ " + sc("tour squads"), callback_data=f"sq:T:{tid}" + (f":{extra}" if extra else "")),
                  *_close_row(extra)]])
    return text, kb, ""  # the auction shows no team logos


async def send_squad(bot, chat_id: int, tid: str, i: int):
    """Send a team's saved squad: the team logo with the squad as its caption (plain text if no logo)."""
    text, kb, logo = squads_team(tid, i)
    if not text:
        return await bot.send_message(chat_id, fancy("🤷 That squad isn't saved any more."),
                                      parse_mode=ParseMode.HTML, reply_markup=Markup([_close_row()]))
    cap = fancy(text)
    if logo:
        try:
            if len(re.sub(r"<[^>]*>", "", cap)) <= 1000:  # Telegram caption limit is 1024
                return await bot.send_photo(chat_id, logo, caption=cap, parse_mode=ParseMode.HTML,
                                            reply_markup=kb)
            pm = await bot.send_photo(chat_id, logo, caption=cap.split("\n\n")[0], parse_mode=ParseMode.HTML)
            text, kb, _ = squads_team(tid, i, extra=pm.message_id)  # long list: photo + list message
            return await bot.send_message(chat_id, fancy(text), parse_mode=ParseMode.HTML, reply_markup=kb)
        except Exception as e:
            log.warning("could not send the team logo (%s), sending text only", e)
    await bot.send_message(chat_id, cap, parse_mode=ParseMode.HTML, reply_markup=kb)


def _team_matches(t: dict, q: str) -> bool:
    words = re.findall(r"[A-Za-z0-9]+", t["name"])
    code = (t.get("code") or "".join(w[0] for w in words)).upper()
    return tkey(t["name"]) == tkey(q) or code == q.strip().upper()


async def _del(bot, chat_id, mid):
    try:
        await bot.delete_message(chat_id, int(mid))
    except Exception:
        pass


async def squads_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    parts = q.data.split(":")
    await q.answer()
    bot, chat_id, act = ctx.bot, q.message.chat_id, parts[1]
    if act == "X":
        if len(parts) > 2:
            await _del(bot, chat_id, parts[2])
        return await _del(bot, chat_id, q.message.message_id)
    if act == "M":
        tid, i = parts[2], int(parts[3])
        text, kb, logo = squads_team(tid, i)
        if text and (logo or q.message.photo):  # a photo can't be edited into text (or back): send a new one
            await _del(bot, chat_id, q.message.message_id)
            return await send_squad(bot, chat_id, tid, i)
    else:
        extra = parts[3] if act == "T" and len(parts) > 3 else parts[2] if act == "L" and len(parts) > 2 else None
        if extra:
            await _del(bot, chat_id, extra)  # the separate logo photo of a long squad
        text, kb = squads_home(q.message.chat) if act == "L" else squads_teams(parts[2])
    if not text:
        text, kb = "🤷 That squad isn't saved any more.", Markup([_close_row()])
    try:
        if q.message.photo:
            await _del(bot, chat_id, q.message.message_id)
            await bot.send_message(chat_id, fancy(text), parse_mode=ParseMode.HTML, reply_markup=kb)
        else:
            await q.edit_message_text(fancy(text), parse_mode=ParseMode.HTML, reply_markup=kb)
    except Exception:
        pass


# ---------- team logos ----------
def _is_captain(t: Team, user) -> bool:
    return bool((t.manager_id and t.manager_id == user.id) or
                (user.username and t.manager_username and t.manager_username.lower() == user.username.lower()))


def _tour_mod():
    """The cricket bot's Tournament mode (tournament_mode.py), if it is loaded."""
    try:
        import tournament_mode
        return tournament_mode
    except Exception:
        return None


def _tour_team_here(update: Update, team_arg: str) -> bool:
    """True when this chat hosts a tournament that has a team with that name / code: the command then
    belongs to Tournament mode (it has its own /squadcap, /squadvc, /deltour ...)."""
    tm = _tour_mod()
    try:
        if tm and tm._here(update):
            return not tm._locate(update, [team_arg])[3]
    except Exception:
        pass
    return False


async def _set_squad_lead(update: Update, ctx: ContextTypes.DEFAULT_TYPE, role: str):
    """/squadcap | /squadvc [Team_Code] [@Username | Number] (or reply to his message) - owner / sudo:
    change the Captain / Vice-Captain of a SAVED team. Number = his serial number in /squad."""
    chat, msg, user = update.effective_chat, update.message, update.effective_user
    if ctx.args and _tour_team_here(update, ctx.args[0]):  # a team of this chat's tournament
        tm = _tour_mod()
        return await (tm.squadcap_cmd if role == "cap" else tm.squadvc_cmd)(update, ctx)
    if not is_sudo(user.id):
        return await rep(msg, NO_SUDO)
    c = "squadcap" if role == "cap" else "squadvc"
    word = "Captain" if role == "cap" else "Vice-Captain"
    icon = "🧢" if role == "cap" else "🎖"
    usage = (f"{icon} <b>CHANGE SAVED {word.upper()}</b>\n{cmd(c)} [Team_Code] [@Username or Number]\n"
             f"Example: {cmd(c)} ML @raj_k · {cmd(c)} ML 3\n"
             f"<i>or reply to his message with {cmd(c)} [Team_Code]. "
             f"The number is his serial number in {cmd('squad')} [Team_Code].</i>")
    args = list(ctx.args or [])
    if not args:
        return await rep(msg, usage)
    tours = _visible(chat)
    hit = None
    for tid in reversed(list(tours)):  # newest tournament first
        for i, t in enumerate(tours[tid]["teams"]):
            if _team_matches(t, args[0]):
                hit = (tid, i)
                break
        if hit:
            break
    if not hit:
        return await rep(msg, f"🤷 No saved team <b>{nm(args[0])}</b>.")
    tid, i = hit
    t = tours[tid]["teams"][i]
    r, rest = msg.reply_to_message, args[1:]
    un, uid, name = "", None, ""
    kind = None  # 'cap' / 'vc' when the picked number is already one of them
    if rest and rest[0].isdigit():  # serial number in the saved squad
        ents = _squad_entries(t)
        n = int(rest[0])
        if not 1 <= n <= len(ents):
            return await rep(msg, f"🚫 <b>{nm(t['name'])}</b> has {len(ents)} in the squad. "
                                  f"Pick a number from 1 to {len(ents)}.")
        kind, _shown, pidx = ents[n - 1]
        if kind == "cap":
            un, uid, name = t.get("captain") or "", t.get("captain_id"), t.get("captain_name") or ""
        elif kind == "vc":
            un, uid, name = t.get("vc") or "", t.get("vc_id"), t.get("vc_name") or ""
        else:
            pl = t["players"][pidx]
            un, name = pl.get("username") or "", pl.get("name") or ""
            seen = SEEN.get(chat.id, {}).get(un.lower()) if un else None
            uid = seen[0] if seen else None
    elif r and r.from_user and not r.from_user.is_bot and not rest:
        un, uid, name = r.from_user.username or "", r.from_user.id, r.from_user.full_name
    elif rest and rest[0].startswith("@") and USER_RE.match(rest[0].lstrip("@")):
        un = rest[0].lstrip("@")
        seen = SEEN.get(chat.id, {}).get(un.lower())
        if seen:
            uid, name = seen[0], seen[1]
    else:
        return await rep(msg, usage)
    if not un and not name:
        return await rep(msg, usage)

    def same(key_un, key_name):  # is this person the one stored under that post?
        su, sn = (t.get(key_un) or "").lower(), (t.get(key_name) or "").lower()
        return bool((un and su == un.lower()) or (not un and not su and sn and sn == name.lower()))

    key, other = ("captain", "vc") if role == "cap" else ("vc", "captain")
    shown = _who(un, name)
    if same(key, key + "_name"):
        return await rep(msg, f"🤷 <b>{nm(shown)}</b> is already the {word} of <b>{nm(t['name'])}</b>.")
    note = ""
    if same(other, other + "_name"):
        if role == "vc":
            return await rep(msg, f"🚫 <b>{nm(shown)}</b> is the Captain of <b>{nm(t['name'])}</b> - "
                                  f"he can't be the Vice-Captain too.")
        t["vc"], t["vc_id"], t["vc_name"] = "", None, ""  # the VC is promoted to Captain
        note = "\n<i>He was the Vice-Captain - that post is empty now.</i>"
    old = _who(t.get(key) or "", t.get(key + "_name") or "")
    t[key], t[key + "_id"], t[key + "_name"] = un, uid, name
    _db().save_json("auction_squads", SQUADS)
    await rep(msg, f"✅ <b>{word}</b> of <b>{nm(t['name'])}</b> changed\n"
                   f"<blockquote>{icon} {nm(old)} ➜ <b>{nm(shown)}</b></blockquote>{note}")
    await send_squad(ctx.bot, chat.id, tid, i)


async def squadcap(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await _set_squad_lead(update, ctx, "cap")


async def squadvc(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await _set_squad_lead(update, ctx, "vc")


async def squadsize(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/squadsize [Tour_Code] [Size] - owner / sudo: squad size of every team of a saved tournament,
    Captain and Vice-Captain included."""
    msg, user = update.message, update.effective_user
    if not is_sudo(user.id):
        return await rep(msg, NO_SUDO)
    args = list(ctx.args or [])
    usage = (f"👥 <b>SQUAD SIZE</b>\n{cmd('squadsize')} [Tour_Code] [Size]\n"
             f"Example: {cmd('squadsize')} MCL 16\n"
             f"<i>The size includes the Captain and the Vice-Captain.</i>")
    if len(args) < 2 or not args[-1].isdigit():
        return await rep(msg, usage)
    size, q = int(args[-1]), " ".join(args[:-1]).strip()
    if not 1 <= size <= 50:
        return await rep(msg, "🚫 <b>The squad size must be from 1 to 50.</b>")
    tours = _visible(msg.chat)
    tid = next((k for k, v in tours.items() if (v.get("code") or "").lower() == q.lower()), None) or \
          next((k for k, v in tours.items() if (v.get("title") or "").lower() == q.lower()), None)
    if not tid:
        return await rep(msg, f"🤷 No saved tournament <b>{nm(q)}</b>.")
    v = tours[tid]
    big = max(v["teams"], key=_squad_count, default=None)
    if big is not None and _squad_count(big) > size:
        return await rep(msg, f"🚫 <b>{nm(big['name'])}</b> already has <b>{_squad_count(big)}</b> in its squad "
                              f"(Captain and Vice-Captain included). Remove players first with {cmd('removesquad')}, "
                              f"or pick a bigger size.")
    v["size"] = size
    _db().save_json("auction_squads", SQUADS)
    await rep(msg, f"✅ <b>{nm(v['title'])}</b> ({nm(v.get('code', ''))}) squad size set\n"
                   f"<blockquote>👥 Squad ➳ <b>{size}</b> per team <i>(Captain and Vice-Captain included)</i></blockquote>")


async def deltour(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/deltour [Tour_Name or Tour_Code] - BOT OWNER only: delete a saved auction tournament with its squads.
    With no match (e.g. a plain /deltour in a tournament group) it is Tournament mode's /deltour:
    delete the ENDED tournament of this group."""
    msg, user = update.message, update.effective_user
    q = " ".join(ctx.args or []).strip()
    tid = next((k for k, v in SQUADS.items() if (v.get("code") or "").lower() == q.lower()), None) or \
          next((k for k, v in SQUADS.items() if (v.get("title") or "").lower() == q.lower()), None) if q else None
    if not tid:
        tm = _tour_mod()
        try:
            if tm and tm._read_tour(update):
                return await tm.deltour_cmd(update, ctx)
        except Exception:
            pass
    if user.id not in OWNER_IDS:
        return await rep(msg, "🔒 <b>Only the bot owner can delete a tournament.</b>")
    if not q:
        lines = [f"• <b>{nm(v['title'])}</b> — <code>{nm(v.get('code', ''))}</code>" for v in SQUADS.values()]
        return await rep(msg, f"🗑 <b>DELETE TOURNAMENT</b>\n{cmd('deltour')} [Tour_Name or Tour_Code]\n"
                              f"Example: {cmd('deltour')} MCL\n\n" + ("\n".join(lines) or "<i>No saved tournaments.</i>"))
    if not tid:
        return await rep(msg, f"🤷 No saved tournament called <b>{nm(q)}</b>.")
    v = SQUADS.pop(tid)
    _db().save_json("auction_squads", SQUADS)
    await rep(msg, f"🗑 <b>{nm(v['title'])}</b> ({nm(v.get('code', ''))}) deleted\n"
                   f"<blockquote>🏟 {len(v['teams'])} team(s) · "
                   f"👥 {sum(len(t['players']) for t in v['teams'])} player(s) removed</blockquote>")


async def removesquad(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/removesquad [Team_Code] [Player_Number] - owner / sudo: remove a player from a team in the SAVED
    squads (the number is the one shown by /squad)."""
    chat, msg = update.effective_chat, update.message
    if not is_sudo(update.effective_user.id):
        return await rep(msg, NO_SUDO)
    args = list(ctx.args or [])
    usage = (f"🗑 <b>REMOVE FROM SAVED SQUAD</b>\n{cmd('removesquad')} [Team_Code] [Player_Number]\n"
             f"Example: {cmd('removesquad')} ML 3\n<i>See the numbers with {cmd('squad')} [Team_Code]</i>")
    if len(args) < 2 or not args[-1].isdigit():
        return await rep(msg, usage)
    q, n = " ".join(args[:-1]), int(args[-1])
    tours = _visible(chat)
    hit = None
    for tid in reversed(list(tours)):  # newest tournament first
        for i, t in enumerate(tours[tid]["teams"]):
            if _team_matches(t, q):
                hit = (tid, i)
                break
        if hit:
            break
    if not hit:
        return await rep(msg, f"🤷 No saved team <b>{nm(q)}</b>.")
    tid, i = hit
    t = tours[tid]["teams"][i]
    entries = _squad_entries(t)
    if not entries:
        return await rep(msg, f"📭 <b>{nm(t['name'])}</b> has no players.")
    if not 1 <= n <= len(entries):
        return await rep(msg, f"🚫 <b>{nm(t['name'])}</b> has {len(entries)} in the squad. "
                              f"Pick a number from 1 to {len(entries)}.")
    kind, _nm, pidx = entries[n - 1]
    if kind != "p":
        return await rep(msg, f"🚫 #{n} is the {'Captain' if kind == 'cap' else 'Vice-Captain'} - "
                              "he can't be removed from the squad here.")
    p = t["players"].pop(pidx)
    _db().save_json("auction_squads", SQUADS)
    await rep(msg, f"🗑 <b>{nm(p['name'])}</b> removed from <b>{nm(t['name'])}</b>\n"
                   f"<blockquote>👥 Squad ➳ <b>{_squad_count(t)}/{_squad_limit(tours[tid], t)}</b></blockquote>")
    await send_squad(ctx.bot, chat.id, tid, i)


# ======================================================================
#  TRADES between teams (on the saved squads)
#  /starttrade (host, group) -> pick tournament -> trades per team -> window open
#  /trade (captain / VC, in DM) -> pick a team -> pick his player -> pick own player -> offer
#  the other captain gets Accept / Deny; accepted = the two players swap teams
# ======================================================================
TRADE_LIMITS = (1, 2, 3, 4, 5)


def _trade(v: dict) -> dict:
    return v.get("trade") or {}


def _trade_open(v: dict) -> bool:
    return bool(_trade(v).get("open"))


def _persist_squads():
    try:
        _db().save_json("auction_squads", SQUADS)
    except Exception as e:
        log.warning("could not save the trades: %s", e)


def _team_contacts(v: dict, t: dict) -> list:
    """[(user_id, role)] who can answer for a team: captain first, then the VC."""
    a = AUCTIONS.get(v.get("chat_id"))
    at = next((x for x in a.teams.values() if x.name == t["name"]), None) if a else None
    out = []
    for uid, role in ((t.get("captain_id") or (at.manager_id if at else None), "captain"),
                      (t.get("vc_id") or (at.vc_id if at else None), "vice-captain")):
        if uid and uid not in [u for u, _r in out]:
            out.append((uid, role))
    return out


def _is_staff(v: dict, t: dict, user) -> bool:
    """Is `user` the captain or VC of saved team `t`? Matched by @username or saved id (the id is kept)."""
    un = (user.username or "").lower()
    for key in ("captain", "vc"):
        if un and (t.get(key) or "").lower() == un:
            t[key + "_id"] = user.id
            return True
    return any(uid == user.id for uid, _r in _team_contacts(v, t))


def _ref(p: dict) -> dict:
    return {"name": p["name"], "username": p.get("username") or ""}


def _find_player(t: dict, ref: dict) -> int:
    for n, p in enumerate(t["players"]):
        if p["name"] == ref["name"] and (p.get("username") or "") == ref["username"]:
            return n
    return -1


def _trade_close_row():
    return [Btn("✖ " + sc("close"), callback_data="trade:X")]


def _grid(btns, per=2):
    return [btns[n:n + per] for n in range(0, len(btns), per)]


def trade_teams_screen(tid: str, i: int):
    v = SQUADS[tid]
    t, tr = v["teams"][i], _trade(v)
    btns = [Btn(f"🏟 {x['name']}"[:32], callback_data=f"trade:O:{tid}:{i}:{j}")
            for j, x in enumerate(v["teams"]) if j != i]
    text = (f"🔁 <b>TRADE</b> · {nm(v['title'])}\n🏟 Your team: <b>{nm(t['name'])}</b>\n"
            f"🔢 Trades used: <b>{tr['used'].get(str(i), 0)}/{tr['limit']}</b>\n\n"
            "Pick the team you want to trade with 👇")
    return text, Markup(_grid(btns) + [_trade_close_row()])


def trade_players_screen(tid: str, i: int, j: int):
    v = SQUADS[tid]
    tj = v["teams"][j]
    btns = [Btn(f"{k:02d}. {p['name']}"[:32], callback_data=f"trade:P:{tid}:{i}:{j}:{k - 1}")
            for k, p in enumerate(tj["players"], 1)]
    text = (f"🏟 <b>{nm(tj['name'])}</b> squad · {len(tj['players'])} player(s)\n\n"
            "Pick the player you want 👇" if btns else f"🏟 <b>{nm(tj['name'])}</b> has no players to trade.")
    back = [Btn("⬅ " + sc("teams"), callback_data=f"trade:S:{tid}:{i}"), *_trade_close_row()]
    return text, Markup(_grid(btns) + [back])


def trade_give_screen(tid: str, i: int, j: int, k: int):
    v = SQUADS[tid]
    t, tj = v["teams"][i], v["teams"][j]
    btns = [Btn(f"{m:02d}. {p['name']}"[:32], callback_data=f"trade:M:{tid}:{i}:{j}:{k}:{m - 1}")
            for m, p in enumerate(t["players"], 1)]
    text = (f"📥 You want <b>{nm(tj['players'][k]['name'])}</b> from <b>{nm(tj['name'])}</b>\n\n"
            "Now pick <b>your player</b> to offer in exchange 👇")
    back = [Btn("⬅ " + sc("back"), callback_data=f"trade:O:{tid}:{i}:{j}"), *_trade_close_row()]
    return text, Markup(_grid(btns) + [back])


async def _dm(bot, uid, text, kb=None):
    try:
        return await bot.send_message(uid, fancy(text), parse_mode=ParseMode.HTML, reply_markup=kb)
    except Exception:
        return None


async def starttrade(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/starttrade - owner / sudo, in the group: pick the tournament, then trades per team."""
    chat, msg = update.effective_chat, update.message
    if not is_sudo(update.effective_user.id):
        return await rep(msg, NO_SUDO)
    tours = _visible(chat)
    if not tours:
        return await rep(msg, f"📭 No saved squads yet. Finish an auction first ({cmd('end_auction')}).")
    rows = [[Btn(f"🏆 {v['title']} ({len(v['teams'])})" + (" 🔁" if _trade_open(v) else ""),
                 callback_data=f"trade:H:{k}")] for k, v in tours.items()]
    rows.append(_trade_close_row())
    await rep(msg, f"🔁 <b>START TRADE</b>\nSelect the tournament 👇", reply_markup=Markup(rows))


async def endtrade(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/endtrade - owner / sudo: close the trade window and post what was traded."""
    chat, msg = update.effective_chat, update.message
    if not is_sudo(update.effective_user.id):
        return await rep(msg, NO_SUDO)
    open_tours = [(k, v) for k, v in _visible(chat).items() if _trade_open(v)]
    if not open_tours:
        return await rep(msg, f"🤷 No trade window is open. Start one with {cmd('starttrade')}.")
    for k, v in open_tours:
        tr = v["trade"]
        tr["open"] = False
        for off in tr["offers"].values():
            if off["status"] == "pending":
                off["status"] = "cancelled"
        lines = [f"🔁 <b>{nm(v['teams'][x['a']]['name'])}</b> ⇄ <b>{nm(v['teams'][x['b']]['name'])}</b>: "
                 f"{nm(x['gave_a'])} ⇄ {nm(x['gave_b'])}" for x in tr.get("log", [])]
        await rep(msg, f"🛑 <b>TRADE WINDOW CLOSED</b> · {nm(v['title'])}\n"
                       f"<blockquote>Trades done ➳ <b>{len(lines)}</b></blockquote>"
                       + ("\n" + "\n".join(lines) if lines else ""))
    _persist_squads()


async def trade_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/trade - captain / VC, in DM: see the other teams and make a trade offer."""
    chat, msg, user = update.effective_chat, update.message, update.effective_user
    if chat.type != "private":
        return await rep(msg, f"💬 Open my DM and send {cmd('trade')} there.")
    mine = [(tid, i) for tid, v in SQUADS.items() if _trade_open(v)
            for i, t in enumerate(v["teams"]) if _is_staff(v, t, user)]
    if not mine:
        return await rep(msg, "🤷 There is no open trade for you. Only the <b>captain</b> or <b>vice-captain</b> of a "
                              f"team can trade, once the host sends {cmd('starttrade')}.")
    _persist_squads()  # remembers the user id for the captain / VC
    if len(mine) == 1:
        text, kb = trade_teams_screen(*mine[0])
        return await rep(msg, text, reply_markup=kb)
    rows = [[Btn(f"🏆 {SQUADS[tid]['title']} · {SQUADS[tid]['teams'][i]['name']}"[:40],
                 callback_data=f"trade:S:{tid}:{i}")] for tid, i in mine]
    rows.append(_trade_close_row())
    await rep(msg, "🔁 <b>TRADE</b>\nPick your team 👇", reply_markup=Markup(rows))


async def trade_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q, bot, user = update.callback_query, ctx.bot, update.callback_query.from_user
    parts = q.data.split(":")
    act = parts[1]
    done = False

    async def ans(text=None, alert=False):
        nonlocal done
        if not done:
            done = True
            try:
                await q.answer(text, show_alert=alert)
            except Exception:
                pass

    async def edit(text, kb=None):
        try:
            await q.edit_message_text(fancy(text), parse_mode=ParseMode.HTML, reply_markup=kb)
        except Exception:
            pass

    if act == "X":
        await ans()
        try:
            await q.message.delete()
        except Exception:
            pass
        return

    # ---- host: tournament, then trades per team ----
    if act in ("H", "L"):
        if not is_sudo(user.id):
            return await ans("Only the owner / sudo users can start a trade.", True)
        tid = parts[2]
        v = _visible(q.message.chat).get(tid)
        if not v:
            return await ans("That tournament isn't saved any more.", True)
        if act == "H":
            if _trade_open(v):
                return await ans(f"A trade is already open for this tournament. Use /endtrade first.", True)
            rows = _grid([Btn(str(n), callback_data=f"trade:L:{tid}:{n}") for n in TRADE_LIMITS], 5)
            rows.append(_trade_close_row())
            await ans()
            return await edit(f"🔁 <b>{nm(v['title'])}</b>\nHow many trades can each team make? 👇", Markup(rows))
        n = int(parts[3])
        v["trade"] = {"open": True, "limit": n, "used": {}, "offers": {}, "seq": 0, "log": [],
                      "started": time.time()}
        _persist_squads()
        await ans("Trade started!")
        await edit(f"✅ <b>TRADE STARTED</b>\n<blockquote>🏆 Tour ➳ <b>{nm(v['title'])}</b>\n"
                   f"🔢 Trades per team ➳ <b>{n}</b></blockquote>\nStop it with {cmd('endtrade')}.")
        try:
            await bot.send_message(v["chat_id"], fancy(
                f"🔁 <b>TRADE WINDOW OPEN!</b>\n<blockquote>🏆 Tour ➳ <b>{nm(v['title'])}</b>\n"
                f"🔢 Trades per team ➳ <b>{n}</b></blockquote>"
                f"Captains &amp; vice-captains: open my DM (@{bot.username}) and send {cmd('trade')} 💬"),
                parse_mode=ParseMode.HTML)
        except Exception:
            pass
        return

    # ---- offer answers (accept / deny / cancel) ----
    if act in ("A", "D", "C"):
        tid, oid = parts[2], parts[3]
        v = SQUADS.get(tid)
        off = _trade(v or {}).get("offers", {}).get(oid)
        if not v or not off:
            return await ans("This offer isn't valid any more.", True)
        tr = v["trade"]
        ti, tj = v["teams"][off["from"]], v["teams"][off["to"]]
        if off["status"] != "pending":
            await ans()
            return await edit(f"ℹ️ This offer was already <b>{off['status']}</b>.")
        if act == "C":
            if user.id != off["from_uid"] and not _is_staff(v, ti, user):
                return await ans("Only the team that made the offer can cancel it.", True)
            off["status"] = "cancelled"
            _persist_squads()
            await ans("Offer cancelled")
            await edit("🚫 <b>OFFER CANCELLED</b>")
            if off.get("to_msg"):
                try:
                    await bot.edit_message_text(fancy("🚫 <b>This offer was cancelled by the other team.</b>"),
                                                chat_id=off["to_uid"], message_id=off["to_msg"],
                                                parse_mode=ParseMode.HTML)
                except Exception:
                    pass
            return
        if not _is_staff(v, tj, user):
            return await ans("Only the captain / VC of the team that got the offer can answer.", True)
        if off.get("from_msg"):  # take the Cancel button off the proposer's message
            try:
                await bot.edit_message_reply_markup(off["from_uid"], off["from_msg"], reply_markup=None)
            except Exception:
                pass
        gave, want = off["give"]["name"], off["want"]["name"]
        if act == "D":
            off["status"] = "denied"
            _persist_squads()
            await ans("Offer denied")
            await edit(f"❌ <b>OFFER DENIED</b>\n<blockquote>{nm(gave)} ⇄ {nm(want)}</blockquote>")
            await _dm(bot, off["from_uid"], f"❌ <b>{nm(tj['name'])}</b> denied your offer.\n"
                                            f"<blockquote>{nm(gave)} ⇄ {nm(want)}</blockquote>")
            return
        ip, jp = _find_player(ti, off["give"]), _find_player(tj, off["want"])
        used_i, used_j = tr["used"].get(str(off["from"]), 0), tr["used"].get(str(off["to"]), 0)
        problem = ("The trade window is closed." if not tr.get("open")
                   else "One of the players isn't in that team any more." if ip < 0 or jp < 0
                   else f"{ti['name']} has used all its trades." if used_i >= tr["limit"]
                   else f"{tj['name']} has used all its trades." if used_j >= tr["limit"] else "")
        if problem:
            off["status"] = "cancelled"
            _persist_squads()
            await ans()
            await edit(f"⚠️ <b>OFFER NO LONGER VALID</b>\n{nm(problem)}")
            await _dm(bot, off["from_uid"], f"⚠️ Your offer to <b>{nm(tj['name'])}</b> is no longer valid: {nm(problem)}")
            return
        ti["players"][ip], tj["players"][jp] = tj["players"][jp], ti["players"][ip]
        tr["used"][str(off["from"])], tr["used"][str(off["to"])] = used_i + 1, used_j + 1
        off["status"] = "accepted"
        tr["log"].append({"a": off["from"], "b": off["to"], "gave_a": gave, "gave_b": want})
        for o in tr["offers"].values():  # other offers that included a player who just moved
            if o["status"] == "pending" and (o["from"] in (off["from"], off["to"]) or o["to"] in (off["from"], off["to"])) \
                    and (o["give"] in (off["give"], off["want"]) or o["want"] in (off["give"], off["want"])):
                o["status"] = "cancelled"
        _persist_squads()
        await ans("Trade accepted!")
        await edit(f"✅ <b>TRADE ACCEPTED</b>\n<blockquote>📥 You get ➳ <b>{nm(gave)}</b>\n"
                   f"📤 You give ➳ <b>{nm(want)}</b></blockquote>")
        await _dm(bot, off["from_uid"], f"✅ <b>{nm(tj['name'])}</b> accepted your offer!\n"
                                        f"<blockquote>📥 You get ➳ <b>{nm(want)}</b>\n📤 You give ➳ <b>{nm(gave)}</b></blockquote>")
        try:
            await bot.send_message(v["chat_id"], fancy(
                f"🔁 <b>TRADE COMPLETED</b> · {nm(v['title'])}\n<blockquote>🏟 <b>{nm(ti['name'])}</b> ⇄ <b>{nm(tj['name'])}</b>\n"
                f"📤 {nm(ti['name'])} gave ➳ <b>{nm(gave)}</b>\n📤 {nm(tj['name'])} gave ➳ <b>{nm(want)}</b></blockquote>"
                f"🔢 Trades used: {nm(ti['name'])} <b>{used_i + 1}/{tr['limit']}</b> · "
                f"{nm(tj['name'])} <b>{used_j + 1}/{tr['limit']}</b>"), parse_mode=ParseMode.HTML)
        except Exception:
            pass
        return

    # ---- captain / VC: pick team -> his player -> own player ----
    tid, i = parts[2], int(parts[3])
    v = SQUADS.get(tid)
    if not v or not _trade_open(v) or not 0 <= i < len(v["teams"]):
        return await ans("The trade window is closed.", True)
    tr, t = v["trade"], v["teams"][i]
    if not _is_staff(v, t, user):
        return await ans("Only the captain / vice-captain of this team can trade.", True)
    n_teams = len(v["teams"])
    if act == "S":
        await ans()
        text, kb = trade_teams_screen(tid, i)
        return await edit(text, kb)
    j = int(parts[4])
    if j == i or not 0 <= j < n_teams:
        return await ans("Pick another team.", True)
    if act == "O":
        await ans()
        text, kb = trade_players_screen(tid, i, j)
        return await edit(text, kb)
    k = int(parts[5])
    if not 0 <= k < len(v["teams"][j]["players"]):
        return await ans("That player isn't there any more.", True)
    if act == "P":
        if not t["players"]:
            return await ans("Your squad has no players to offer.", True)
        await ans()
        text, kb = trade_give_screen(tid, i, j, k)
        return await edit(text, kb)
    if act == "M":
        m = int(parts[6])
        tj = v["teams"][j]
        if not 0 <= m < len(t["players"]):
            return await ans("That player isn't in your squad any more.", True)
        if tr["used"].get(str(i), 0) >= tr["limit"]:
            return await ans(f"You have used all {tr['limit']} trade(s).", True)
        if tr["used"].get(str(j), 0) >= tr["limit"]:
            return await ans(f"{tj['name']} has used all its trades.", True)
        if any(o["status"] == "pending" and o["from"] == i for o in tr["offers"].values()):
            return await ans("You already have an offer waiting. Cancel it or wait for the answer.", True)
        want, give = tj["players"][k], t["players"][m]
        tr["seq"] = oid = tr.get("seq", 0) + 1
        off = {"from": i, "to": j, "give": _ref(give), "want": _ref(want), "from_uid": user.id,
               "status": "pending", "at": time.time()}
        tr["offers"][str(oid)] = off
        kb = Markup([[Btn("✅ " + sc("accept"), callback_data=f"trade:A:{tid}:{oid}"),
                      Btn("❌ " + sc("deny"), callback_data=f"trade:D:{tid}:{oid}")]])
        text = (f"🔁 <b>TRADE OFFER</b> · {nm(v['title'])}\n"
                f"From ➳ <b>{nm(t['name'])}</b> ({nm(user.full_name)})\n"
                f"<blockquote>📥 You get ➳ <b>{nm(give['name'])}</b>\n📤 You give ➳ <b>{nm(want['name'])}</b></blockquote>"
                f"🔢 Trades used: {nm(tj['name'])} <b>{tr['used'].get(str(j), 0)}/{tr['limit']}</b>")
        sent = None
        for uid, _role in _team_contacts(v, tj):  # captain first, the VC if the captain can't be reached
            sent = await _dm(bot, uid, text, kb)
            if sent:
                off["to_uid"], off["to_msg"] = uid, sent.message_id
                break
        if not sent:
            del tr["offers"][str(oid)]
            return await ans(f"I couldn't reach the captain of {tj['name']}. They must open the bot and send /trade once.", True)
        off["from_msg"] = q.message.message_id
        _persist_squads()
        await ans("Offer sent!")
        await edit(f"📨 <b>OFFER SENT</b> to <b>{nm(tj['name'])}</b>\n<blockquote>📤 You give ➳ <b>{nm(give['name'])}</b>\n"
                   f"📥 You get ➳ <b>{nm(want['name'])}</b></blockquote>Waiting for their answer...",
                   Markup([[Btn("🚫 " + sc("cancel offer"), callback_data=f"trade:C:{tid}:{oid}")]]))
        return
    await ans()


async def finish(ctx: ContextTypes.DEFAULT_TYPE, chat_id: int, early: bool = False):
    a = AUCTIONS[chat_id]
    a.status, a.ended_early = "finished", early
    a.wiz, a.start_after_wiz = "", False
    a.reg_open, a.reg_close_at = False, 0.0
    cancel_jobs(ctx, f"reg-{chat_id}")
    if a.pin_id:
        try:
            await ctx.bot.unpin_chat_message(chat_id, a.pin_id)
        except Exception:
            pass
        a.pin_id = None
    saved = save_squads(chat_id, a)
    save_auctions()
    await send_media(ctx.bot, chat_id, "trophy",
                     ("🛑 <b>AUCTION ENDED BY THE AUCTIONEER!</b> 🏆" if early and not a.sets_done
                      else "🏁 <b>AUCTION COMPLETE!</b> 🏆") + "\nHere are the final squads 👇")
    await send_long(ctx.bot, chat_id, "\n\n".join(render_team(a, t) for t in a.teams.values()))
    if saved:
        await say(ctx.bot, chat_id, f"💾 Squads saved under <b>{nm(a.title)}</b>")
    if early:
        await deliver_reports(ctx, chat_id)
    else:
        await say(ctx.bot, chat_id,
                  f"📄 Host: send {cmd('end_auction')} to get the squad PDFs and the unsold list.")


def settle_current(a: Auction):
    """Close a live lot right now: sold to the top bidder, otherwise unsold."""
    p = a.current
    if not p:
        return None
    a.current = None
    if a.bidder:
        t = a.teams[a.bidder]
        t.budget -= a.bid
        t.squad.append((p, a.bid))
        return p, t, a.bid
    a.unsold.append(p)
    return p, None, 0


async def startunsold(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/startunsold - auctioneer / owner: once every set is done, auction the unsold players again."""
    chat_id = update.effective_chat.id
    a = await group_auction(update)
    if not a:
        return
    if not is_host(a, update.effective_user.id):
        return await rep(update.message, "🚫 Only the <b>auctioneer</b> or the bot owner can do that.")
    if a.status == "lobby":
        return await rep(update.message, f"🚫 The auction hasn't started yet. Use {cmd('startauction')}.")
    if a.status == "finished":
        return await rep(update.message, "🚫 The auction is over.")
    if not a.sets_done:
        return await rep(update.message,
            f"⏳ Wait until <b>every set</b> has been auctioned, then send {cmd('startunsold')}.")
    open_teams = [t for t in a.teams.values() if len(t.squad) < a.squad_size]
    waiting = sum(len(st["queue"]) for st in a.sets)  # players added with /addaucplayer after the last set
    if not a.unsold and not waiting:
        return await rep(update.message, f"📭 No unsold players left. Send {cmd('end_auction')} to finish.")
    if not open_teams:
        return await rep(update.message, f"🚫 Every team squad is full. Send {cmd('end_auction')} to finish.")
    a.unsold_round += 1
    players = []
    for st in a.sets:
        for p in st["queue"]:
            players.append(dict(p))
        st["total"] -= len(st["queue"])
        st["queue"] = []
    for p in a.unsold:
        q = dict(p)
        q.pop("lot", None)
        players.append(q)
    a.unsold = []
    s = {"num": max([x.get("num", 0) or 0 for x in a.sets] + [0]) + 1,
         "name": f"🔁 Unsold Round {a.unsold_round}", "queue": players, "total": len(players), "announced": False,
         "unsold": True}
    a.sets.append(s)
    a.set_idx, a.sets_done = len(a.sets) - 1, False
    save_auctions(force=True)
    await say(ctx.bot, chat_id,
        f"🔁 <b>UNSOLD ROUND {a.unsold_round}</b> 🔨\n<blockquote>🧢 Players ➳ <b>{len(players)}</b>\n"
        f"🏟 Teams with open slots ➳ <b>{len(open_teams)}</b></blockquote>"
        f"The list is posted in 3 seconds. After this round: {cmd('startunsold')} again or {cmd('end_auction')}.")
    ctx.job_queue.run_once(nominate, 3, chat_id=chat_id, name=f"next-{chat_id}")


async def end_auction(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/end_auction - owner / auctioneer: finish the auction, post squads, send the PDFs."""
    chat_id = update.effective_chat.id
    a = await group_auction(update)
    if not a:
        return
    if not is_host(a, update.effective_user.id):
        return await rep(update.message, "🚫 Only the <b>host</b> can end the auction.")
    if a.status == "lobby":
        return await rep(update.message,
                         f"🚫 The auction hasn't started. Use {cmd('cancelauc')} to discard it.")
    if a.status == "finished":  # already over: just (re)send the PDFs
        return await deliver_reports(ctx, chat_id)
    for n in ("lot", "next"):
        cancel_jobs(ctx, f"{n}-{chat_id}")
    res = settle_current(a)
    if res:
        try:
            await ctx.bot.edit_message_reply_markup(chat_id, a.msg_id, reply_markup=None)
        except Exception:
            pass
        p, t, price = res
        await say(ctx.bot, chat_id,
                  (f"🔨 <b>SOLD!</b> {pname(p)} ➜ <b>{nm(t.name)}</b> for <b>{price}</b>" if t
                   else f"❌ <b>UNSOLD</b> — {pname(p)}"))
        if t:
            await notify_sold(ctx.bot, a, p, t)
    await finish(ctx, chat_id, early=True)


def _handle(username: str, name: str = "") -> str:
    if not username:
        return name or "—"
    return f"@{username}" + (f" ({name})" if name else "")


def unsold_rows(a: Auction):
    """Players nobody bought: bid-less lots + players the auction never reached."""
    rows = [(p["name"], p.get("username", ""), p.get("set_name", ""), p.get("base") or a.default_base,
             "Unsold") for p in a.unsold]
    for i, st in enumerate(a.sets):
        rows += [(p["name"], p.get("username", ""), set_label(st, i), p.get("base") or a.default_base,
                  "Not auctioned") for p in st["queue"]]
    return rows


def _raw(data) -> bytes:
    return data.getvalue() if hasattr(data, "getvalue") else bytes(data)


_REPORTING: set = set()  # chats whose PDFs are being made / sent right now


async def _in_thread(fn, *args):
    """Run the (slow, blocking) PDF maker off the bot's event loop, with a time limit."""
    return await asyncio.wait_for(asyncio.to_thread(fn, *args), 90)


async def deliver_reports(ctx: ContextTypes.DEFAULT_TYPE, chat_id: int):
    """Starts the PDF job in the background, so the bot keeps answering commands while it works."""
    if chat_id in _REPORTING:
        return await say(ctx.bot, chat_id, "⏳ The PDFs are already being made and sent. Please wait.")
    _REPORTING.add(chat_id)

    async def run():
        try:
            await _deliver_reports(ctx, chat_id)
        except Exception as e:
            log.exception("PDF delivery failed")
            await say(ctx.bot, chat_id, f"⚠️ The PDFs failed: {nm(str(e) or type(e).__name__)}")
        finally:
            _REPORTING.discard(chat_id)

    ctx.application.create_task(run())


async def _deliver_reports(ctx: ContextTypes.DEFAULT_TYPE, chat_id: int):
    """All squad PDFs + the unsold PDF are sent in DM only (never in the group) to the owner(s), the
    auctioneer and EVERY team captain / vice-captain (each gets all teams' squads and the unsold list)."""
    a = AUCTIONS[chat_id]
    bot = ctx.bot
    if reports is None:
        return await say(bot, chat_id, "🚫 PDF reports need <b>reportlab</b>: run "
                                       "<code>pip install reportlab</code> and restart the bot.")
    await say(bot, chat_id, "📄 Making the PDFs...")
    docs = []  # (bytes, filename, caption)
    for t in a.teams.values():
        rows = [(p["name"], p.get("username", ""), "" if p["role"] == "PL" else ROLE_PLAIN[p["role"]],
                 p["base"], price) for p, price in t.squad]
        try:
            data, fname = await _in_thread(
                reports.squad_pdf,
                a.title or BRAND, t.name, _handle(t.manager_username, t.manager_name),
                _handle(t.vc_username, t.vc_name) if t.vc_username else "", rows,
                a.budget, t.budget, a.squad_size)
            docs.append((_raw(data), fname, f"🏟 {t.name} — squad {len(t.squad)}/{a.squad_size} · 💰 left {t.budget}"))
        except Exception as e:
            log.exception("squad pdf failed for %s", t.name)
            await say(bot, chat_id, f"⚠️ Couldn't make the PDF for <b>{nm(t.name)}</b>: {nm(str(e) or type(e).__name__)}")
    rows = unsold_rows(a)
    try:
        data, fname = await _in_thread(reports.unsold_pdf, a.title or BRAND, rows)
        docs.append((_raw(data), fname, f"❌ Unsold players — {len(rows)}"))
    except Exception as e:
        log.exception("unsold pdf failed")
        await say(bot, chat_id, f"⚠️ Couldn't make the unsold list: {nm(str(e) or type(e).__name__)}")
    if not docs:
        return

    async def send_all(target, strict=False):
        ok = False
        for k in range(0, len(docs), 10):  # one album per 10 files instead of one message per file
            chunk = docs[k:k + 10]
            for attempt in range(3):
                try:
                    if len(chunk) == 1:
                        raw, fname, cap = chunk[0]
                        await bot.send_document(target, io.BytesIO(raw), filename=fname, caption=fancy(cap),
                                                parse_mode=ParseMode.HTML, write_timeout=120, read_timeout=120)
                    else:
                        await bot.send_media_group(
                            target, [InputMediaDocument(io.BytesIO(raw), filename=fname, caption=fancy(cap),
                                                        parse_mode=ParseMode.HTML) for raw, fname, cap in chunk],
                            write_timeout=120, read_timeout=120)
                    ok = True
                    break
                except RetryAfter as e:  # Telegram says: slow down
                    await asyncio.sleep(float(e.retry_after) + 1)
                except TimedOut:
                    await asyncio.sleep(2)
                except Exception as e:
                    log.warning("pdf to %s failed: %s", target, e)
                    if strict:
                        return False
                    break
        return ok

    # (the PDFs are NOT posted in the group - DMs only)
    # who gets the DM copies: owner(s), auctioneer, every captain and vice-captain
    people, missed = {}, []
    for uid in set(OWNER_IDS) | {OWNER_ID, a.host} | {e.get("id") for e in a.co_hosts}:
        if uid:
            people[uid] = "owner / auctioneer"
    for t in a.teams.values():
        for uid, user, role in ((t.manager_id, t.manager_username, "captain"),
                                (t.vc_id, t.vc_username, "vice-captain")):
            if not user:
                continue
            if not uid:
                missed.append(f"{t.name}: @{user} (not seen in the group yet)")
            else:
                people.setdefault(uid, f"{t.name} {role}")
    await say(bot, chat_id, f"📤 Sending the PDFs in DM to <b>{len(people)}</b> people... this can take a minute.")
    for uid, label in people.items():
        if not await send_all(uid, strict=True):
            missed.append(f"{label} (hasn't started the bot in DM)")
        await asyncio.sleep(0.3)

    note = ("✅ <b>PDFs sent in DM!</b> 📄 Every team's squad + the unsold list → "
            "owner · auctioneer · all captains &amp; vice-captains.")
    if missed:
        note += ("\n\n⚠️ <b>Couldn't DM:</b>\n" + "\n".join("• " + nm(m) for m in missed)
                 + "\n💡 They must open the bot and press Start, then the host sends "
                   f"{cmd('end_auction')} again.")
    await say(bot, chat_id, note)


# ======================================================================
#  SETUP
# ======================================================================
# ======================================================================
#  AUCTION LOBBY: Player Registration + Auction / Only Auction
# ======================================================================
LOBBY_WIZ = ("lname", "lteams", "lsquad", "lretain", "lmode")
LOBBY_SHOWN: dict = {}  # chat_id -> text now on the lobby card


async def lobby_wizard(update: Update, ctx: ContextTypes.DEFAULT_TYPE, a: Auction, text: str):
    msg, chat_id = update.message, update.effective_chat.id
    num = int(text) if text.isdigit() else None
    if a.wiz == "lname":
        a.title = text[:40]
        return await wiz_ask(ctx.bot, chat_id, a, "lteams")
    if a.wiz == "lteams":
        if num is None or not 2 <= num <= 30:
            return await rep(msg, "🚫 Send a number from 2 to 30.")
        a.team_count = num
        return await wiz_ask(ctx.bot, chat_id, a, "lsquad")
    if a.wiz == "lsquad":
        if num is None or not 1 <= num <= 50:
            return await rep(msg, "🚫 Send a number from 1 to 50.")
        a.squad_size, a.max_set = num, True
        return await wiz_ask(ctx.bot, chat_id, a, "lretain")
    if a.wiz == "lretain":
        top = min(10, a.squad_size - 1)
        if num is None or not 0 <= num <= top:
            return await rep(msg, f"🚫 Send a number from 0 to {top}.")
        a.retentions = num
        if a.mode != "reg":
            return await open_lobby(ctx.bot, chat_id, a)
        a.wiz = "lmode"
        return await rep(msg, "📝 <b>HOW DO PLAYERS JOIN?</b>\n"
            f"<blockquote>✋ <b>Manual</b> — players send {cmd('register')} in this group.\n"
            f"⚡ <b>Auto + Manual</b> — new members are registered when they join, others send {cmd('register')}."
            "</blockquote>",
            reply_markup=Markup([
                [Btn("✋ " + sc("manual registration"), style="primary", callback_data="lm:manual")],
                [Btn("⚡ " + sc("auto add + manual"), style="success", callback_data="lm:auto")]]))


async def on_reg_mode(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    chat_id = q.message.chat.id
    a = AUCTIONS.get(chat_id)
    if not a or not is_host(a, q.from_user.id):
        return await q.answer(sc("🚫 only the host can choose."), show_alert=True)
    if a.wiz != "lmode":
        return await q.answer(sc("⌛ already chosen."), show_alert=True)
    await q.answer()
    a.reg_mode = q.data.split(":")[1]
    a.reg_open = a.reg_configured = True
    await edit_card(q.message, "✅ Registration: <b>"
                    + ("Auto add + Manual" if a.reg_mode == "auto" else "Manual") + "</b>")
    await open_lobby(ctx.bot, chat_id, a)


# ---------- the lobby card ----------
def retained_count(t: Team) -> int:
    return sum(1 for p, _ in t.squad if p.get("retained"))


def person_label(username: str, name: str = "", uid=None) -> str:
    return nm("@" + username) if username else nm(name or (f"ID {uid}" if uid else "—"))


def pool_people(a: Auction) -> list:
    seen, out = set(), []
    for p in list(a.players.values()) + [p for g in a.custom_groups.values() for p in g["players"]]:
        if reg_key(p) not in seen:
            seen.add(reg_key(p))
            out.append(p)
    return out


POOL_PAGE = 20          # players shown on one page of the lobby card
LOBBY_TAPS: dict = {}   # (chat_id, user_id, button) -> last tap time
LOBBY_PAGE: dict = {}   # chat_id -> player pool page now open (0 = first)


def pool_pages(a: Auction) -> int:
    return max(1, (len(pool_people(a)) + POOL_PAGE - 1) // POOL_PAGE)


def lobby_page(a: Auction, chat_id: int) -> int:
    """The open page, kept in range when players leave the pool."""
    return max(0, min(LOBBY_PAGE.get(chat_id, 0), pool_pages(a) - 1))


def lobby_text(a: Auction, page: int = 0, compact: bool = False) -> str:
    """compact = one line per team, no retained list (used when the card is a picture caption)."""
    caps = sum(1 for t in a.teams.values() if t.manager_username or t.manager_id)
    kind = ("📝 Registration (" + ("auto + manual" if a.reg_mode == "auto" else "manual") + ")"
            if a.mode == "reg" else "🔨 Only Auction")
    teams = []
    for n, t in enumerate(a.teams.values(), 1):
        cap = person_label(t.manager_username, t.manager_name, t.manager_id)
        vc = person_label(t.vc_username, t.vc_name, t.vc_id)
        kept = [person_label(p.get("username"), p.get("name")) for p, _ in t.squad
                if p.get("retained") and not same_player(p, t.vc_username, t.vc_id)]
        head = f"<b>{n}. {nm(t.name)}</b> · <code>{html.escape(t.code)}</code>"
        if compact:
            row = f"{head} · 👑 {cap}" + (f" 🎖 {vc}" if (t.vc_username or t.vc_id) else "")
        else:
            row = f"{head}\n   ├ 👑 {cap}\n   └ 🎖 {vc}"
            if kept:
                row += "\n   🔒 " + ", ".join(kept)
        teams.append(row)
    pool = pool_people(a)
    pages = pool_pages(a)
    start = page * POOL_PAGE
    names = "\n".join(f"{n}. {pool_label(p)}"
                      for n, p in enumerate(pool[start:start + POOL_PAGE], start + 1))
    page_tag = f" · page {page + 1}/{pages}" if pages > 1 else ""
    filled = round(8 * min(len(a.teams) / max(a.team_count, 1), 1))
    how = ""
    if a.mode == "reg":
        how = (f"\n\n✨ <b>Want to play?</b> Tap <b>Enter as Player</b> or send {cmd('register')}"
               if a.reg_open else "\n\n🔒 <b>Registration is closed</b>")
    todo = []
    if len(a.teams) < a.team_count:
        todo.append(f"{a.team_count - len(a.teams)} team(s)")
    if caps < a.team_count:
        todo.append(f"{a.team_count - caps} captain(s)")
    if not pool:
        todo.append("players")
    status = "⏳ Waiting for " + ", ".join(todo) if todo else "🟢 <b>All set — ready to start!</b>"
    return (f"🏏 <b>MATRIX AUCTION ROOM</b> 🏏\n🏆 <b>{nm(a.title)}</b>\n<i>{kind}</i>\n{status}\n{DIV}\n"
            f"⚙️ <b>RULES</b>\n"
            f"<blockquote>💰 Purse ➳ <b>{a.budget}</b>\n💎 Base Price ➳ <b>{a.default_base}</b>\n"
            f"👥 Squad Size ➳ <b>{a.squad_size}</b>\n🔒 Retentions ➳ <b>{a.retentions}</b></blockquote>\n"
            f"🏟 <b>TEAMS {len(a.teams)}/{a.team_count}</b>  {'▰' * filled}{'▱' * (8 - filled)}\n"
            f"<blockquote>{chr(10).join(teams) or '<i>No teams yet</i>'}</blockquote>\n"
            f"🧢 <b>PLAYER POOL · {len(pool)}</b>{page_tag}\n"
            f"{names or '<i>Be the first to join!</i>'}"
            f"{how}")


def _vis_len(text: str) -> int:
    """Length Telegram counts for a message / caption (visible text, UTF-16 units)."""
    s = html.unescape(re.sub(r"<[^>]*>", "", fancy(text)))
    return len(s.encode("utf-16-le")) // 2


def lobby_fit(a: Auction, media: bool = False, page: int = 0):
    """The card for one pool page. As a picture caption the limit is 1024, so the team rows get
    compact if needed; returns None if even that doesn't fit. Every page is measured, so turning
    pages never switches the card between picture and text."""
    cap = 1000 if media else 4000
    for compact in (False, True):
        texts = [lobby_text(a, n, compact) for n in range(pool_pages(a))]
        if all(_vis_len(t) <= cap for t in texts):
            return texts[page]
    return None if media else texts[page]


def lobby_keyboard(a: Auction, page: int = 0):
    rows = []
    if a.mode == "reg" and a.reg_open:
        rows.append([Btn("🏏 " + sc("enter as player"), style="success", callback_data="lb:join")])
    if a.mode == "reg" and a.reg_open:
        rows.append([Btn("🚪 " + sc("leave"), style="danger", callback_data="lb:leave")])
    pages = pool_pages(a)
    if pages > 1:
        rows.append([Btn("⬅️ " + sc("prev"), callback_data=f"lb:pg:{(page - 1) % pages}"),
                     Btn(f"{page + 1}/{pages}", callback_data=f"lb:pg:{page}"),
                     Btn(sc("next") + " ➡️", callback_data=f"lb:pg:{(page + 1) % pages}")])
    rows.append([Btn("▶️ " + sc("start auction"), style="primary", callback_data="lb:start"),
                 Btn("🔄 " + sc("refresh"), style="primary", callback_data="lb:ref")])
    rows.append([Btn("✖️ " + sc("cancel auction"), style="danger", callback_data="lb:cancel")])
    return Markup(rows)


LOBBY_REPOST = 3600  # seconds: a fresh lobby card replaces the old one this often


async def post_lobby(bot, chat_id: int, a: Auction):
    """Send a new lobby card, pin it, then delete the previous one."""
    old = a.lobby_id
    a.lobby_at = time.time()  # set first: a failed send is retried next hour, not every 5 s
    page = lobby_page(a, chat_id)
    text = lobby_fit(a, True, page) if find_media("lobby", chat_id) else None
    m, sent = None, False
    if text:  # picture saved with /addfile lobby: the card is the picture with the text as caption
        m, sent = await send_media(bot, chat_id, "lobby", text, reply_markup=lobby_keyboard(a, page), strict=True)
    if not m:
        text = lobby_fit(a, page=page)
        m = await say(bot, chat_id, text, reply_markup=lobby_keyboard(a, page))
    a.lobby_media = sent
    a.lobby_id, LOBBY_SHOWN[chat_id] = m.message_id, text
    try:
        await bot.pin_chat_message(chat_id, m.message_id, disable_notification=True)
    except Exception as e:
        log.info("could not pin the lobby: %s", e)
    if old and old != m.message_id:
        try:
            await bot.delete_message(chat_id, old)
        except Exception as e:
            log.info("could not delete the old lobby: %s", e)
    save_auctions(force=True)


async def open_lobby(bot, chat_id: int, a: Auction):
    a.wiz = ""
    await post_lobby(bot, chat_id, a)
    await say(bot, chat_id,
        "📋 <b>NEXT STEPS</b>\n"
        f"👑 {cmd('addauccap')} [Team_Name] [@Captain or User_ID]\n"
        f"🔒 {cmd('retain')} [Team_Code] [@Player or User_ID] — the 1st one becomes VC\n"
        + (f"📦 Add players: {cmd('addset')} or {cmd('addaucpool')} [@Username]\n" if a.mode != "reg" else "")
        + f"▶️ {cmd('startauction')} when ready")


async def update_lobby(bot, chat_id: int):
    """Redraw the lobby card if anything on it changed."""
    a = AUCTIONS.get(chat_id)
    if not a or not a.lobby_id:
        return
    live = a.status == "lobby"
    page = lobby_page(a, chat_id)
    text = lobby_fit(a, a.lobby_media, page)
    if text is None:  # the picture caption (1024 chars) can't hold the card any more
        if live:
            return await post_lobby(bot, chat_id, a)  # re-post it as a plain text card
        try:  # auction started: just take the buttons off
            await bot.edit_message_reply_markup(chat_id, a.lobby_id, reply_markup=None)
        except Exception as e:
            log.info("lobby buttons not removed: %s", e)
        a.lobby_id = None
        return
    if live and LOBBY_SHOWN.get(chat_id) == text:
        return
    try:
        if a.lobby_media:
            await bot.edit_message_caption(chat_id=chat_id, message_id=a.lobby_id,
                                           caption=fancy(text), parse_mode=ParseMode.HTML,
                                           reply_markup=lobby_keyboard(a, page) if live else None)
        else:
            await bot.edit_message_text(fancy(text), chat_id=chat_id, message_id=a.lobby_id,
                                        parse_mode=ParseMode.HTML,
                                        reply_markup=lobby_keyboard(a, page) if live else None)
    except Exception as e:
        if "not modified" not in str(e).lower():
            log.info("lobby update failed: %s", e)
            return
    LOBBY_SHOWN[chat_id] = text
    if not live:
        a.lobby_id = None


async def _lobby_job(ctx: ContextTypes.DEFAULT_TYPE):
    for chat_id, a in list(AUCTIONS.items()):
        try:
            if a.status == "lobby" and a.lobby_id and time.time() - a.lobby_at >= LOBBY_REPOST:
                await post_lobby(ctx.bot, chat_id, a)
            else:
                await update_lobby(ctx.bot, chat_id)
        except Exception as e:  # one group failing must not stop the others
            log.warning("lobby job failed in %s: %s", chat_id, e)


async def on_lobby(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    chat, user, key = q.message.chat, q.from_user, q.data.split(":")[1]
    a = AUCTIONS.get(chat.id)
    if not a or a.status != "lobby":
        return await q.answer(sc("⌛ this lobby is closed."), show_alert=True)
    if key == "join":
        ok, text = await lobby_join(ctx.bot, chat.id, user)
        await q.answer(re.sub(r"<[^>]+>|[\x01\x02]", "", text)[:190], show_alert=True)
        return await update_lobby(ctx.bot, chat.id)
    if key == "leave":
        now = time.time()
        if now - LOBBY_TAPS.get((chat.id, user.id, key), 0) < 30:  # stops button spam
            return await q.answer(sc("⏳ wait a few seconds."))
        LOBBY_TAPS[(chat.id, user.id, key)] = now
        await q.answer()
        fake = types.SimpleNamespace(effective_chat=chat, effective_user=user, message=q.message)
        await unregister(fake, ArgCtx(ctx, []))
        return await update_lobby(ctx.bot, chat.id)
    if key == "pg":  # anyone can turn the player pool pages
        LOBBY_PAGE[chat.id] = int(q.data.split(":")[2])
        await q.answer()
        return await update_lobby(ctx.bot, chat.id)
    if key == "ref":
        await q.answer(sc("🔄 refreshed"))
        await fill_names(ctx.bot, chat.id, a)
        return await update_lobby(ctx.bot, chat.id)
    if not (is_host(a, user.id) or (key == "cancel" and is_sudo(user.id))):
        return await q.answer(sc("🚫 only the host can do that."), show_alert=True)
    await q.answer()
    fake = types.SimpleNamespace(effective_chat=chat, effective_user=user, message=q.message)
    fn = startauction if key == "start" else cancel
    await fn(fake, ArgCtx(ctx, []))


# ---------- pool: register / unregister / auto add ----------
def is_locked(a: Auction, username: str, uid) -> bool:
    """Already part of a team (captain, vice-captain or retained): never in the player pool."""
    return bool(who_has(a, username, uid)[0]) or any(
        same_player(p, username, uid) for t in a.teams.values() for p, _ in t.squad)


def drop_from_pool(a: Auction, username: str, uid) -> bool:
    found = False
    for k, r in list(a.players.items()):
        if same_player(r, username, uid):
            a.players.pop(k)
            found = True
    for g in a.custom_groups.values():
        keep = [p for p in g["players"] if not same_player(p, username, uid)]
        if len(keep) != len(g["players"]):
            g["players"], found = keep, True
    if found:
        refresh_custom(a)
        sync_reg_sets(a)
    return found


async def lobby_join(bot, chat_id: int, user):
    """(added?, message) - put this Telegram user in the player pool."""
    a = AUCTIONS.get(chat_id)
    if not a or a.status != "lobby" or a.mode != "reg" or not a.reg_open:
        return False, "🔒 Registration isn't open."
    remember_user(chat_id, user)
    un = user.username or ""
    if is_locked(a, un, user.id):
        return False, "🚫 You're already in a team."
    if any(same_player(p, un, user.id) for p in pool_people(a)):
        return False, "✅ You're already registered."
    r = {"uid": user.id, "username": un, "name": (user.full_name or "Player")[:40],
         "role": "PL", "base": None, "note": ""}
    a.players[user.id] = r
    sync_reg_sets(a)
    save_auctions()
    try:
        await send_reg_log(bot, a, user, r, False)
    except Exception as e:
        log.info("reg log failed: %s", e)
    return True, f"✅ {nm(r['name'])} registered for the auction!"


async def staff_register(update: Update, ctx: ContextTypes.DEFAULT_TYPE, a: Auction, staff: bool):
    """/register [@Username | User_ID] (or reply) - the auctioneer / sudo user registers a player."""
    msg, chat_id = update.message, update.effective_chat.id
    if not staff:
        return await rep(msg, f"🚫 Only the <b>auctioneer</b> can register others. Send just {cmd('register')}.")
    if a.status != "lobby":
        return await rep(msg, f"🚫 The auction has started. Use {cmd('addaucpool')} [@Username].")
    tgt = live_target(update, ctx)
    if not tgt:
        return await rep(msg, f"✍️ Usage: {cmd('register')} [@Username or User_ID]")
    un, uid, full = tgt
    if un and not uid:
        uid, full = SEEN.get(chat_id, {}).get(un.lower(), (None, full))
    elif uid and not full:
        try:
            u = (await ctx.bot.get_chat_member(chat_id, uid)).user
            un, full = u.username or "", u.full_name
        except Exception:
            pass
    who = person_label(un, full, uid)
    if is_locked(a, un, uid):
        return await rep(msg, f"🚫 {who} is already in a team.")
    if any(same_player(p, un, uid) for p in pool_people(a)):
        return await rep(msg, f"✅ {who} is already registered.")
    a.players[uid or "u:" + un.lower()] = {"uid": uid, "username": un, "name": (full or un or f"ID {uid}")[:40],
                                          "role": "PL", "base": None, "note": ""}
    sync_reg_sets(a)
    save_auctions(force=True)
    await update_lobby(ctx.bot, chat_id)
    await rep(msg, f"✅ {who} registered. 👥 Pool: <b>{len(pool_people(a))}</b>")


async def auto_register(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    chat_id = update.effective_chat.id
    a = AUCTIONS.get(chat_id)
    if not a or a.mode != "reg" or a.reg_mode != "auto" or a.status != "lobby" or not a.reg_open:
        return
    added = []
    for u in update.message.new_chat_members:
        if not u.is_bot and (await lobby_join(ctx.bot, chat_id, u))[0]:
            added.append(nm(u.full_name))
    if added:
        await rep(update.message, f"⚡ <b>Auto registered:</b> {', '.join(added)}\n"
                                  f"Don't want to play? Send {cmd('unregister')}")


async def unregister(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/unregister (yourself) · /unregister @Username|User_ID (auctioneer / sudo)."""
    msg, chat, user = update.message, update.effective_chat, update.effective_user
    private = chat.type == "private"
    here = AUCTIONS.get(chat.id)
    staff = bool(here) and (is_host(here, user.id) or is_sudo(user.id))
    target = (user.username or "", user.id)
    if ctx.args or (staff and msg.reply_to_message):
        tgt = live_target(update, ctx)
        if not tgt:
            return await rep(msg, f"🗑 Usage: {cmd('unregister')} [@Username or User_ID]")
        other = tgt[:2]
        mine = other[1] == user.id or (other[0] and other[0].lower() == (user.username or "").lower())
        if not (staff or mine):
            return await rep(msg, "🚫 Only the <b>auctioneer</b> or a <b>sudo user</b> can remove others.")
        target = other
    chats = [c for c, a in AUCTIONS.items() if a.status == "lobby" and (private or c == chat.id)]
    done = [c for c in chats if drop_from_pool(AUCTIONS[c], *target)]
    if not done:
        if here and here.status != "lobby":
            return await rep(msg, "🚫 The auction has already started.")
        return await rep(msg, "🤷 Not found in the player pool.")
    save_auctions(force=True)
    for c in done:
        await update_lobby(ctx.bot, c)
    who = person_label(target[0], "", target[1])
    await rep(msg, f"🗑 {who} removed from the auction lobby.")


# ---------- captains and retentions ----------
async def team_person(update: Update, ctx: ContextTypes.DEFAULT_TYPE, command: str, hint: str):
    """(text before the person, (username, uid, name)) or None after replying with the usage."""
    args = list(ctx.args or [])
    reply = update.message.reply_to_message
    person_tok = []
    if args and (args[-1].startswith("@") or (args[-1].isdigit() and len(args[-1]) >= 5) or not reply):
        person_tok = [args.pop()]
    person = await captain_person(update, ctx, person_tok) if args else None
    if isinstance(person, str):
        await rep(update.message, person.replace("captain", "player"))
        return None
    if not person:
        await rep(update.message, f"✍️ {cmd(command)} {hint} [@Username or User_ID]\n"
                                  "(or reply to the person's message)")
        return None
    return " ".join(args), person


async def addauccap(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/addauccap [Team_Name] [@Captain | User_ID] - creates the team if needed and sets its captain."""
    a = await host_auction(update, sudo_ok=True)
    if not a:
        return
    got = await team_person(update, ctx, "addauccap", "[Team_Name]")
    if not got:
        return
    raw, (user, uid, name) = got
    title = re.sub(r"[^\w \-'.&]", "", re.sub(r"[\s_]+", " ", raw)).strip()[:30]
    if not title:
        return await rep(update.message, "🚫 Send a team name.")
    t = resolve_team(a, title)
    if t and (t.manager_username or t.manager_id):
        return await rep(update.message,
            f"🚫 <b>{nm(t.name)}</b> already has a captain. Change it with {cmd('auccap')} {nm(t.code)} @Username")
    if is_locked(a, user, uid):
        return await rep(update.message, "🚫 That person is already in a team.")
    if not t:
        if a.team_count and len(a.teams) >= a.team_count:
            return await rep(update.message,
                f"🚫 All <b>{a.team_count}</b> teams are added. {cmd('editauc')} teams [number] for more.")
        t = Team(name=title, budget=a.budget)
        t.code = make_code(a.teams.values(), title)
        a.teams[tkey(title)] = t
    t.manager_username, t.manager_id, t.manager_name = user, uid, name
    drop_from_pool(a, user, uid)
    save_auctions(force=True)
    await update_lobby(ctx.bot, update.effective_chat.id)
    await rep(update.message,
        f"👑 {person_label(user, name, uid)} is captain of <b>{nm(t.name)}</b> "
        f"(<code>{html.escape(t.code)}</code>)\n👥 Teams: <b>{len(a.teams)}/{a.team_count or '?'}</b>")


async def retain(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/retain [Team_Code] [@Player | User_ID] - the 1st retention becomes the vice-captain."""
    a = await host_auction(update, sudo_ok=True)
    if not a:
        return
    if not a.retentions:
        return await rep(update.message, f"🚫 Retentions are off. Turn them on: {cmd('editauc')} retain [number]")
    got = await team_person(update, ctx, "retain", "[Team_Code]")
    if not got:
        return
    code, (user, uid, name) = got
    t = resolve_team(a, code)
    if not t:
        return await rep(update.message, f"🚫 No such team. See {cmd('teams')}.")
    if retained_count(t) >= a.retentions:
        return await rep(update.message, f"🚫 <b>{nm(t.name)}</b> already used all {a.retentions} retention(s).")
    if len(t.squad) >= a.squad_size:
        return await rep(update.message, "🚫 That squad is full.")
    other, role = who_has(a, user, uid)
    if (other and (other is not t or role == "manager")) or any(
            same_player(p, user, uid) for x in a.teams.values() for p, _ in x.squad):
        return await rep(update.message, "🚫 That person is already in a team.")
    known = next((p for p in pool_people(a) if same_player(p, user, uid)), {})
    uid = uid or known.get("uid")
    user = user or known.get("username", "")
    name = name or known.get("name") or user or f"ID {uid}"
    first = not retained_count(t)
    old_vc = person_label(t.vc_username, t.vc_name) if (t.vc_username or t.vc_id) else ""
    new_id = 1 + max([p.get("id", 0) for x in a.teams.values() for p, _ in x.squad] + [100000])
    t.squad.append(({"id": new_id, "uid": uid, "username": user, "name": name[:40], "role": "PL",
                     "base": 0, "note": "", "retained": True}, 0))
    if first:
        t.vc_username, t.vc_id, t.vc_name = user, uid, name
    drop_from_pool(a, user, uid)
    save_auctions(force=True)
    await update_lobby(ctx.bot, update.effective_chat.id)
    note = " as <b>Vice-Captain</b> 🎖" if first else " 🔒"
    if first and old_vc:
        note += f" (replaces {old_vc})"
    await rep(update.message,
        f"✅ <b>{nm(t.name)}</b> retained {person_label(user, name, uid)}{note}\n"
        f"🔒 Retentions: <b>{retained_count(t)}/{a.retentions}</b>")


async def unretain(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/unretain [Team_Code] [@Player | User_ID] - undo a retention."""
    a = await host_auction(update, sudo_ok=True)
    if not a:
        return
    got = await team_person(update, ctx, "unretain", "[Team_Code]")
    if not got:
        return
    code, (user, uid, _name) = got
    t = resolve_team(a, code)
    hit = next((i for i, (p, _) in enumerate(t.squad)
                if p.get("retained") and same_player(p, user, uid)), None) if t else None
    if hit is None:
        return await rep(update.message, "🤷 That player isn't retained by that team.")
    p, _ = t.squad.pop(hit)
    if same_player(p, t.vc_username, t.vc_id):  # the next retention moves up to VC
        nxt = next((q for q, _ in t.squad if q.get("retained")), {})
        t.vc_username, t.vc_id, t.vc_name = nxt.get("username", ""), nxt.get("uid"), nxt.get("name", "")
    save_auctions(force=True)
    await update_lobby(ctx.bot, update.effective_chat.id)
    await rep(update.message, f"🗑 Retention removed. They can {cmd('register')} again to enter the pool.")


# ======================================================================
#  HOOKS FOR THE CRICKET BOT (one bot, one token: auction is a mode)
# ======================================================================
def active_auction(chat_id: int):
    """The running / lobby auction of this chat, or None (finished ones don't count)."""
    a = AUCTIONS.get(chat_id)
    return a if a and a.status != "finished" else None


WIZ_ASK = {
    "lname": ("🏆 <b>TOURNAMENT NAME</b>", "Send the name of your tournament."),
    "lteams": ("🏟 <b>NUMBER OF TEAMS</b>", "How many teams will play? (2-30)"),
    "lsquad": ("👥 <b>SQUAD SIZE</b>", "Players per team, retentions included, captain not counted (1-50)."),
    "lretain": ("🔒 <b>RETENTIONS PER TEAM</b>",
                "How many players can each team retain, excluding the captain? Send 0 for none."),
    "name": ("🏆 <b>TOURNAMENT NAME</b>", "Send the name of your tournament."),
    "regname": ("🏆 <b>TOURNAMENT NAME</b>", "Send the name of the tournament players are registering for."),
    "reggroup": ("👥 <b>TOURNAMENT GROUP ID</b>",
                 "Send the tournament group's id (e.g. -1001234567890) or @username, or <b>here</b> for this group. "
                 "Add me to it first. Private group? Add the invite link after the id. Send <b>-</b> to skip."),
    "regchannel": ("📢 <b>TOURNAMENT CHANNEL ID</b>",
                   "Send the tournament channel's id (e.g. -1001234567890) or @username. "
                   "Make me an admin there first. Send <b>-</b> to skip."),
    "teams": ("🏟 <b>NUMBER OF TEAMS</b>", "How many teams will play? (2-30)"),
    "regteams": ("🏟 <b>NUMBER OF TEAMS</b>",
                 "How many teams will play in the auction? (2-30) — player registration opens right after this."),
    "purse": ("💰 <b>PURSE</b>", "Points every team gets to spend, e.g. 100"),
    "base": ("<b>BASE PRICE</b>", "Base price of each player, e.g. 1 (a set line with its own base keeps it)"),
    "min": ("👥 <b>MINIMUM PLAYERS PER TEAM</b>", "The fewest players a team must have, e.g. 4"),
    "max": ("👥 <b>MAXIMUM PLAYERS PER TEAM</b>", "The most players a team can buy, e.g. 6"),
    "order": ("🔀 <b>SET ORDER</b>",
              "In which order should the sets be auctioned? Send every set number once, e.g. "
              "<b>2,5,4,1,3</b>. Send <b>-</b> to keep the order they were added."),
}


async def wiz_ask(bot, chat_id, a: Auction, step: str, banner: bool = False):
    a.wiz = step
    title, how = WIZ_ASK[step]
    if step == "order":  # show the numbered sets to choose from
        for label, sets in (("📋 Registered players", a.reg_sets), ("🧩 Added sets", a.custom_sets)):
            if sets:
                how += (f"\n\n<b>{label}</b>\n<blockquote>"
                        + "\n".join(f"<b>{i}.</b> {nm(x['name'])} · {x['total']} players"
                                    for i, x in enumerate(sets, 1)) + "</blockquote>")
    text = f"{title}\n{how}\n<i>(send your answer in this chat · send “cancel” to stop)</i>"
    if banner:
        return await send_media(bot, chat_id, "welcome",
                                f"🏏 <b>{nm(BRAND)}</b> · AUCTION SETUP 🏆\n\n{text}")
    await say(bot, chat_id, text)


def flow_text(a: Auction) -> str:
    reg = (f"📝 Player registration is <b>open</b> — players land in the sets live ({cmd('auctionsets')}). "
           f"Close it with {cmd('closereg')}" if a.reg_open
           else f"📝 Players: {cmd('openreg')} — they join the sets live as they register "
                f"(or {cmd('addset')} to add sets by hand)")
    return (f"✅ <b>SETUP SAVED</b> — {nm(a.title)}\n"
            f"🏟 Teams: <b>{a.team_count}</b>\n\n"
            "📋 <b>NEXT STEPS</b>\n"
            f"1️⃣ {reg}\n"
            f"2️⃣ Add the teams any time: {cmd('addaucteam')} [Team_Name]\n"
            f"3️⃣ Then each captain: {cmd('addcap')} [Team_Code] [@Username / User_ID] — or reply to his message "
            f"with {cmd('addcap')} [Team_Code]\n"
            f"4️⃣ Vice-captains (optional): {cmd('addvc')} [Team_Code] [@Username]\n"
            f"5️⃣ After the players are added: {cmd('next')} — I ask the purse, base price, min / max players and the set order\n"
            f"6️⃣ Start: {cmd('startauction')} (cricket games keep working until then)\n\n"
            f"⚙️ Change anything later (base price, gap, timer...): {cmd('editauc')}")


def top_base(a: Auction) -> int:
    return max([p.get("base") or 0 for g in a.custom_groups.values() for p in g["players"]]
               + [p.get("base") or 0 for p in a.players.values()] + [1])


async def after_pre(ctx: ContextTypes.DEFAULT_TYPE, chat_id: int, a: Auction):
    """Ask the next purse / base / max / min question, or start the auction when all are answered."""
    step = next_pre(a)
    if step:
        return await wiz_ask(ctx.bot, chat_id, a, step)
    a.wiz = ""
    if a.start_after_wiz:
        a.start_after_wiz = False
        return await proceed_start(ctx, chat_id, list(a.start_args))
    await say(ctx.bot, chat_id,
              f"✅ <b>AUCTION SETTINGS SAVED</b>\n{DIV}\n"
              f"<blockquote>💰 Purse ➳ <b>{a.budget}</b>\n"
              f"Base Price ➳ <b>{a.default_base}</b>\n"
              f"👥 Players per team ➳ <b>{a.min_players}–{a.squad_size}</b>\n"
              f"🔀 Set order ➳ <b>{' → '.join(map(str, a.set_order)) if a.set_order else 'as added'}</b>"
              f"</blockquote>\n🚀 Send {cmd('startauction')} when you are ready.")


async def wizard_input(update: Update, ctx: ContextTypes.DEFAULT_TYPE, a: Auction):
    msg, chat_id = update.message, update.effective_chat.id
    text = msg.text.strip()
    if await reg_wizard_input(update, ctx, a):
        return
    if a.wiz in LOBBY_WIZ and text.lower() not in ("cancel", "stop"):
        return await lobby_wizard(update, ctx, a, text)
    if text.lower() in ("cancel", "stop"):
        if a.wiz in PRE_STEPS:  # only the pre-start questions stop: teams and sets stay
            a.wiz, a.start_after_wiz = "", False
            return await rep(msg, f"🛑 Cancelled. Teams and sets are safe — send {cmd('startauction')} when ready.")
        AUCTIONS.pop(chat_id, None)
        return await rep(msg, "🛑 Auction setup cancelled.")
    num = int(text) if text.isdigit() else None
    if a.wiz == "name":
        a.title = text[:40]
        await rep(msg, f"✅ Tournament: <b>{nm(a.title)}</b>")
        return await wiz_ask(ctx.bot, chat_id, a, "teams")
    if a.wiz == "teams":
        if num is None or not 2 <= num <= 30:
            return await rep(msg, "🚫 Send a number from 2 to 30.")
        a.team_count, a.wiz = num, ""
        await rep(msg, f"✅ Teams: <b>{num}</b>")
        return await send_media(ctx.bot, chat_id, "sets", flow_text(a))
    if a.wiz == "purse":
        if num is None or not max(1, top_base(a)) <= num <= 100000:
            return await rep(msg, f"🚫 Send a number from {max(1, top_base(a))} to 100000.")
        a.budget, a.purse_set = num, True
        for t in a.teams.values():
            t.budget = num
        await rep(msg, f"✅ Purse: <b>{num}</b> points per team")
        return await after_pre(ctx, chat_id, a)
    if a.wiz == "base":
        if num is None or not 1 <= num <= a.budget:
            return await rep(msg, f"🚫 Send a number from 1 to {a.budget} (the purse).")
        a.default_base, a.base_set = num, True
        await rep(msg, f"✅ Base price: <b>{num}</b>")
        return await after_pre(ctx, chat_id, a)
    if a.wiz == "min":
        top = a.squad_size if a.max_set else 50
        if num is None or not 1 <= num <= top:
            return await rep(msg, f"🚫 Send a number from 1 to {top}.")
        a.min_players, a.min_set = num, True
        await rep(msg, f"✅ Minimum players per team: <b>{num}</b>")
        return await after_pre(ctx, chat_id, a)
    if a.wiz == "max":
        low = a.min_players or 1
        if num is None or not low <= num <= 50:
            return await rep(msg, f"🚫 Send a number from {low} to 50 (not below the minimum).")
        a.squad_size, a.max_set = num, True
        await rep(msg, f"✅ Maximum players per team: <b>{num}</b>")
        return await after_pre(ctx, chat_id, a)
    if a.wiz == "order":
        if text in ("-", "skip"):
            a.set_order, a.order_set = [], True
            await rep(msg, "✅ Set order: <b>as added</b>")
            return await after_pre(ctx, chat_id, a)
        order = [int(x) for x in re.findall(r"\d+", text)]
        if not any(sorted(order) == list(range(1, n + 1)) for n in pool_counts(a)):
            n = max(pool_counts(a))
            return await rep(msg, f"🚫 Send each set number from 1 to {n} exactly once, "
                                  f"e.g. <b>{','.join(str(i) for i in range(n, 0, -1))}</b>.")
        a.set_order, a.order_set = order, True
        await rep(msg, f"✅ Set order: <b>{' → '.join(map(str, order))}</b>")
        return await after_pre(ctx, chat_id, a)


async def edit_card(msg, text: str, kb=None):
    """Edit a menu card whether it is a photo / video (caption) or a plain text message."""
    text = fancy(text)
    try:
        if msg.photo or msg.video or msg.animation or msg.document:
            await msg.edit_caption(caption=text, parse_mode=ParseMode.HTML, reply_markup=kb)
        else:
            await msg.edit_text(text, parse_mode=ParseMode.HTML, reply_markup=kb)
        return True
    except Exception as e:
        log.info("card edit failed: %s", e)
        return False


async def open_from_menu(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """The Auction button of the group /start menu: shows the Become Auctioneer card."""
    q = update.callback_query
    chat, user = q.message.chat, q.from_user
    if chat.type == "private":
        return await q.answer("Use the Auction button inside your group.", show_alert=True)
    if not is_sudo(user.id):
        return await q.answer("No access. Only the owner and sudo users can run auctions.",
                              show_alert=True)
    old = active_auction(chat.id)
    if old and old.status == "running":
        return await q.answer("An auction is running here. Use /cancelauc first.", show_alert=True)
    await q.answer()
    card, kb = mode_card()
    if not await edit_card(q.message, card, kb):
        await send_media(ctx.bot, chat.id, "welcome", card, reply_markup=kb)


def mode_card():
    """The two auction types: every way of setting up a new auction starts here."""
    kb = Markup([
        [Btn("📝 " + sc("player registration + auction"), style="success", callback_data="aucb:reg")],
        [Btn("🔨 " + sc("only auction"), style="primary", callback_data="aucb:only")]])
    card = ("🔨 <b>AUCTION MODE</b>\n"
            f"{DIV}\n"
            "<blockquote>📝 <b>Player Registration + Auction</b> — players sign up, then bidding.\n"
            "🔨 <b>Only Auction</b> — you add the players yourself.</blockquote>\n"
            "👇 <b>Choose one</b>")
    return card, kb


async def on_become(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Become Auctioneer button: creates the auction, then asks the tournament name."""
    q = update.callback_query
    chat, user = q.message.chat, q.from_user
    if chat.type == "private":
        return await q.answer("Use this inside your group.", show_alert=True)
    if not is_sudo(user.id):
        return await q.answer("No access. Only the owner and sudo users can run auctions.",
                              show_alert=True)
    old = active_auction(chat.id)
    if old and old.status == "running":
        return await q.answer("An auction is running here. Use /cancelauc first.", show_alert=True)
    if old and old.host != user.id and not is_owner(user.id):
        return await q.answer("Another auctioneer already set this group up.", show_alert=True)
    if q.data == "aucb:become":  # an old button: show the two choices
        return await open_from_menu(update, ctx)
    a = AUCTIONS[chat.id] = Auction(host=user.id, host_name=user.full_name, wiz_user=user.id,
                                    mode=q.data.split(":")[1])
    await q.answer("✅ You are now the Auctioneer!", show_alert=True)
    await edit_card(q.message,
                    f"🔨 <b>AUCTIONEER</b> ➳ {nm(user.full_name)}\n{DIV}\n"
                    "🏆 Let's set up your auction 👇")
    await wiz_ask(ctx.bot, chat.id, a, "lname")  # name -> teams -> squad -> retentions -> lobby


async def backtoreg(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/backtoreg - host: undo /startauction, back to the lobby with registration open."""
    chat_id = update.effective_chat.id
    a = await group_auction(update)
    if not a:
        return
    if not is_host(a, update.effective_user.id):
        return await rep(update.message, "🚫 Only the <b>host</b> can do that.")
    if a.status == "finished":
        return await rep(update.message, "🚫 The auction is already over.")
    for n in ("lot", "next"):
        cancel_jobs(ctx, f"{n}-{chat_id}")
    if a.pin_id:
        try:
            await ctx.bot.unpin_chat_message(chat_id, a.pin_id)
        except Exception:
            pass
        a.pin_id = None
    for t in a.teams.values():  # refund sold players, keep retentions
        keep = []
        for p, price in t.squad:
            if p.get("retained"):
                keep.append((p, price))
            else:
                t.budget += price
        t.squad = keep
    a.status, a.current, a.msg_id = "lobby", None, None
    a.bid, a.bidder, a.bidder_by = 0, None, ""
    a.sets, a.set_idx, a.unsold, a.feed = [], 0, [], []
    a.sets_done, a.unsold_round, a.paused = False, 0, False
    a.wiz, a.start_after_wiz, a.ended_early = "", False, False
    a.reg_open, a.reg_close_at = True, 0.0
    sync_reg_sets(a)
    save_auctions(force=True)
    await rep(update.message, "↩️ <b>Back to registration.</b> Sales were refunded, registered players and teams are kept.")
    await post_lobby(ctx.bot, chat_id, a)


def register(app: Application, owner_ids, in_auction_chat, media_lookup=None, game_busy=None,
             stats_lookup=None):
    """Add every auction handler to the cricket bot's Application.
    The commands both bots use (/join /teams /addfile /delfile /start) are NOT added here:
    the cricket bot routes them (see in_auction_chat)."""
    global OWNER_ID, EXT_MEDIA, GAME_BUSY, STATS_LOOKUP
    STATS_LOOKUP = stats_lookup
    EXT_MEDIA = media_lookup
    if game_busy is None:  # bot.py didn't pass one: look at its running matches directly
        def game_busy(cid):
            m = sys.modules.get("__main__")
            return bool(m and (cid in getattr(m, "games", {}) or cid in getattr(m, "tgames", {})))
    GAME_BUSY = game_busy
    OWNER_IDS.update(owner_ids)
    OWNER_ID = min(OWNER_IDS) if OWNER_IDS else 0
    private = filters.ChatType.PRIVATE
    app.add_handler(TypeHandler(Update, sudo_bind), group=-1)  # link sudo @usernames to ids
    load_auctions(app)  # bring back set-up auctions / registrations after a restart
    if app.job_queue:   # catch-all: every change (teams, settings, sets...) is saved within 10 s
        app.job_queue.run_repeating(_autosave, interval=10, first=10, name="auction-autosave")

    app.add_handler(CommandHandler("start", players_dm, filters=private & filters.Regex(r"^/start\s+pl_-?\d+")))
    app.add_handler(ConversationHandler(
        entry_points=[CommandHandler("start", start_payload,
                                     filters=private & filters.Regex(r"^/start\s+(reg_-?\d+|register)\b")),
                      CommandHandler("register", register_cmd),  # DM and the tournament group
                      CallbackQueryHandler(reg_edit, pattern=r"^reg:edit:"),
                      CallbackQueryHandler(register_cmd, pattern=r"^reg:start$"),
                      CallbackQueryHandler(reg_pick, pattern=r"^reg:pick:"),
                      CallbackQueryHandler(reg_check, pattern=r"^reg:check:")],
        states={
            USERNAME: [CallbackQueryHandler(username_default, pattern="^un_default$"),
                       MessageHandler(filters.TEXT & ~filters.COMMAND, username_text)],
            NAME: [CallbackQueryHandler(name_default, pattern="^name_default$"),
                   MessageHandler(filters.TEXT & ~filters.COMMAND, name_text)],
        },
        fallbacks=[CommandHandler("cancelreg", cancelreg)],
        conversation_timeout=900,
        allow_reentry=True,
    ))

    # /addcap /addteam /addvc also exist in Tournament mode: the auction takes them only while an
    # auction is set up / running in this chat, otherwise they fall through to the tournament.
    class _InAuction(filters.UpdateFilter):
        def filter(self, update):
            return bool(in_auction_chat(update))
    in_auc = _InAuction()
    app.add_handler(CommandHandler(["createteam", "addteam"], addteam, filters=in_auc))  # old one-step way
    app.add_handler(CommandHandler("addcap", addcap, filters=in_auc))
    app.add_handler(CommandHandler("rmcap", rmcap, filters=in_auc))
    app.add_handler(CommandHandler("addaucteam", addaucteam))
    app.add_handler(CommandHandler("addvc", addvc, filters=in_auc))
    app.add_handler(CommandHandler("addbidder", addbidder, filters=in_auc))
    app.add_handler(CommandHandler("rmbidder", rmbidder, filters=in_auc))
    app.add_handler(CommandHandler("teamcode", teamcode, filters=in_auc))
    app.add_handler(CommandHandler("skip", skip_cmd, filters=in_auc))
    app.add_handler(CommandHandler("next", next_cmd, filters=in_auc))
    app.add_handler(CommandHandler("editauc", editauc))
    app.add_handler(CommandHandler("aucteams", aucteams, filters=in_auc))
    app.add_handler(CommandHandler("setorder", setorder, filters=in_auc))
    app.add_handler(CommandHandler("auccap", auccap, filters=in_auc))
    app.add_handler(CommandHandler(["changeauctionner", "changeauctioneer"], changeauctioneer))
    app.add_handler(CommandHandler("addauctioneer", addauctioneer))
    app.add_handler(CommandHandler(["rmauctioneer", "removeauctioneer"], rmauctioneer))
    app.add_handler(CommandHandler("auctioncard", auctioncard))
    app.add_handler(CommandHandler("removesquad", removesquad))
    app.add_handler(CommandHandler("deltour", deltour))
    app.add_handler(CommandHandler("squadsize", squadsize))
    app.add_handler(CommandHandler("squadcap", squadcap))
    app.add_handler(CommandHandler("squadvc", squadvc))
    app.add_handler(CommandHandler("starttrade", starttrade, filters=filters.ChatType.GROUPS))
    app.add_handler(CommandHandler("endtrade", endtrade, filters=filters.ChatType.GROUPS))
    app.add_handler(CommandHandler("trade", trade_cmd, filters=private))
    app.add_handler(CallbackQueryHandler(trade_cb, pattern=r"^trade:"))
    app.add_handler(CallbackQueryHandler(squads_cb, pattern=r"^sq:"))
    app.add_handler(CommandHandler("setpurse", make_setter("budget")))
    app.add_handler(CommandHandler("backtoreg", backtoreg))
    app.add_handler(CallbackQueryHandler(on_cancel_auction, pattern=r"^aucx:"))
    for name, fn in [("help", help_cmd), ("openreg", openreg),
                     ("closereg", closereg), ("players", players_cmd), ("playerlist", players_cmd),
                     ("startauction", startauction), (["cancelauc", "cancelauction"], cancel),
                     ("addaucplayer", addaucplayer), ("resold", resold), ("removeauc", removeauc), ("addauction", addauction), ("removeplayer", removeplayer),
                     (["pauseauction", "pauseauc"], pauseauction),
                     (["resumeauction", "resumeauc"], resumeauction),
                     ("addplayerreg", addplayerreg), ("deregister", deregister),
                     ("resetregistration", resetregistration),
                     ("team", team), ("purse", purse), ("customsets", customsets),
                     ("auctions", auctions_cmd), ("auc_help", auc_help),
                     ("addset", addset), ("addaucset", addaucset), ("delaucset", delaucset), ("aucsets", aucsets),
                     ("settings", settings_cmd),
                     ("removeteam", removeteam),
                     ("changevc", changevc), ("end_auction", end_auction), ("startunsold", startunsold),
                     ("setname", setname), ("addsudo", addsudo), ("rmsudo", rmsudo),
                     ("setaucgroup", setgroup), ("setaucchannel", setchannel),
                     ("setlog", setlog), ("auctionsets", auctionsets_cmd), ("shufflesets", shufflesets),
                     ("sudo", sudo_cmd)]:
        app.add_handler(CommandHandler(name, fn))
    for name, fn in [("addauccap", addauccap), ("retain", retain), ("unretain", unretain),
                     ("unregister", unregister), ("addaucpool", addaucplayer)]:
        app.add_handler(CommandHandler(name, fn))
    app.add_handler(CallbackQueryHandler(on_lobby, pattern=r"^lb:"))
    app.add_handler(CallbackQueryHandler(on_reg_mode, pattern=r"^lm:"))
    app.add_handler(MessageHandler(filters.StatusUpdate.NEW_CHAT_MEMBERS, auto_register), group=4)
    if app.job_queue:
        app.job_queue.run_repeating(_lobby_job, interval=5, first=5, name="auction-lobby")
    for key in SETTINGS:
        app.add_handler(CommandHandler("set" + key, make_setter(key)))
    any_media = filters.PHOTO | filters.VIDEO | filters.ANIMATION | filters.Document.ALL
    app.add_handler(MessageHandler(
        filters.Document.ALL & filters.CaptionRegex(r"^/customsets") & filters.ChatType.GROUPS,
        customsets_file))
    app.add_handler(CallbackQueryHandler(on_source, pattern=r"^src:"))
    app.add_handler(CallbackQueryHandler(on_sets_page, pattern=r"^as:"))
    app.add_handler(CallbackQueryHandler(on_edit_button, pattern=r"^ed:"))
    app.add_handler(CallbackQueryHandler(on_bid_button, pattern=r"^bd:"))
    app.add_handler(CallbackQueryHandler(on_become, pattern=r"^aucb:(become|reg|only)$"))
    app.add_handler(CallbackQueryHandler(on_setup, pattern=r"^su:"))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND & filters.ChatType.GROUPS, setup_input),
                    group=2)
    app.add_handler(CommandHandler("bid", bid_cmd, filters=filters.ChatType.GROUPS))
    # quietly learn who is who in the group (links @usernames of managers / VCs to Telegram ids)
    app.add_handler(MessageHandler(filters.ChatType.GROUPS, bind_seen), group=3)
