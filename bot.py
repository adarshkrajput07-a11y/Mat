"""Matrix Cricket Bot - Solo + Team mode (FCG-style hand cricket for Telegram groups).

Install:  pip install "python-telegram-bot[job-queue]>=21"
Run:      BOT_TOKEN=123:abc python bot.py
"""
import asyncio
import datetime
import html
import json
import logging
import os
import random
import re
import sqlite3
import sys
import time
import unicodedata
from dataclasses import dataclass, field
from typing import Optional

from miniapp import Btn
try:  # /batting and /bowling pictures (graphics.py + batting_lineup.png + bowling_lineup.png)
    import graphics as lineup_image
except Exception:  # pragma: no cover
    lineup_image = None
try:  # Player of the Match picture (potm_image.py + potm_template.png)
    from graphics import make_potm_image
except Exception:  # pragma: no cover
    make_potm_image = None
try:  # Solo Arena player-list image (graphics.py + assets/); the bot still runs without it
    import graphics as solo_arena_image
    from graphics import make_solo_arena_image
    _ARENA_IMPORT_ERR = None
except Exception as _e:  # pragma: no cover
    make_solo_arena_image, solo_arena_image, _ARENA_IMPORT_ERR = None, None, repr(_e)
from telegram import InlineKeyboardMarkup, InlineKeyboardMarkup as Markup, InlineKeyboardButton
from telegram import Update
from telegram.constants import ChatType, ParseMode
from telegram.error import BadRequest, Forbidden, RetryAfter, TelegramError, TimedOut
import copy
from telegram.ext import ExtBot
from telegram.ext import (Application, ApplicationHandlerStop, CallbackQueryHandler, CommandHandler,
                          ChatMemberHandler, ContextTypes, MessageHandler, TypeHandler, filters)

_PROCESS_STARTED_AT = time.time()

def _load_env(path: str = ".env"):
    """Tiny .env loader (no extra dependency): KEY=value lines."""
    if os.path.exists(path):
        for line in open(path, encoding="utf-8"):
            line = line.strip()
            if line and not line.startswith("#") and "=" in line:
                k, v = line.split("=", 1)
                os.environ.setdefault(k.strip(), v.strip().strip('"').strip("'"))


_load_env()
TOKEN = os.getenv("BOT_TOKEN", "")
if not TOKEN:
    raise SystemExit("BOT_TOKEN is not set. Copy .env.example to .env and fill it in.")
LOBBY_SECONDS = 50
MAX_PLAYERS = 10
MIN_PLAYERS = 2
MOVE_TIMEOUT = 60  # seconds a bowler/batter gets before being removed
WARN_AT = [30, 15, 5]  # warnings sent when this many seconds are left (one visible warning at a time)
# Team mode: captain gets 5 min to pick the batter / bowler
PICK_TIMEOUT = 300
PICK_WARN_AT = [30, 15, 5]  # same warning points while a captain is picking
AUCTION_BACKUP_FILES = ("auction_media_config.json", "auction_sudo.json",
                        "auction_tournament.json", "auction_squads.json", "auction_state.json", "playzone.json",
                        "cricket_tournaments.json", "cricket_clubs.json", "live_tournament_team_matches.json",
                        "cash.json", "banned.json", "sudoaccess.json",
                        "mstats.json", "h2h.json", "clips.json")  # Solo/Team tabs and /h2h must survive a redeploy
TIMEOUT_PENALTY = 6  # runs deducted from a team when its batter/bowler times out
# Tournament matches: the captain gets 150 s to send a new batter / bowler (warnings at 90, 60, 30 and 15 s left)
TOUR_PICK_TIMEOUT = 150
TOUR_PICK_WARN_AT = [90, 60, 30, 15]
# Test mode (team / tournament matches): 2 innings a side, no over limit
TEST_LIVES = 3          # hearts a batter has in each innings
NORMAL_MAX_ZEROS = 2   # normal team match: playing MORE than this many 0s in a row is OUT (3rd 0 in a row)
TEST_MAX_ZEROS = 2      # 0s a batter may play in ONE over; every extra 0 costs a life
TEST_POWER_AFTER = 10   # after this many balls a batter faces, the next ball is a free 1-6 "power ball"
TEST_FOLLOW_ON = 100    # first-innings lead that allows the follow-on
HTML = ParseMode.HTML
SUPPORT_URL = "https://t.me/Suiiiiiii_0007"
# Telegram user ids of the bot owners (comma separated in Railway Variables: OWNER_IDS=111,222)
OWNER_IDS = {
    int(value.strip())
    for value in os.getenv("OWNER_IDS", "").split(",")
    if value.strip().isdigit()
}
if not OWNER_IDS:
    raise SystemExit("Set OWNER_IDS in Railway Variables (comma-separated Telegram user IDs).")
DATA_DIR = os.environ.get("DATA_DIR", ".")  # point this at a persistent volume on your host
os.makedirs(DATA_DIR, exist_ok=True)
MEDIA_FILE = os.path.join(DATA_DIR, "media.json")
# chat that gets a fresh media.json copy after every /addfile or /delfile (default: first owner)
LOG_CHANNEL_ID = int(os.environ.get("LOG_CHANNEL_ID") or -1003943672878)  # private channel that receives every delivery
_LOG_STATE_FILE = os.path.join(DATA_DIR, "log_state.json")


def _load_log_on() -> bool:
    try:
        with open(_LOG_STATE_FILE, encoding="utf-8") as f:
            return bool(json.load(f).get("on", True))
    except Exception:
        return True


LOG_ON = _load_log_on()  # switched by the owners with /startlog and /stoplog
BACKUP_CHAT_ID = int(os.environ.get("BACKUP_CHAT_ID") or (min(OWNER_IDS) if OWNER_IDS else 0))
import miniapp as persist  # keeps stats/media alive when the host wipes the disk on restart (no-MongoDB mode)
import miniapp as storage  # MongoDB (MONGO_URI in .env) or, if empty, stats.db + json files
if storage.USE_MONGO:
    BACKUP_OK = False  # MongoDB keeps everything; the pinned Telegram zip backup is not needed
    _mongo = storage.get_store()
    if not _mongo.migrated():
        # first run on MongoDB: bring over the old stats.db / media.json / auction files (from this
        # folder, or from the pinned Telegram backup on a fresh server). Existing data is never overwritten.
        if persist.restore_if_missing(TOKEN, BACKUP_CHAT_ID, DATA_DIR):
            print("[store] First MongoDB run - imported:", _mongo.import_from_dir(DATA_DIR) or "nothing to import")
else:
    BACKUP_OK = persist.restore_if_missing(TOKEN, BACKUP_CHAT_ID, DATA_DIR)  # must run before the DB opens
STORE = storage.get_store()
_LAST_SIG = None
ALIASES = {str(i): f"run_{i}" for i in range(0, 7)}
ALIASES.update({
    "wicket": "wicket", "out": "wicket", "duck": "duck", "hattrick": "hattrick",
    "fifty": "fifty", "50": "fifty", "halfcentury": "fifty",
    "century": "century", "100": "century",
    "onefifty": "one_fifty", "150": "one_fifty", "onefiftyup": "one_fifty",
    "doublecentury": "double_century", "200": "double_century", "doublehundred": "double_century",
    "welcome": "welcome", "groupwelcome": "group_welcome", "lobby": "lobby",
    "arena": "solo_arena", "soloarena": "solo_arena",
    "bowling": "bowling_call", "bowlingcall": "bowling_call",
    "facetheball": "face_ball", "faceball": "face_ball",
    "newbatter": "new_batter", "newbatterin": "new_batter",
    "newbowler": "new_bowler", "newbowlerin": "new_bowler",
    "innings": "innings_card", "inningscard": "innings_card", "firstinnings": "innings_card",
    "scorecard": "scorecard", "potm": "potm", "playerofthematch": "potm",
    # owner batting (/addfile ownerbat ...) and partnership milestones (/addfile partnership ...)
    "ownerbat": "owner_bat", "ownerbatting": "owner_bat", "ownerbatter": "owner_bat",
    "partnership": "partnership", "pship": "partnership", "partnershipmedia": "partnership",
    "usercard": "user_card",
    # poster sent with the new-member greeting: /addfile welcome_member
    "welcomemember": "welcome_member", "newmember": "welcome_member", "memberwelcome": "welcome_member",
    # Real Cricket mode media (/addfile drsout ...): DRS review, OUT, NOT OUT, UMPIRE'S CALL, rain, drinks
    "drs": "drs_review", "drsreview": "drs_review",
    "drsout": "drs_out", "drsnotout": "drs_notout",
    "drsumpire": "drs_umpire", "umpirecall": "drs_umpire", "umpirescall": "drs_umpire",
    "rain": "rain_break", "rainbreak": "rain_break",
    "drinks": "drink_break", "drinkbreak": "drink_break",
    # Auction mode media (/addfile aucsold ...): welcome banner, registration, sets, intro video,
    # new-set banner, SOLD / UNSOLD GIFs, final GIF, default player picture
    "aucwelcome": "auc_welcome", "aucregister": "auc_register", "aucsets": "auc_sets",
    "aucintro": "auc_intro", "auclive": "auc_live", "aucbid": "auc_bid", "aucsold": "auc_sold", "auclobby": "auc_lobby",
    "aucunsold": "auc_unsold", "auctrophy": "auc_trophy", "aucplayer": "auc_player",
    "aucdefault": "auc_player", "aucnoprofile": "auc_player",
    "1v1": "duel", "duel": "duel", "challenge": "duel",
    "2v2": "duo", "duo": "duo",  # /addfile 2v2: the picture / GIF / video attached to the 2v2 lobby message
    "teamlobby": "team_lobby", "teamarena": "team_arena", "captain": "captain",
    # Tournament mode media (/addfile tourwelcome ...)
    "tourwelcome": "tour_welcome", "tourtable": "tour_table", "tourlineup": "tour_lineup",
    "tourstart": "tour_start", "tourresult": "tour_result", "toursuper": "tour_super",
    "tourplayoffs": "tour_playoffs", "tourfinal": "tour_final", "presence": "tour_presence", "tourpresence": "tour_presence", "tourchampion": "tour_champion",
    "tourorange": "tour_orange", "tourpurple": "tour_purple", "tourmvp": "tour_mvp",
    "tourrecords": "tour_records",
    # Team-match media: /addfile bowlingsquad (banner of the /bowling list), battingsquad (/batting list),
    # striker (video when the striker is locked), nonstriker (same for the non-striker),
    # bothbatter (image when both openers are ready)
    "bowlingsquad": "bowling_squad", "battingsquad": "batting_squad",
    "striker": "striker_locked", "strikerlocked": "striker_locked",
    "nonstriker": "non_striker_locked", "nonstrikerlocked": "non_striker_locked",
    "bothbatter": "both_batter", "bothbatters": "both_batter", "bothready": "both_batter",
    # toss-call picture (the Heads / Tails message in team and tournament matches): /addfile toss
    # default picture for /squad when a team has no logo: /addfile squad
    # video sent when a team match starts, before the batters are picked: /addfile fielders
    "fielders": "fielders", "fielder": "fielders", "field": "fielders",
    "teams": "teams_card", "teamscard": "teams_card",
    "squad": "squad_default", "squaddefault": "squad_default",
    "toss": "toss_call", "tosscall": "toss_call", "tosstime": "toss_call",
})
MEDIA_KEYS = list(dict.fromkeys(ALIASES.values()))
KEY_HELP = ("0-6, wicket, duck, hattrick, fifty, century, 150, 200, welcome, groupwelcome, welcome_member, "
            "lobby, arena, bowling, facetheball, newbatter, newbowler, scorecard, innings, potm, usercard, "
            "1v1, 2v2, teamlobby, teamarena, captain, aucwelcome, aucregister, aucsets, aucintro, auclive, "
            "aucbid, aucsold, aucunsold, auctrophy, auclobby, aucplayer, tourwelcome, tourtable, tourlineup, "
            "tourstart, tourresult, toursuper, tourplayoffs, presence, tourfinal, tourchampion, tourorange, "
            "tourpurple, tourmvp, tourrecords, bowlingsquad, battingsquad, striker, nonstriker, "
            "both_batter, fielders, toss, squad, teams, ownerbat, partnership, drs, drsout, drsnotout, drsumpire, rain, drinkbreak")
MEDIA = STORE.load_json("media", {})  # {"run_4": ["video:<file_id>", "photo:<file_id>"], ...}
# older saves hold one string per key; every key now holds a list of files
MEDIA = {k: ([v] if isinstance(v, str) else list(v)) for k, v in MEDIA.items() if v}

db = STORE.db  # sqlite handle (None when MongoDB is used)
known_users = set(STORE.user_ids())
known_chats = set(STORE.chat_ids())
known_unames = STORE.unames()
pending_bc = {}  # owner id -> (recipient ids, payload)
bc_wait = {}     # owner id -> "row" / "same": the next DM text is a button for the pending broadcast
LINE = "━━━━━━━━━━━━━━"

COMMENT = {
    0: "Dot ball. No run.", 1: "Quick single.", 2: "Pushed into the gap for two.",
    3: "Good running, three!", 4: "Pierces the field!",
    5: "Fives! Rare and brilliant.", 6: "SIX! Out of the park!",
}


RUN_TAG = {0: "DOT BALL", 1: "SINGLE", 2: "TWO RUNS", 3: "THREE RUNS", 4: "FOUR!", 5: "FIVE RUNS", 6: "SIX!"}
RUN_ICON = {0: "⚪", 1: "🏃", 2: "🏃", 3: "🏃", 4: "🔥", 5: "⭐", 6: "💥"}


# =====================================================================
#                COMMENTARY  ·  quotes used in match messages
# =====================================================================
RUN_QUOTES = {
    0: ["Oye guru! Ball ne aisa chakma diya jaise sasural mein pehli roti!", "Dot ball! Bowler ne batter ka muh band kar diya, ab pressure ki pressure cooker seeti maarne wali hai!",
        "Defence aisi jaise Lohe ka darwaza, na andar aaya na bahar gaya!", "Seedha fielder ke haath! Run ka sapna, sapna hi reh gaya guru!",
        "Line aur length itni tight, jaise shaadi mein jeans ki kamar. Saans bhi nahi li ja sakti!"],
    1: ["Gap mein tapka diya, jaise chai mein biscuit! Single mil gaya, aaram se!", "Soft hands, tez pair, ek run aur! Kanjoos ki kamai jaisa, ek ek paisa jodo!",
        "Strike badli, jaise sabzi wale ne bhaav badla! Guru, ye hai asli rotation!", "Chhota sa single, par scoreboard ko chalta rakhta hai, jaise dil ko dhadkan!"],
    2: ["Do run daud ke! Wickets ke beech aisi daud, jaise Bolt ko bhi sharm aa jaaye!", "Placement perfect, jaise Punjab ke khet mein sarson ka pani! Do run!",
        "Gap mein maara aur wapas daud pada, jaise bus pakadne wala aadmi! Do run guru!"],
    3: ["Teen run! Tez daud, tez dimaag, tez takdeer! Oye hoye!", "Boundary tak peecha kiya par pahunch nahi paya, jaise EMI ke peeche aam aadmi! Teen run!",
        "Fielding mein neend, running mein jaan! Teen run, guru!"],
    4: ["THOKO! Chauka! Ball ne field ko aisa cheera jaise garam chhuri makkhan ko!", "Oye guru, timing dekho! Jaise Lahore ki jalebi, seedha dil mein! CHAUKA!",
        "Bullet ki tarah nikli! Fielder to bas taali baja ke tamasha dekhta reh gaya!", "Pura class! Ye ball sarhad paar karke hi ruki, guru!",
        "Bowler kya karega? Bas ghoomke dekhega, chauka jo laga hai!"],
    5: ["Paanch! Overthrow ka tohfa! Jaise shaadi mein extra shagun mil jaye!", "Paanch run guru! Aisa dikhna to jaise Eid aur Diwali ek din par!",
        "Bhaag-daud, afra-tafri aur paanch run! Cricket ka pagalpan hai ye!"],
    6: ["CHHAKKA! Ball gayi aasmaan mein, ab Chandrayaan se wapas aayegi! THOKO!", "Oye balle balle! Seedha stadium ke bahar! Parking mein jaake gadi ka sheesha toota hoga!",
        "Maximum! Crowd khadi, bowler ground par, aur ball Mars par! Oye guru!", "Pure power, pure timing! Jaise sher ne chhalang maari, CHHAKKA!",
        "Stands mein pahuncha diya! Wo to popcorn wale ke haath mein gayi, guru!"],
}
BOWLED_QUOTES = [
    "Timber! Stumps aise ude jaise patang kat gayi!",
    "Clean bowled! Batter dekhta reh gaya, gilli udd gayi.",
    "Bowler ne batter ko akhbaar ki tarah padh liya!",
    "Kya gend thi! Seedha stumps par, koi jawab nahi.",
    "Skill ne maat di! Pavilion jao champ, aaram karo.",
]
DUCK_QUOTES = ["Duck! Khata bhi nahi khula aur dukaan band! Pavilion tak ka safar lamba hai guru!", "Zero pe out! Jaise bina namak ki dal, kisi ko pasand nahi aaya!",
               "Board par zero aur crowd ki aawaz gayab, jaise muhalle mein bijli gayi ho!"]
GOLDEN_QUOTES = ["Golden duck! Pehli ball pe hi out, jaise baraat pahunchte hi band baaje band! Oye hoye!",
                 "Ek ball, zero run, aur pavilion tak ka lamba walk. Guru, ye to dukhi kar gaya!"]
DUCK_SHORT = [
    "Khata bhi nahi khula aur dukaan band!",
    "Aaye, dekhe aur chal diye! Pavilion ki chai bula rahi thi.",
    "Zero pe wapsi! Scorer ko pen bhi nahi uthana pada.",
    "Bowler ne jaal bichaya aur batter seedha andar!",
    "Itni jaldi wapsi! Dugout ki seat abhi tak garam hai.",
]
TIMED_QUOTES = ["Ghadi ne batter ko hara diya! Waqt kisi ka nahi hota guru!", "Crease tak der se pahunche, jaise train chhoot jaye plateform par aate aate! Umpire ne ungli utha di!",
                "Crease par so gaye the kya? Ab sharminda hoke wapas, jaise baraati bina khaye!"]
REMOVED_QUOTES = ["Khel kisi ka intezaar nahi karta, guru!", "Crease se bhi gaye, match se bhi gaye! Na khuda hi mila na visaal-e-sanam!",
                  "Cricket focus ka khel hai guru, aur focus to chhat se gir gaya!"]
HATTRICK_QUOTES = ["HAT-TRICK! Teen ball, teen wicket! Stadium jhoom utha, guru ne taali thoki!", "Cricket ke itihas mein sone ke akshar mein likha jayega ye pal!",
                   "Unplayable! Teen batter, teen wicket, jaise ek hi thali mein teen laddoo gaye!"]
NEWBAT_QUOTES = ["Naya batter aaya, crowd ne zor ka shor machaya! Oye balle balle!",
                 "Naya batter, nayi ummeed! Kya ye baazi palatega, guru?",
                 "Gloves pehne, helmet kasa, ab ladai ka time hai, jaise sher ne jungle mein kadam rakha!", "Agla challenger crease par! Aao aao, tamasha dekho!"]
STRIKER_QUOTES = ["Gloves kasse, nazar ball par! Striker taiyaar hai, jaise Arjun ki nazar chidiya ki aankh par!",
                  "Pehli ball iski! Ab shuru hoga dhamaka, guru!",
                  "Strike par aur ekdum locked in! Ab peeche hatne ka koi sawal hi nahi!"]
NONSTRIKER_QUOTES = ["Doosre end par daudne ko taiyaar, jaise race ka ghoda gate khulne ka intezaar kare!",
                     "Partner set hai guru! Ab har single sone ka sikka hai!",
                     "Dekh raha hai, ruk raha hai, aur daudne ko ready hai, jaise billi doodh dekh rahi ho!"]
READY_QUOTES = ["Dono openers meidan mein! Stage set hai, ab dekho tamasha!", "Do batter, ek mission! Innings shuru karo guru!",
                "Openers ne guard liya, crowd khadi ho gayi! Oye hoye!"]
NEXT_BOWLER_QUOTES = ["Naya haath, naya khatra, guru!", "Naya bowler, naya plan! Batters hoshiyar, ab naya jaal bichega!",
                      "Ball ab naye hero ke haath mein, jaise talwar naye yodha ke haath!"]
MAIDEN_QUOTES = ["Ek bhi run nahi! Oye guru, bowler ne to gala ghont diya, hawa bhi nahi nikalne di!", "Maiden over! Kya kasa hua spell hai, jaise ghar ki dal mein tadka!",
                 "Chhe ball, zero run! Batters ki to saans hi atak gayi!"]
TIGHT_QUOTES = ["Tight bowling! Batters chup, jaise teacher aa gayi ho class mein!", "Shaant over, par andar se pressure ka lava ubal raha hai guru!",
                "Kam run, zyada tension! Dil ki dhadkan badh gayi!"]
MIXED_QUOTES = ["Solid over, kuch run, kuch dhadkan! Ekdum masaledar!", "Run aaye par bowler ne sambhal liya, jaise raste mein khadde par bhi gaadi chalti rahi!",
                "Kuch zyada nahi hua, match balance mein, jaise tarazu ke do palde!"]
EXPENSIVE_QUOTES = ["Mehnga over! Batters ne bowler ki dhulai kar di, jaise Sunday ko kapde!", "Kaafi run gaye guru! Batters ko salaam, wallet khali ho gaya bowler ka!",
                    "Bowler is over ko bhulna hi chahega, jaise purane ex ko!"]
SOLO_END_QUOTES = ["Har ball ginti thi, har run kamaya gaya, guru!", "Jeet unki jo himmat karte hain, baaki sab to tamasha dekhte hain!",
                   "Legends ek ball se banti hain, ek raat mein nahi!", "Kya jang thi! Arena shaant, sirf guru ki taali goonj rahi hai!"]
CLOSE_QUOTES = ["Kya thriller! Aakhri ball tak dhadkan roki rakhi! Oye hoye!", "Ek ka dil toota, doosre ki khushi! Wah wah!",
                "History books wala finish, guru!"]
CHASE_WIN_QUOTES = ["Class ke saath chase kiya! Thande dimaag se match jeete jaate hain, guru!",
                    "Chase pura! Kya performance thi, jaise chhaant ke target nikaal liya!", "Pressure? Kaisa pressure? Zabardast batting, THOKO taali!"]
DEFEND_WIN_QUOTES = ["Shaan se defend kiya! Bowlers ne jeet dilayi, guru!", "Bowling ka masterclass! Target ne dam dikhaya!",
                     "Total match jeetata hai, bowler use khatam karte hain, aur guru taali thokte hain!"]
TIE_QUOTES = ["Dono barabar! Kya match tha, guru ne dil thaam liya!", "Bilkul barabar! Dono teams ne sab kuch laga diya, jeet-haar ka fark hi nahi!"]
DUEL_WIN_QUOTES = ["Ek bat, ek ball, ek champion! Oye guru!", "Yaad rakhne layak muqabla! Salaam, champ!",
                   "Skill ne faisla kiya, behtar khiladi jeet gaya, baaki sab dekhte reh gaye!"]
DUEL_CLOSE_QUOTES = ["Bal-bal bache! Kya muqabla tha, guru!", "Zara se fark! Ekdum classic, jaise taar par chalna!"]
DUEL_TIE_QUOTES = ["Bilkul barabar! Rematch to banta hai guru!", "Koi nahi jhuka, dono sher! Dono barabar!"]
DUEL_FORFEIT_QUOTES = ["Crease kisi ka intezaar nahi karta, guru!", "Walkover mila, par arena ko yaad hai kaun aaya tha!"]
FAREWELL_QUOTES = ["Khel khatam, kahaniyan zinda guru!", "Agli ball tak, dil se khelo!",
                   "Jeet ho ya haar, pitch bahadur ko yaad rakhti hai!", "Shandar cricket, shandar jazba! Agle match mein phir milenge, thoko taali!"]
TOSS_QUOTES = ["Kismat bahaduron ka saath deti hai, guru!", "Sikke ne faisla suna diya, ab dekho tamasha!", "Aaj luck inke saath hai, oye hoye!"]
MILESTONE_QUOTES = {
    50: ["Fifty! Bat upar uthaya, pavilion ne taali thoki! Oye balle balle!", "Shandar pari guru, fifty pura!"],
    100: ["SAU! Legends isi se bante hain! THOKO taali, thoko!", "Masterpiece guru! Salaam kijiye is pari ko!"],
    150: ["Rokna mushkil, bowlers ke paas jawab nahi! Ye to toofan hai!", "Yaadgaar pari! Chalte raho guru, aasmaan ki hadd nahi!"],
    200: ["Amar! Saalon tak iski baat hogi, guru ki aankhein nam hain!", "Do sau! Cricket ko naya legend mil gaya, oye hoye!"],
}


def quote_block(text: str) -> str:
    """A tidy italic quote inside a Telegram blockquote."""
    return f"<blockquote><i>“{html.escape(text, quote=False)}”</i></blockquote>"


def rq(pool) -> str:
    """Random line from a pool, HTML-safe."""
    return html.escape(random.choice(pool), quote=False)


def over_quote(runs: int) -> str:
    if runs == 0:
        return "💎 <b>MAIDEN OVER!</b> " + rq(MAIDEN_QUOTES)
    pool = TIGHT_QUOTES if runs <= 5 else MIXED_QUOTES if runs <= 11 else EXPENSIVE_QUOTES
    return rq(pool)


def break_quote(target: int, overs: int) -> str:
    rrr = target / overs if overs else 0
    if rrr >= 10:
        return "Pahad jitna target! Ab sirf chamatkar hi bacha sakta hai, guru!"
    if rrr <= 5:
        return "Target mumkin hai guru, par chase mein kuch bhi aasaan nahi!"
    return "Target set hai, chase shuru! Oye hoye, game on!"


OWNER_BAT_QUOTES = [
    "Sab log ruk jao... Bhagwan khud batting karne aaye hain!",
    "Stadium ki roshni badh gayi, kyunki Rab ne crease par kadam rakha hai!",
    "Bowlers, apni dua padh lo - ab har gend par imtihaan hai!",
    "The crowd bows, the bowlers tremble - the legend walks to the crease!",
    "Jab Bhagwan batting karte hain, toh record khud rasta banate hain!",
]
OWNER_BAT_TAGS = {"STRIKER": "🔱 THE GOD HAS ARRIVED! 🔱",
                  "NON-STRIKER": "🔱 THE GOD HAS ARRIVED! 🔱",
                  "NEW BATTER": "🔱 THE GOD HAS ARRIVED! 🔱"}


def owner_bat_text(who: str, role: str = "NEW BATTER", side: str = "") -> str:
    """Special announcement used instead of NEW BATTER / STRIKER LOCKED / NON-STRIKER LOCKED when a bot owner bats."""
    tail = {"STRIKER": f"🏏 <b>{who}</b> will face the first ball",
            "NON-STRIKER": f"🏃 <b>{who}</b> takes the other end"}.get(role, f"🏏 <b>{who}</b> takes guard")
    return (f"<b>{OWNER_BAT_TAGS.get(role, OWNER_BAT_TAGS['NEW BATTER'])}</b>\n{LINE}\n"
            f"🙏 <i>Everyone stand up - the God of the game is at the crease.</i>\n"
            f"{quote_block(random.choice(OWNER_BAT_QUOTES))}⚡ Fear the bat. Respect the legend.\n{tail}"
            + (f" for {side}." if side else "."))


def batter_tag(p) -> str:
    """Name link with the jersey number in front, for players who have set one."""
    jersey = jersey_of(p.uid)
    return (f"#{jersey} " if jersey is not None else "") + nm(p)


def batter_stats_line(uid: int) -> str:
    """One-line career batting summary."""
    try:
        r = STORE.get_stats(uid) or {}
    except Exception as e:
        print("[store] could not read stats:", e)
        r = {}
    runs, balls, fifties, hundreds = (int(r.get(k) or 0) for k in ("runs", "balls", "fifties", "hundreds"))
    sr = f"{runs * 100 / balls:.2f}" if balls else "—"
    return f"\n🎖 <b>{runs:,}</b> Runs | <b>{sr}</b> SR | <b>{fifties}/{hundreds}</b> 50s/100s"


async def solo_new_batter(ctx, g):
    """Solo / 1v1: announce the batter who just came in (a special post when a bot owner bats)."""
    p = striker(g)
    await say_media(ctx, g.chat_id, "new_batter", new_batter_text(p))


# ---- partnerships (team matches): 30 / 50 / 100 / 150 / 200 runs ----
PSHIP_MARKS = (30, 50, 100, 150, 200)
PSHIP_QUOTES = [
    "Ek dusre ka saath, bowlers ke liye mushkil raat!",
    "A stand built on trust and quick running between the wickets!",
    "Two batters, one plan - and the bowlers have no answer.",
    "Yeh jodi toh tootne ka naam hi nahi le rahi!",
]


def pship_reset(g):
    g.__dict__["pship"] = {"runs": 0, "balls": 0, "by": {}}


def pship_add(g, bat, shot: int) -> int:
    """Adds this ball to the running partnership. -> the partnership's runs BEFORE the ball."""
    ps = g.__dict__.get("pship")
    if ps is None:
        pship_reset(g)
        ps = g.__dict__["pship"]
    before = ps["runs"]
    ps["runs"] += shot
    ps["balls"] += 1
    r, b = ps["by"].get(bat.uid, (0, 0))
    ps["by"][bat.uid] = (r + shot, b + 1)
    return before


async def pship_announce(ctx, g, before: int):
    ps = g.__dict__.get("pship")
    if not ps:
        return
    for mark in PSHIP_MARKS:
        if before < mark <= ps["runs"]:
            lines = []
            for u in (g.striker, g.non_striker):
                if u in g.players:
                    r, b = ps["by"].get(u, (0, 0))
                    lines.append(f"🏏 {nm(g.players[u])} · <b>{r}</b> ({b}b)")
            await say_media(ctx, g.chat_id, "partnership",
                            f"🤝 <b>{mark}-RUN PARTNERSHIP!</b>\n{LINE}\n{quote_block(random.choice(PSHIP_QUOTES))}"
                            + "\n".join(lines) + f"\n🤝 <b>{ps['runs']}</b> runs off <b>{ps['balls']}</b> balls\n"
                            f"📊 {score_line(g)}")
            return


# ---- win predictor (posted at the end of every over in team matches) ----
def win_forecast(g):
    """-> (probability that the BATTING side wins, or None in the 1st innings; projected total)."""
    import math
    left = max(g.overs * 6 - g.balls, 0)
    cap = max(wkt_cap(g, g.bat), 1)
    wk_left = max(cap - g.wkts, 0)
    rate = g.score / g.balls if g.balls else 0.0  # runs per ball
    if g.innings == 2 and g.first and g.first.get("balls"):
        first_rate = g.first["score"] / g.first["balls"]  # how the pitch played in the 1st innings
        rate = (rate + first_rate) / 2 if g.balls >= 6 else first_rate
    rate *= (wk_left / cap) ** 0.5  # fewer wickets in hand -> slower scoring
    proj = g.score + rate * left
    if g.innings != 2:
        return None, proj
    if g.score >= g.target:
        return 1.0, proj
    if left == 0 or wk_left == 0:
        return 0.0, proj
    sigma = max(1.0, 2.0 * math.sqrt(left))  # a ball is worth about +-2 runs
    z = (proj - (g.target - 0.5)) / sigma
    p = 0.5 * (1 + math.erf(z / math.sqrt(2)))
    return min(max(p, 0.02), 0.98), proj


def win_predictor_block(g) -> str:
    """Win predictor line of the end-of-over post ('' in Test mode: it needs a fixed number of overs)."""
    if g.test:
        return ""
    try:
        p, proj = win_forecast(g)
        if p is None:
            return f"\n🔮 Projected score: <b>{round(proj)}</b>"
        a = round((p if g.bat == "A" else 1 - p) * 100)
        return f"\n🏆 Win: {ICON['A']} <b>{a}%</b> · {ICON['B']} <b>{100 - a}%</b>"
    except Exception:
        logging.getLogger("cricket").exception("win predictor failed")
        return ""


def over_end_text(g) -> str:
    """Caption of the end-of-over post: header, this over, match situation, commentary quote."""
    ov_txt, ov_runs = over_line(g)
    balls = ov_txt.split(" · ")
    wkts = balls.count("W")
    total = f"<b>{ov_runs}</b> run{'' if ov_runs == 1 else 's'}"
    if wkts:
        total += f" · <b>{wkts}</b> wicket{'' if wkts == 1 else 's'}"
    quote = over_quote(ov_runs)
    return (f"🔔 <b>END OF OVER {g.balls // 6}</b>\n"
            f"{team_label(g, g.bat)}\n{LINE}\n"
            f"<blockquote>🎯 <b>{'  |  '.join(balls)}</b>\n"
            f"💥 {total}</blockquote>\n"
            f"<blockquote>📊 <b>SCORE</b>  {score_line(g)}\n"
            f"📈 {rate_line(g)}{chase_line(g)}{win_predictor_block(g)}</blockquote>\n"
            f"<blockquote>🎙 <i>“{quote}”</i></blockquote>")


# ---- scorecard image + scorecard text in ONE message ----
_TAG = re.compile(r"<(/?)(b|i|u|s|a|code|pre|blockquote|tg-spoiler|tg-emoji)\b[^>]*>")


def _html_balanced(text: str) -> bool:
    stack = []
    for m in _TAG.finditer(text):
        if m.group(1):
            if not stack or stack.pop() != m.group(2):
                return False
        else:
            stack.append(m.group(2))
    return not stack


def split_caption(text: str, limit: int = 1000):
    """-> (caption, rest). The caption is as many whole lines as fit a photo caption with every HTML tag closed."""
    if len(text) <= 1024:
        return text, ""
    lines, best = text.split("\n"), 0
    for i in range(len(lines)):
        cand = "\n".join(lines[:i + 1])
        if len(cand) > limit:
            break
        if _html_balanced(cand):
            best = i + 1
    return "\n".join(lines[:best]), "\n".join(lines[best:])


async def say_card(ctx, chat_id, key, text, markup=None):
    """Sends the saved image of `key` with the scorecard text as its caption (so they are ONE message).
    If the text is longer than a caption allows, the first part is the caption and the rest follows at once."""
    if not MEDIA.get(key):
        return await say_long(ctx, chat_id, text, markup)
    head, rest = split_caption(text)
    if not head:
        head, rest = "📊 <b>FINAL SCORECARD</b>", text
    if not rest.strip():
        return await say_media(ctx, chat_id, key, head, markup)
    await say_media(ctx, chat_id, key, head)
    return await say_long(ctx, chat_id, rest, markup)


def new_batter_text(p, overs_left: str = "") -> str:
    """'New Batter' message, laid out like the New Bowler one. Solo and Test games pass no overs left."""
    over_line_ = f"🔢 Overs Left - <b>{overs_left}</b>\n" if overs_left else ""
    jersey = jersey_of(p.uid)
    tag = f"#{jersey} " if jersey is not None else ""
    return (f"🏏 <b>{tag}{html.escape(p.name)} · NEW BATTER!</b>\n"
            f"{over_line_}"
            f"{batter_stats_line(p.uid)}\n"
            f"👉 {nm(p)}, you're up! Get ready to bat.")


def locked_batter_text(p, title: str, icon: str, call: str) -> str:
    """Opening 'Striker / Non-Striker Locked' message: no overs line, its own layout."""
    jersey = jersey_of(p.uid)
    tag = f"#{jersey} " if jersey is not None else ""
    return (f"🔒 <b>{title} LOCKED!</b>\n{LINE}\n"
            f"{icon} <b>{tag}{html.escape(p.name)}</b>\n"
            f"<blockquote>{batter_stats_line(p.uid)}</blockquote>\n"
            f"👉 {nm(p)}, {call}")


def _sym(k):
    return "W" if k == "W" else "•" if k == 0 else str(k)


def over_line(g):
    """(balls of the current over like '1 · 4 · W', runs in that over), taken from the ball log."""
    lg = getattr(g, "log", [])
    if not lg:
        return "—", 0
    cur = lg[-1]
    o = cur["ov"].split(".")[0]
    ev = [e for e in lg if e["i"] == cur["i"] and e["ov"].split(".")[0] == o]
    return " · ".join(_sym(e["k"]) for e in ev), sum(e["k"] for e in ev if e["k"] != "W")


def rate_line(g):
    """Run rate (and required rate when chasing) of the innings in progress."""
    out = f"CRR <b>{g.score * 6 / g.balls:.2f}</b>" if g.balls else "CRR <b>0.00</b>"
    left = g.overs * 6 - g.balls
    if g.innings == 2 and left > 0:
        out += f" · RRR <b>{max(g.target - g.score, 0) * 6 / left:.2f}</b>"
    return out


@dataclass
class Player:
    uid: int
    name: str
    runs: int = 0
    balls: int = 0
    fours: int = 0
    sixes: int = 0
    wickets: int = 0
    balls_bowled: int = 0
    runs_conceded: int = 0
    wkt_streak: int = 0
    fifties: int = 0
    hundreds: int = 0
    ducks: int = 0
    hattricks: int = 0
    dm_ok: bool = True  # False until the player has started the bot in DM
    batted: bool = True  # team mode: False until the player reaches the crease
    inn_runs: int = 0    # Test mode: runs / balls in the CURRENT innings (runs / balls above are the match total)
    inn_balls: int = 0
    lives: int = 3       # Test mode: hearts left in this innings
    ov_zeros: int = 0    # Test mode: 0s played in the current over
    zero_run: int = 0    # normal team match: 0s played in a row (reset by any run)


@dataclass
class Game:
    chat_id: int
    host_id: int
    host_name: str
    spell: int = 6
    spam_free: bool = True
    state: str = "setup"  # setup | lobby | await_bowl | await_bat | busy
    players: dict = field(default_factory=dict)
    order: list = field(default_factory=list)
    bat_idx: int = 0
    bowl_ptr: int = 0
    bowler_id: Optional[int] = None
    spell_balls: int = 0
    bowl_value: Optional[int] = None
    form: list = field(default_factory=list)
    chat_title: str = ""
    ball_no: int = 0
    removed: set = field(default_factory=set)
    join_requests: dict = field(default_factory=dict)
    duel: bool = False       # True for a /1v1 challenge (two players, each bats until out)
    duel_msg: object = None  # the challenge message (edited when it is accepted / expires)
    duel_overs: int = 0      # 1v1: overs per innings, 0 = unlimited
    duel_caller: Optional[int] = None  # 1v1: the challenger who calls the toss
    bowl_hist: list = field(default_factory=list)  # [(bowler_id, number), ...] locked deliveries
    ai: bool = False         # True for /vsbot: the second player is the bot itself
    ai_uid: int = 0          # the bot's own user id (its Player key in g.players)


try:
    import auction_mode  # the Auction mode (auction_mode.py + graphics.py + reports.py + media/)
except Exception as e:  # pragma: no cover - the cricket bot still runs without it
    auction_mode = None
    logging.getLogger("cricket").warning("Auction mode not loaded: %s", e)

games: dict = {}      # chat_id -> Game
user_game: dict = {}  # user_id -> {chat_id, ...}: a player may be in one match per group, in many groups at once


def ug_add(uid: int, chat_id: int):
    user_game.setdefault(uid, set()).add(chat_id)


def ug_drop(uid: int, chat_id: int):
    chats = user_game.get(uid)
    if chats:
        chats.discard(chat_id)
        if not chats:
            user_game.pop(uid, None)


def ug_chats(uid: int) -> list:
    return list(user_game.get(uid, ()))

WELCOME = ("<b>『 🏏 MATRIX CRICKET BOT 』</b>\n"
           "<i>Pick a mode and play 👇</i>")

HELP_TEXT = ("<b>『 📖 COMMAND GUIDE 』</b>\n" + LINE + "\n"
             "🎮 <b>Play</b>\n<blockquote>/start · open the mode menu\n/join · join a solo lobby\n"
             "/1v1 · challenge someone\n/2v2 · 2 players a side, team match\n/h2h · reply to a player: your head-to-head record\n"
             "/endgame · end the running match (host)</blockquote>"
             "👥 <b>Team match</b>\n<blockquote>/batting [no] · pick or view the batters\n"
             "/bowling [no] · pick or view the bowlers\n/teams · both squads\n/score · live scoreboard\n"
             "/changecap · change captain (host)\n/skipdrinkbreak · end the drinks break (Real Cricket, host)\n/add [A/B] · add a player (host / sudo)\n"
             "/remove [A/B] [@user or no.] · remove a player\n/penalty [A/B] [±runs] · sudo only</blockquote>"
             "🏆 <b>Tournament</b>\n<blockquote>/hpanel · host panel\n/schedule · fixtures\n/pointstable · standings\n"
             "/orangecap · /purplecap · /mvprace\n/mytourstats · your stats in this tournament\n/addtourruns · /addtourwicket · fix a player's stats (host)\n/declare · close an innings\n/forfeit · give up a match</blockquote>"
             "💵 <b>Cash</b>\n<blockquote>/balance · your Cash\n"
             "/give [amount] · send Cash to a player (reply)\n"
             "/cashranking · richest players</blockquote>"
             "📊 <b>Rankings</b>\n<blockquote>/leaderboard · whole bot\n/gleaderboard · this group\n/halloffame · records, legends, winners</blockquote>"
             "👤 <b>Profile</b>\n<blockquote>/usercard · your stats card\n/card · your player card\n/shop · cards and XP boosts\n/today · your stats for today\n/target · runs needed in the chase\n/teamofthemonth · best XI of the month\n/jersey [0-99] · take your jersey number\n/country · choose your country (shown on your card)\n/mytimezone · see match times in your own time</blockquote>")


def menu_kb(uid: int):
    blue = lambda label, data: _lb_btn(label, data, "primary")
    rows = [[blue("🏏 Solo", "mode:solo"), blue("🤝 Team", "mode:team")],
            [_lb_btn("💰 Auction", "auction:start", "success")],
            [blue("🏆 Tournament", "tour:new")]]
    rows.append([_lb_btn("📚 Commands", "help:open", "success"), _lb_btn("✖️ Cancel", f"mc:{uid}", "danger")])
    return Markup(rows)


SPELL_KB = Markup([[Btn("⚡ 3 Balls", callback_data="spell:3"),
                    Btn("⚡ 6 Balls", callback_data="spell:6")],
                   [Btn("✖️ Cancel", callback_data="cancel")]])
MODE_KB = Markup([[Btn("🛡️ Spam-Free Mode", callback_data="gm:spam"),
                   Btn("⚔️ Normal Mode", callback_data="gm:normal")],
                  [Btn("⬅️ Back", callback_data="back")]])


# ---------- small-caps font for everything the bot sends ----------
_LOW = "abcdefghijklmnopqrstuvwxyz"
_CAPS = "ᴀʙᴄᴅᴇꜰɢʜɪᴊᴋʟᴍɴᴏᴘǫʀsᴛᴜᴠᴡxʏᴢ"
_TO_CAPS, _FROM_CAPS = str.maketrans(_LOW, _CAPS), str.maketrans(_CAPS, _LOW)
# commands, @usernames, links and e-mails must stay normal so they keep working
_KEEP = r"https?://\S+|t\.me/\S+|[\w.+-]+@[\w-]+\.\w+|(?<!\w)[/@]\w+(?:@\w+)?"
_PLAIN_RE = re.compile(f"({_KEEP})")
_HTML_RE = re.compile(rf"(<[^<>]*>|&#?\w+;|{_KEEP})")


def plain(text: str) -> str:
    """Small caps back to normal letters (for text a user copied from the bot)."""
    return text.translate(_FROM_CAPS)


def fancy_font(text, html_mode=False):
    if not isinstance(text, str):
        return text
    if html_mode and _BOLD_COMMENT_RE.search(text):  # commentary keeps normal letters, no small caps
        return "".join(x if i % 2 else fancy_font(x, True) for i, x in enumerate(_BOLD_COMMENT_RE.split(text)))
    out, skip = [], 0
    for i, part in enumerate((_HTML_RE if html_mode else _PLAIN_RE).split(text)):
        if i % 2:  # a protected piece
            tag = re.match(r"<(/?)(a|code|pre)\b", part) if html_mode else None
            if tag:  # nothing inside links (player names) or code (copyable text) is changed
                skip += -1 if tag.group(1) else 1
            out.append(part)
        else:
            out.append(part if skip > 0 else part.translate(_TO_CAPS))
    return "".join(out)


_HEAD_RE = re.compile(r"『\s*(.*?)\s*』", re.S)
_RULE_RE = re.compile(r"\n?^[ \t]*[━─]{6,}[ \t]*$", re.M)


_COMMENT_RE = re.compile(r"(<blockquote>(?:🎙 )?)<i>“(.*?)”</i></blockquote>", re.S)
_BOLD_COMMENT_RE = re.compile(r"(<blockquote>(?:🎙 )?<b>“.*?”</b></blockquote>)", re.S)


def commentary_font(text: str) -> str:
    """Quoted commentary in bold, not italic."""
    return _COMMENT_RE.sub(lambda m: f"{m.group(1)}<b>“{m.group(2)}”</b></blockquote>", text)


def restyle(text: str) -> str:
    """Old '『 TITLE 』 + divider line' posts -> '✦ TITLE' with the details in a quote block, no borders."""
    if not isinstance(text, str) or "<pre>" in text:
        return text
    text = commentary_font(text)
    headed = "『" in text
    text = _HEAD_RE.sub(lambda m: "✦ " + m.group(1), text)
    text = _RULE_RE.sub("", text).lstrip("\n")
    if headed and "<blockquote" not in text:
        head, sep, body = text.partition("\n")
        body = body.strip("\n")
        # only wrap when the header line closes all of its own tags
        if sep and body and _html_balanced(head) and _html_balanced(body):
            text = f"{head}\n<blockquote>{body}</blockquote>"
    return text


def _fancy_data(endpoint: str, data: dict) -> dict:
    if not endpoint.startswith(("send", "edit", "answerCallbackQuery")):
        return data
    data = dict(data)
    for key, ents in (("text", "entities"), ("caption", "caption_entities")):
        mode = data.get("parse_mode")
        mode = mode.upper() if isinstance(mode, str) else ""
        if key in data and not data.get(ents) and mode in ("", "HTML"):
            data[key] = fancy_font(restyle(data[key]) if mode == "HTML" else data[key], mode == "HTML")
    markup = data.get("reply_markup")
    if getattr(markup, "inline_keyboard", None):
        markup = markup.to_dict()
        for row in markup["inline_keyboard"]:
            for button in row:
                button["text"] = fancy_font(button["text"])
        data["reply_markup"] = markup
    media = data.get("media")
    if getattr(media, "caption", None) and not media.caption_entities:
        media = copy.copy(media)
        mode = media.parse_mode if isinstance(media.parse_mode, str) else ""
        with media._unfrozen():
            html_mode = mode.upper() == "HTML"
            media.caption = fancy_font(restyle(media.caption) if html_mode else media.caption, html_mode)
        data["media"] = media
    return data


# ---------- premium (custom) emoji ----------
PREMIUM_FILE = os.path.join(DATA_DIR, "premium_emoji.json")
try:
    with open(PREMIUM_FILE, encoding="utf-8") as _f:
        PREMIUM: dict = json.load(_f)  # normal emoji (without U+FE0F) -> custom emoji id
except (OSError, ValueError):
    PREMIUM = {}


def save_premium():
    with open(PREMIUM_FILE, "w", encoding="utf-8") as f:
        json.dump(PREMIUM, f, ensure_ascii=False)


def premium_html(text: str) -> str:
    """Swaps saved emoji for premium ones in HTML text (never inside tags, <code> or <pre>)."""
    if not PREMIUM or not text:
        return text
    keys = "|".join(re.escape(k) for k in sorted(PREMIUM, key=len, reverse=True))
    pat = re.compile(f"(?<!\u200d)({keys})\ufe0f?(?![\u200d\u20e3\U0001F3FB-\U0001F3FF])")
    out, skip = [], 0
    for part in re.split(r"(<[^>]*>)", text):
        if part.startswith("<"):
            tag = re.match(r"<(/?)(code|pre|tg-emoji)\b", part)
            if tag:
                skip += -1 if tag[1] else 1
        elif not skip:
            part = pat.sub(lambda m: f'<tg-emoji emoji-id="{PREMIUM[m[1]]}">{m[0]}</tg-emoji>', part)
        out.append(part)
    return "".join(out)


def _premium_data(endpoint: str, data: dict) -> dict:
    if not PREMIUM or not endpoint.startswith(("send", "edit")):
        return data
    data = dict(data)
    for key, ents in (("text", "entities"), ("caption", "caption_entities")):
        value, mode = data.get(key), data.get("parse_mode")
        if not isinstance(value, str) or data.get(ents):
            continue
        if isinstance(mode, str) and mode.upper() == "HTML":
            data[key] = premium_html(value)
        elif not isinstance(mode, str) or not mode:  # plain text: turn into HTML only if something changes
            escaped = html.escape(value, quote=False)
            swapped = premium_html(escaped)
            if swapped != escaped:
                data[key], data["parse_mode"] = swapped, "HTML"
    rich = data.get("rich_message")
    if isinstance(rich, dict) and rich.get("html"):
        data["rich_message"] = {**rich, "html": premium_html(rich["html"])}
    media = data.get("media")
    mode = getattr(media, "parse_mode", None)
    if (getattr(media, "caption", None) and not media.caption_entities
            and isinstance(mode, str) and mode.upper() == "HTML"):
        media = copy.copy(media)
        with media._unfrozen():
            media.caption = premium_html(media.caption)
        data["media"] = media
    return data


def install_font():
    original = ExtBot._do_post

    async def _do_post(self, endpoint, data, *args, **kwargs):
        plain = _fancy_data(endpoint, data)
        rich = _premium_data(endpoint, plain)
        try:
            return await original(self, endpoint, rich, *args, **kwargs)
        except BadRequest as e:
            if rich == plain or "not modified" in str(e).lower():
                raise
            logging.getLogger("cricket").warning("premium emoji refused, sending normal ones: %s", e)
            return await original(self, endpoint, plain, *args, **kwargs)

    ExtBot._do_post = _do_post


# ---------- helpers ----------
def link(uid: int, name: str) -> str:
    """Blue, bold name that opens the player's profile when tapped."""
    if -999999 <= uid <= -900000:  # /dummyteammatch player: no profile to open
        return f"<b>{html.escape(name)}</b>"
    return f'<a href="tg://user?id={uid}"><b>{html.escape(name)}</b></a>'


def big_nm(p) -> str:
    """CAPITAL bold name for the bowling / batting posters."""
    return link(p.uid, _card_upper(p.name))


def nm(p: Player) -> str:
    return link(p.uid, p.name)


async def _retry(fn, *a, **k):
    """Telegram allows ~20 messages a minute per group: on flood control wait and try again."""
    for _ in range(3):
        try:
            return await fn(*a, **k)
        except RetryAfter as e:
            wait = e.retry_after
            wait = wait.total_seconds() if hasattr(wait, "total_seconds") else float(wait)
            await asyncio.sleep(min(wait + 0.5, 30))
    return await fn(*a, **k)


SETUP_STATES = ("host", "mode", "lobby", "captains", "overs", "toss_call", "toss_choice", "dummy", "closed")


def note_setup(chat_id, m):
    """Remembers a setup message of a team match, to be deleted after TOSS DECIDED."""
    g = tgames.get(chat_id)
    if g is not None and m is not None and g.state in SETUP_STATES:
        g.__dict__.setdefault("setup_ids", set()).add(m.message_id)
    return m


async def clear_setup(ctx, chat_id, ids):
    for mid in ids:
        try:
            await _retry(ctx.bot.delete_message, chat_id, mid)
        except TelegramError:
            pass  # already deleted, or older than Telegram allows


def take_setup(g) -> list:
    """The messages of the setup step that is ending (take them before sending the next step's message)."""
    return sorted(g.__dict__.pop("setup_ids", ()))


def drop_setup(ctx, chat_id, ids):
    """Deletes a finished step's messages in the background, once the next step's message is up."""
    if ids:
        ctx.application.create_task(clear_setup(ctx, chat_id, ids))


async def say(ctx, chat_id, text, markup=None):
    return note_setup(chat_id, await _retry(ctx.bot.send_message, chat_id, text, parse_mode=HTML,
                                            reply_markup=markup))


class Generating:
    """A temporary 'generating...' message for slow pictures. It is posted before the picture work starts and
    deleted as soon as the picture is ready (or failed), right before the real post goes out:

        async with Generating(ctx, chat_id, "📊 <b>Generating scorecard...</b>"):
            png = await asyncio.to_thread(make_picture)
        await send_photo(...)

    or step by step: g = Generating(...); await g.start(); ...; await g.stop()  (stop() is safe to call twice).
    It never raises: if the note can't be sent or deleted the picture is made and sent as usual."""

    def __init__(self, ctx, chat_id, text="⏳ <b>Generating...</b>"):
        self.ctx, self.chat_id, self.text, self.msg = ctx, chat_id, text, None

    async def start(self):
        return self  # "Generating..." notes are switched off everywhere: nothing is sent

    async def stop(self):
        self.msg = None

    async def __aenter__(self):
        return await self.start()

    async def __aexit__(self, *exc):
        await self.stop()
        return False


# ---- every edit of a picture message shows a short "Generating..." note ----
import contextvars
import types as _types

_GEN_SKIP = contextvars.ContextVar("gen_skip", default=False)  # set where a caller already shows its own note
_GEN_ACTIVE: set = set()  # chats that already have a note up (quick edits in a row share it)
PHOTO_EDIT_BUDGET = 4.0  # seconds: note + edit, then the note is deleted


def _install_photo_edit_notes():  # (not called any more: the Generating notes are removed)
    """Whenever the bot edits a message that carries a picture/video/GIF (caption edit or media swap), it first
    posts '🖼 Generating...', does the edit (held to ~4 s) and then deletes the note. Done once, on the Bot
    class, so every mode (solo, team, tournament, club, auction) gets it without changing its own code.
    Edits of plain text messages, inline-mode messages and the backup document are left alone."""
    from telegram import Bot
    if getattr(Bot, "_gen_note_patched", False):
        return

    def make(orig, kind):
        async def patched(self, *a, **kw):
            chat_id = kw.get("chat_id", a[0] if a else None)
            media = kw.get("media", a[3] if (kind == "media" and len(a) > 3) else None)
            skip = (_GEN_SKIP.get() or chat_id is None or chat_id in _GEN_ACTIVE
                    or (kind == "media" and type(media).__name__ == "InputMediaDocument"))
            if skip:
                return await orig(self, *a, **kw)
            _GEN_ACTIVE.add(chat_id)
            gen = await Generating(_types.SimpleNamespace(bot=self), chat_id,
                                   "🖼 <b>Generating...</b>").start()
            try:
                return await asyncio.wait_for(orig(self, *a, **kw), PHOTO_EDIT_BUDGET - 0.5)
            except asyncio.TimeoutError:
                raise TimedOut("picture edit took too long")
            finally:
                _GEN_ACTIVE.discard(chat_id)
                await gen.stop()
        return patched

    for name, kind in (("edit_message_caption", "caption"), ("edit_message_media", "media")):
        orig = getattr(Bot, name, None)
        if orig:
            setattr(Bot, name, make(orig, kind))
    Bot._gen_note_patched = True


async def send_potm(ctx, chat_id, potm):
    """Player of the Match: the winner's profile photo on the Matrix POTM picture, name on the plate.
    Falls back to the saved 'potm' media (if any) when the picture cannot be made or sent."""
    caption = f"🏆 <b>PLAYER OF THE MATCH</b>\n{nm(potm)}"
    try:
        if make_potm_image is not None:
            avatar = None
            async with Generating(ctx, chat_id, "🏆 <b>Generating Player of the Match...</b>"):
                if potm.uid > 0:
                    try:
                        photos = await ctx.bot.get_user_profile_photos(potm.uid, limit=1)
                        if photos.total_count and photos.photos:
                            f = await ctx.bot.get_file(photos.photos[0][-1].file_id)
                            avatar = bytes(await f.download_as_bytearray())
                    except Exception:
                        avatar = None  # no photo / hidden by privacy: the picture uses a default silhouette
                buf = await asyncio.to_thread(make_potm_image, potm.name, avatar)
            if buf is not None:
                return await _retry(ctx.bot.send_photo, chat_id, buf, caption=caption, parse_mode=HTML)
    except Exception:
        logging.getLogger("cricket").exception("potm picture failed")
    if MEDIA.get("potm"):
        return await say_media(ctx, chat_id, "potm", caption)


async def say_media(ctx, chat_id, key, text, markup=None):
    """Send text with the saved image/video/GIF for `key`; plain text if none."""
    files = MEDIA.get(key)
    m = random.choice(files) if files else None  # several files per key: pick one at random
    if m:
        kind, fid = m.split(":", 1)
        send = {"photo": ctx.bot.send_photo, "video": ctx.bot.send_video,
                "animation": ctx.bot.send_animation}[kind]
        try:
            return note_setup(chat_id, await _retry(send, chat_id, fid, caption=text, parse_mode=HTML,
                                                    reply_markup=markup))
        except Exception:
            pass
    return await say(ctx, chat_id, text, markup)


# ---- short-lived messages: the bot deletes them once they are no longer needed ----
TMP: dict = {}  # chat_id -> [(tag, message_id)]


def _track(chat_id, tag, m):
    # Only these short-lived messages are deleted later by sweep():
    #   "toss"      - toss call, toss result, bat/bowl question (+ acceptance / timeout notes)
    #   "lobbywarn" - the lobby countdown warning
    # Everything else (bowling call, face the ball, results, etc.) is never deleted.
    # (tag="bowl"/"bat" are still passed by call_bowl/call_bat; add them to the tuple below
    #  if you ever want those prompts removed after each ball.)
    if m is not None and tag in ("toss", "lobbywarn"):
        TMP.setdefault(chat_id, []).append((tag, m.message_id))
    return m


async def say_tmp(ctx, chat_id, text, markup=None, tag=""):
    """Like say(), but the message is remembered so sweep() can delete it later."""
    return _track(chat_id, tag, await say(ctx, chat_id, text, markup))


CALL_MSG: dict = {}  # chat_id -> message id of the latest "BOWLING CALL" post
FACE_MSG: dict = {}  # chat_id -> message id of the latest "FACE THE BALL" post (the "Return to GC" button jumps to it)
_GC_BASE: dict = {}  # chat_id -> https://t.me/... link of the group ("" = no link available)


async def say_media_tmp(ctx, chat_id, key, text, markup=None, tag=""):
    """Like say_media(), but the message is remembered so sweep() can delete it later."""
    m = await say_media(ctx, chat_id, key, text, markup)
    if key == "bowling_call" and m is not None:
        CALL_MSG[chat_id] = m.message_id
    elif key == "face_ball" and m is not None:
        FACE_MSG[chat_id] = m.message_id
    return _track(chat_id, tag, m)


async def gc_markup(ctx, chat_id: int, target: dict = None):
    """A 'Return to GC' button under the bowler's 'Delivery locked' DM: opens the group, right at the
    bowling call. Public group -> t.me/<username>; private supergroup -> t.me/c/<id>; else the invite link."""
    base = _GC_BASE.get(chat_id)
    if base is None:
        base = ""
        try:
            c = await ctx.bot.get_chat(chat_id)
            if c.username:
                base = f"https://t.me/{c.username}"
            elif str(chat_id).startswith("-100"):
                base = f"https://t.me/c/{str(chat_id)[4:]}"
            else:
                base = c.invite_link or ""
        except TelegramError:
            pass
        _GC_BASE[chat_id] = base
    if not base:
        return None
    mid = (FACE_MSG if target is None else target).get(chat_id)
    jump = "/c/" in base or not ("/+" in base or "joinchat" in base)  # invite links can't take a message id
    url = f"{base}/{mid}" if mid and jump else base
    return Markup([[Btn("↩️ Return to Group", url=url)]])


KEEP_ALL_MESSAGES = True  # True = the bot never deletes its own messages during a match


async def sweep(ctx, chat_id, tag=None):
    """Used to delete the short-lived messages of this chat. Nothing is deleted any more: every
    message the bot sends stays in the chat. Set KEEP_ALL_MESSAGES = False to get the old
    clean-up behaviour back."""
    if KEEP_ALL_MESSAGES:
        TMP.pop(chat_id, None)
        return
    keep, drop = [], []
    for t, mid in TMP.pop(chat_id, []):
        (drop if tag is None or t == tag else keep).append((t, mid))
    if keep:
        TMP[chat_id] = keep
    for _, mid in drop:
        try:
            await ctx.bot.delete_message(chat_id, mid)
        except Exception:
            pass


async def _sweep_job(ctx):
    await sweep(ctx, ctx.job.data)


def toss_done_text(who: str, choice: str) -> str:
    icon, word = ("🏏", "bat") if choice == "bat" else ("⚾", "bowl")
    return f"🪙 {who} won the toss and chose to <b>{word}</b> first. {icon}"


# (runs, media key, fallback media key, headline)  - highest first
MILESTONES = [
    (200, "double_century", "century", "👑 <b>𝗗𝗢𝗨𝗕𝗟𝗘 𝗖𝗘𝗡𝗧𝗨𝗥𝗬</b>\n{q}{who} smashes 200 off {balls} balls!"),
    (150, "one_fifty", "century", "⚡ <b>𝟭𝟱𝟬 𝗨𝗣</b>\n{q}{who} reaches 150 off {balls} balls!"),
    (100, "century", "fifty", "💯 <b>𝗖𝗘𝗡𝗧𝗨𝗥𝗬</b>\n{q}{who} reaches 100 off {balls} balls!"),
    (50, "fifty", None, "🌟 <b>𝗛𝗔𝗟𝗙 𝗖𝗘𝗡𝗧𝗨𝗥𝗬</b>\n{q}{who} reaches 50 off {balls} balls!"),
]


SHOT_HEAD = {0: "⚪ <b>𝗗𝗢𝗧 𝗕𝗔𝗟𝗟</b>", 1: "🏃 <b>𝗦𝗜𝗡𝗚𝗟𝗘</b>", 2: "🏃 <b>𝗧𝗪𝗢 𝗥𝗨𝗡𝗦</b>",
             3: "⚡ <b>𝗧𝗛𝗥𝗘𝗘 𝗥𝗨𝗡𝗦</b>", 4: "🔥 <b>𝗙𝗢𝗨𝗥</b>", 5: "⭐ <b>𝗙𝗜𝗩𝗘 𝗥𝗨𝗡𝗦</b>",
             6: "🚀 <b>𝗦𝗜𝗫</b>"}


def shot_text(shot: int, said: str, bat, runs: int, balls: int, bowl, extra: str = "") -> str:
    return (f"{SHOT_HEAD[shot]}\n{quote_block(said)}\n"
            f"🏏 {nm(bat)}  <b>{runs}</b> ({balls}b){extra}")


def out_text(head: str, quote: str, rows: str) -> str:
    """Wicket / duck post. `quote` is already HTML-safe."""
    return f"{head}\n<blockquote><i>“{quote}”</i></blockquote>\n<blockquote>{rows}</blockquote>"


async def celebrate(ctx, g, bat, before: int):
    """Announce 50 / 100 / 150 / 200 when `bat` has just crossed it (before = runs before the ball).
    A new milestone with no media of its own re-uses the media of the one below it."""
    for mark, key, fallback, text in MILESTONES:
        if before < mark <= bs_runs(g, bat):
            use = next((k for k in (key, fallback, "fifty") if k and MEDIA.get(k)), key)
            await say_media(ctx, g.chat_id, use, text.format(
                who=nm(bat), balls=bs_balls(g, bat), q=quote_block(random.choice(MILESTONE_QUOTES[mark]))))
            return


def norm_key(raw):
    return ALIASES.get("".join(c for c in raw.lower() if c.isalnum()))


def media_of(m):
    if not m:
        return None
    if m.photo:
        return "photo:" + m.photo[-1].file_id
    if m.animation:
        return "animation:" + m.animation.file_id
    if m.video:
        return "video:" + m.video.file_id
    return None


def save_media_file():
    STORE.save_json("media", MEDIA)


def owner_ok(update, strict: bool = False, perm: str = None) -> bool:
    """Owners, plus sudo users (given access with /sudo) unless strict (backup / restore)."""
    uid = update.effective_user.id
    if uid in OWNER_IDS:
        return True
    return not strict and has_perm(uid, perm)


# ---------- /sudoaccess: per-person rights ----------
PERMS = {"ban": "🔨 Ban / Unban", "files": "🖼 Media files", "cash": "💰 Add cash",
         "broadcast": "📣 Broadcast", "links": "🔗 Playzone / Channel links",
         "matches": "🏏 Match control", "penalty": "⚖️ Penalty"}
SUDOACCESS = {int(k): list(v) for k, v in STORE.load_json("sudoaccess", {}).items()}


def has_perm(uid: int, perm: str) -> bool:
    """Owners: everything. A person set up with /sudoaccess: only the ticked rights.
    A sudo user never set up there keeps full sudo access, as before."""
    if uid in OWNER_IDS:
        return True
    if uid in SUDOACCESS:
        return perm in SUDOACCESS[uid]
    return bool(auction_mode and auction_mode.is_sudo(uid))


def _save_access():
    STORE.save_json("sudoaccess", {str(k): v for k, v in SUDOACCESS.items()})
    backup_soon()


def _access_view(uid: int):
    have = [p for p in PERMS if has_perm(uid, p)]
    rows = [[InlineKeyboardButton(("✅ " if p in have else "❌ ") + label, callback_data=f"sx:{uid}:{p}")]
            for p, label in PERMS.items()]
    rows.append([InlineKeyboardButton("✔️ All", callback_data=f"sx:{uid}:_all"),
                 InlineKeyboardButton("✖️ None", callback_data=f"sx:{uid}:_none")])
    text = (f"🛡 <b>SUDO ACCESS</b>\n{LINE}\n👤 {link(uid, known_name(uid))}\n🆔 <code>{uid}</code>\n\n"
            "Tap a right to turn it on or off.")
    return text, Markup(rows)


def known_name(uid: int) -> str:
    for hit in known_unames.values():
        if hit[0] == uid:
            return hit[1]
    return str(uid)


async def sudoaccess_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/sudoaccess (reply) | @username | <id>  - owner only."""
    if update.effective_user.id not in OWNER_IDS:
        return
    hit = await _ban_target(update, ctx)
    if not hit or hit[0] <= 0:
        await update.message.reply_text("Usage: reply to a user with /sudoaccess, or /sudoaccess @username / <user id>")
        return
    if hit[0] in OWNER_IDS:
        await update.message.reply_text("👑 Owners already have every right.")
        return
    text, kb = _access_view(hit[0])
    await update.message.reply_text(text, reply_markup=kb, parse_mode=HTML)


async def sudoaccess_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if q.from_user.id not in OWNER_IDS:
        await q.answer("Owners only.", show_alert=True)
        return
    _, raw, perm = q.data.split(":")
    uid = int(raw)
    have = [p for p in PERMS if has_perm(uid, p)]
    if perm == "_all":
        have = list(PERMS)
    elif perm == "_none":
        have = []
    elif perm in have:
        have.remove(perm)
    else:
        have.append(perm)
    SUDOACCESS[uid] = have
    _save_access()
    await q.answer("Saved")
    text, kb = _access_view(uid)
    await edit_any(q.message, text, reply_markup=kb, parse_mode=HTML)


# ---------- Play Zone (its own setting: not linked with auction or registration groups) ----------
PLAYZONE_LINK = "https://t.me/+2QKC82TNZSk0YjNl"  # Play Zone group (change with /setplayzone)
CHANNEL_LINK = "https://t.me/MatrixXParadise"  # welcome-message Channel button (change with /setchannel)


def _zone_data() -> dict:
    return STORE.load_json("playzone", {})


def _zone_save(data: dict):
    STORE.save_json("playzone", {k: v for k, v in data.items() if v})


def playzone_link() -> str:
    """Link set with /setplayzone (saved in playzone.json), else PLAYZONE_LINK above."""
    return _zone_data().get("link", "") or PLAYZONE_LINK


def channel_link() -> str:
    """Link set with /setchannel (saved in playzone.json), else CHANNEL_LINK above.
    Not linked with the auction registration channel (that one is /setaucchannel)."""
    return _zone_data().get("channel", "") or CHANNEL_LINK


def _make_link(ref: str, c=None) -> str:
    if ref.startswith(("http://", "https://")):
        return ref
    if ref.startswith("@"):
        return "https://t.me/" + ref[1:]
    if c is not None:
        return f"https://t.me/{c.username}" if c.username else (c.invite_link or "")
    return ""


async def _set_zone_link(update, ctx, key: str, label: str, cmdname: str, in_group_ok: bool):
    """Shared by /setplayzone and /setchannel. Saves {key: link} in playzone.json."""
    if not owner_ok(update, perm="links"):
        return
    msg, chat = update.message, update.effective_chat
    args = ctx.args
    data = _zone_data()
    if args and args[0].lower() in ("off", "remove", "clear", "none"):
        data.pop(key, None)
        _zone_save(data)
        await msg.reply_text(f"🗑 {label} removed.")
        await auto_backup(ctx)
        return
    if not args and (chat.type == ChatType.PRIVATE or not in_group_ok):
        cur = (playzone_link() if key == "link" else channel_link()) or "not set"
        await msg.reply_text(
            f"{label}: {cur}\n\nSet it: /{cmdname} <link | @username"
            + (" | chat id>" if in_group_ok else ">")
            + (f"\nOr send /{cmdname} inside the group itself." if in_group_ok else "")
            + f"\nRemove: /{cmdname} off", disable_web_page_preview=True)
        return
    ref = args[0] if args else str(chat.id)
    c = None
    if not ref.startswith(("http://", "https://", "@")):
        try:
            c = await ctx.bot.get_chat(int(ref) if ref.lstrip("-").isdigit() else ref)
        except Exception:
            c = None
    link = _make_link(ref, c)
    if not link:
        await msg.reply_text(f"🚫 I couldn't make a link from that. Send the link instead:\n"
                             f"/{cmdname} https://t.me/yourlink")
        return
    data[key] = link
    _zone_save(data)
    await msg.reply_text(f"✅ {label} set: {link}\nIt shows on the bot's welcome message (DM).",
                         disable_web_page_preview=True)
    await auto_backup(ctx)


async def setplayzone(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/setplayzone <link | @group | chat id> - owner: the 🏟 Playzone button on the welcome message."""
    await _set_zone_link(update, ctx, "link", "🏟 Play Zone", "setplayzone", True)


async def setchannel(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/setchannel <link | @channel> - owner: the 📢 Channel button on the welcome message."""
    await _set_zone_link(update, ctx, "channel", "📣 Channel", "setchannel", False)


async def addfile(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/addfile 6  - reply to a photo/video/GIF, or send it with this caption."""
    msg = update.message
    if not owner_ok(update, perm="files"):
        return
    parts = (msg.text or msg.caption or "").split(maxsplit=1)
    key = norm_key(parts[1]) if len(parts) > 1 else None
    if not key:
        await msg.reply_text("Usage: reply to a photo/video/GIF with\n/addfile <key>\n\n"
                             f"Keys: {KEY_HELP}")
        return
    val = media_of(msg) or media_of(msg.reply_to_message)
    if not val:
        await msg.reply_text("Reply to a photo/video/GIF with /addfile "
                             f"{parts[1]}, or send the media with that caption.")
        return
    files = MEDIA.setdefault(key, [])
    if val in files:
        await msg.reply_text(f"That file is already saved for <b>{key}</b>.", parse_mode=HTML)
        return
    files.append(val)
    save_media_file()
    await auto_backup(ctx)
    await msg.reply_text(f"✅ Saved for <b>{key}</b> (file #{len(files)}). "
                         f"It now has <b>{len(files)}</b> file{'s' if len(files) != 1 else ''}; "
                         "one is sent at random each time.", parse_mode=HTML)


# ---------- /addpng: template pictures + fonts kept in Telegram, not in the repo ----------
# Send each file AS A FILE (not as a photo) with the caption /addpng  (or reply to it with /addpng).
# It is saved in DATA_DIR/assets and its Telegram file_id is remembered in pngs.json, so after a restart
# on a host that wipes the disk the bot downloads the missing files again by itself.
ASSET_DIR = os.path.join(DATA_DIR, "assets")
ASSET_EXT = (".png", ".jpg", ".jpeg", ".ttf")
ASSET_NAMES = ("summary_template.png", "score_template.png", "teams_banner.png", "batting_lineup.png",
               "bowling_lineup.png", "board_purple.png", "board_orange.png", "board_mvp.png",
               "potm_template.png", "solo_arena_full.png", "solo_arena_small.png", "usercard_template.png",
               "usercard_jersey.png", "award_purple_cap.png", "award_orange_cap.png", "award_mvp.png",
               "Poppins-Bold.ttf", "Poppins-BoldItalic.ttf", "Montserrat-Italic.ttf",
               "card_common.png", "card_uncommon.png", "card_rare.png", "card_epic.png", "card_legendary.png",
               "match_poster_bg.jpg")


def _asset_ids() -> dict:
    d = STORE.load_json("pngs", {})
    return d if isinstance(d, dict) else {}


def restore_assets():
    """At start-up: download every /addpng file that is not on the disk any more (before the bot serves anyone)."""
    import urllib.parse
    import urllib.request
    ids = _asset_ids()
    missing = [n for n in ids if not os.path.isfile(os.path.join(ASSET_DIR, n))]
    if not missing:
        return
    os.makedirs(ASSET_DIR, exist_ok=True)
    api = f"https://api.telegram.org/bot{TOKEN}"
    for name in missing:
        try:
            with urllib.request.urlopen(f"{api}/getFile?file_id={urllib.parse.quote(ids[name])}", timeout=30) as r:
                path = json.load(r)["result"]["file_path"]
            with urllib.request.urlopen(f"https://api.telegram.org/file/bot{TOKEN}/{path}", timeout=120) as r:
                data = r.read()
            with open(os.path.join(ASSET_DIR, name), "wb") as f:
                f.write(data)
            print(f"[assets] restored {name}")
        except Exception as e:
            print(f"[assets] could not restore {name}: {e}")


def _asset_present(name) -> bool:
    here = os.path.dirname(os.path.abspath(__file__))
    return any(os.path.isfile(os.path.join(d, name))
               for d in (ASSET_DIR, os.path.join(here, "assets"), here))


async def addpng(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/addpng  - send a template picture / font as a FILE with this caption (or reply to the file with it).
    /addpng <name> saves it under another name.  /addpng list  shows what is missing."""
    msg = update.message
    if not owner_ok(update, perm="files"):
        return
    arg = " ".join(ctx.args or []).strip() if ctx.args else " ".join((msg.caption or "").split()[1:]).strip()
    if arg.lower() == "list":
        ids = _asset_ids()
        rows = [f"{'✅' if _asset_present(n) else '❌'} {n}" + (" · in Telegram" if n in ids else "") for n in ASSET_NAMES]
        extra = [n for n in ids if n not in ASSET_NAMES]
        await msg.reply_text("🖼 <b>Template files</b>\n" + "\n".join(rows) +
                             ("\n\nExtra: " + ", ".join(extra) if extra else "") +
                             "\n\nSend a file with the caption /addpng to add or replace one.", parse_mode=HTML)
        return
    doc = msg.document or (msg.reply_to_message.document if msg.reply_to_message else None)
    if not doc:
        if msg.photo or (msg.reply_to_message and msg.reply_to_message.photo):
            await msg.reply_text("⚠️ Telegram shrinks photos. Send the picture as a <b>File</b> "
                                 "(attach → File / 'Send without compression') with the caption /addpng.", parse_mode=HTML)
        else:
            await msg.reply_text("Send the picture or font as a <b>File</b> with the caption /addpng "
                                 "(or reply to it with /addpng). /addpng list shows what is missing.", parse_mode=HTML)
        return
    name = os.path.basename(arg or doc.file_name or "")
    name = re.sub(r"[^A-Za-z0-9._ ()-]", "_", name).strip()
    if not name.lower().endswith(ASSET_EXT):
        await msg.reply_text("Only .png, .jpg and .ttf files can be added. Name it e.g. <code>/addpng board_mvp.png</code>.",
                             parse_mode=HTML)
        return
    try:
        os.makedirs(ASSET_DIR, exist_ok=True)
        f = await ctx.bot.get_file(doc.file_id)
        await f.download_to_drive(os.path.join(ASSET_DIR, name))
    except Exception as e:
        await msg.reply_text(f"❌ Could not download it: {e}")
        return
    ids = _asset_ids()
    ids[name] = doc.file_id
    STORE.save_json("pngs", ids)
    await auto_backup(ctx)
    note = "" if name in ASSET_NAMES else "\n(that name is not one the bot uses - check /addpng list)"
    await msg.reply_text(f"✅ Saved <b>{html.escape(name)}</b>. It is used from now on and survives restarts.{note}",
                         parse_mode=HTML)


async def delpng(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/delpng <name> - forget a file added with /addpng."""
    if not owner_ok(update, perm="files"):
        return
    name = " ".join(ctx.args or []).strip()
    ids = _asset_ids()
    if name not in ids:
        await update.message.reply_text("Usage: /delpng <name>  (see /addpng list)")
        return
    ids.pop(name)
    STORE.save_json("pngs", ids)
    try:
        os.remove(os.path.join(ASSET_DIR, name))
    except OSError:
        pass
    await auto_backup(ctx)
    await update.message.reply_text(f"🗑 Removed {name}.")


async def delfile(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not owner_ok(update, perm="files"):
        return
    args = list(ctx.args)
    num = int(args.pop()) if len(args) > 1 and args[-1].isdigit() else None
    key = norm_key(" ".join(args))
    files = MEDIA.get(key) if key else None
    if not files:
        await update.message.reply_text("Usage: /delfile <key>  (all files)\n"
                                        "or /delfile <key> <number>  (one file; see /files)")
    elif num is None:
        MEDIA.pop(key)
        save_media_file()
        await auto_backup(ctx)
        await update.message.reply_text(f"🗑 Removed all {len(files)} file(s) of {key}.")
    elif 1 <= num <= len(files):
        files.pop(num - 1)
        if not files:
            MEDIA.pop(key)
        save_media_file()
        await auto_backup(ctx)
        await update.message.reply_text(f"🗑 Removed file #{num} of {key}.")
    else:
        await update.message.reply_text(f"{key} has {len(files)} file(s). Pick 1-{len(files)}.")


async def showfile(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/showfile <key> [number] - sends the file(s) saved for that key (e.g. /showfile 1 = the 1-run media)."""
    if not owner_ok(update, perm="files"):
        return
    msg = update.message
    args = list(ctx.args)
    num = int(args.pop()) if len(args) > 1 and args[-1].isdigit() else None
    key = norm_key(" ".join(args)) if args else None
    files = MEDIA.get(key) if key else None
    if not files:
        await msg.reply_text("Usage: /showfile <key> [number]\n"
                             "e.g. /showfile 1  or  /showfile 6 2\n"
                             "No file is saved for that key (see /files).")
        return
    if num is not None and not 1 <= num <= len(files):
        await msg.reply_text(f"{key} has {len(files)} file(s). Pick 1-{len(files)}.")
        return
    picks = [(num, files[num - 1])] if num else list(enumerate(files, 1))
    senders = {"photo": msg.reply_photo, "video": msg.reply_video, "animation": msg.reply_animation}
    for i, m in picks:
        kind, fid = m.split(":", 1)
        try:
            await senders[kind](fid, caption=f"📁 <b>{key}</b> · file #{i} of {len(files)}", parse_mode=HTML)
        except Exception as e:
            await msg.reply_text(f"❌ Couldn't send file #{i} of {key}: {e}")


_BK = {"job": None, "due": 0.0, "jq": None, "warned": False}


async def _backup_soon_job(ctx):
    _BK["job"] = None
    await full_backup(ctx)


def backup_soon(delay: float = 4):
    """Refresh the pinned Telegram backup a few seconds after something important changed
    (player registration, Cash, auction state) instead of waiting for the 3-minute timer.
    Calls close together are merged into one backup."""
    jq = _BK["jq"]
    if not jq:
        return
    due = time.time() + delay
    job = _BK["job"]
    if job is not None and _BK["due"] <= due:
        return  # one is already coming sooner
    if job is not None:
        job.schedule_removal()
    _BK["due"], _BK["job"] = due, jq.run_once(_backup_soon_job, delay, name="backup-soon")


async def _final_flush(app):
    """Bot is stopping (restart / redeploy): save everything and push one last backup."""
    try:
        _bstat_save(True)
    except Exception:
        pass
    try:
        persist_live_team_matches(force=True)
        persist_matches()
        import tournament_mode
        tournament_mode.flush()
    except Exception:
        pass
    try:
        if auction_mode:
            auction_mode.save_auctions(force=True)
        import types
        await full_backup(types.SimpleNamespace(bot=app.bot), force=True)
    except Exception as e:
        print("[backup] final backup failed:", e)


async def full_backup(ctx, force=False):
    """Keep ONE pinned zip (stats + media + settings) in the owner's DM up to date."""
    global _LAST_SIG
    if STORE.kind != "sqlite" or not BACKUP_OK or not BACKUP_CHAT_ID:
        if STORE.kind == "sqlite" and not _BK.get("warned"):
            _BK["warned"] = True
            print("[backup] Telegram backup is OFF (BACKUP_OK=%s, BACKUP_CHAT_ID=%s): registrations, "
                  "cash and stats will be LOST when the host wipes the disk. Set MONGO_URI, or make sure "
                  "the owner has started the bot in DM." % (BACKUP_OK, BACKUP_CHAT_ID))
        return  # (with MongoDB there is nothing to zip: the data is already in the database)
    if not force and any(g.tour for g in tgames.values()):
        if time.time() - _BK.get("last_live", 0) < 900:
            return  # a tournament match is live: building/uploading the zip would stall it, so max once per 15 min
        _BK["last_live"] = time.time()
    try:
        from telegram import InputMediaDocument
        db.commit()
        files = ("media.json", "pngs.json") + AUCTION_BACKUP_FILES
        sig = persist.signature(DATA_DIR, db, files)
        if sig == _LAST_SIG and not force:
            return
        path = persist.build_zip(DATA_DIR, db, files)
        if not path:
            return
        caption = "🗂 Auto-backup · stats, media & settings · " + time.strftime("%d %b %H:%M UTC", time.gmtime())
        old = (await ctx.bot.get_chat(BACKUP_CHAT_ID)).pinned_message
        if old and old.document and old.document.file_name == persist.BACKUP_NAME:
            try:  # update the pinned file in place: no new messages, no pin notices
                with open(path, "rb") as f:
                    await ctx.bot.edit_message_media(
                        chat_id=BACKUP_CHAT_ID, message_id=old.message_id,
                        media=InputMediaDocument(f, filename=persist.BACKUP_NAME, caption=caption))
                _LAST_SIG = sig
                return
            except Exception:
                pass  # fall through: send a fresh copy and pin it
        with open(path, "rb") as f:
            sent = await ctx.bot.send_document(BACKUP_CHAT_ID, f, filename=persist.BACKUP_NAME,
                                               caption=caption, disable_notification=True)
        await ctx.bot.pin_chat_message(BACKUP_CHAT_ID, sent.message_id, disable_notification=True)
        _LAST_SIG = sig
    except Exception as e:
        print("Auto-backup failed:", e)


async def auto_backup(ctx):
    """Called after /addfile and /delfile: back everything up right away."""
    await full_backup(ctx, force=True)


async def backup_job(ctx):
    await full_backup(ctx)


async def backup_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/backup - owner gets media.json and stats.db as files."""
    if not owner_ok(update, strict=True):
        return
    import tempfile
    if STORE.kind == "mongo":  # data lives in MongoDB: send a JSON snapshot as an extra safety copy
        path = os.path.join(tempfile.gettempdir(), "matrix_mongo_backup.json")
        with open(path, "w", encoding="utf-8") as f:
            json.dump(STORE.export_all(), f)
        with open(path, "rb") as f:
            await update.message.reply_document(f, filename="matrix_mongo_backup.json")
        os.remove(path)
        await update.message.reply_text(
            "✅ Snapshot sent. Your live data is stored in MongoDB, so a server move needs no restore - "
            "just use the same MONGO_URI. To load this file into a database: reply to it with /restore.")
        return
    db.commit()
    with open(MEDIA_FILE, "rb") as f:
        await update.message.reply_document(f, filename="media.json")
    tmp = os.path.join(tempfile.gettempdir(), "stats.db")
    if os.path.exists(tmp):
        os.remove(tmp)
    dst = sqlite3.connect(tmp)
    db.backup(dst)  # consistent copy even while the bot is running
    dst.close()
    with open(tmp, "rb") as f:
        await update.message.reply_document(f, filename="stats.db")
    for name in AUCTION_BACKUP_FILES:  # Auction mode settings (sudo list, tournament, media choices)
        path = os.path.join(DATA_DIR, name)
        if os.path.exists(path):
            with open(path, "rb") as f:
                await update.message.reply_document(f, filename=name)
    media_dir = os.path.join(DATA_DIR, "auction_media")
    if os.path.isdir(media_dir) and os.listdir(media_dir):  # files added with /addfile in auction chats
        import shutil
        archive = shutil.make_archive(os.path.join(tempfile.gettempdir(), "auction_media"),
                                      "zip", media_dir)
        with open(archive, "rb") as f:
            await update.message.reply_document(f, filename="auction_media.zip")
    await update.message.reply_text(
        "✅ Backup sent. On the new server, send each file back with /restore "
        "(reply to the file), then restart the bot.")


async def restore_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/restore - reply to a media.json or stats.db backup file."""
    if not owner_ok(update, strict=True):
        return
    doc = update.message.reply_to_message and update.message.reply_to_message.document
    allowed = ("media.json", "pngs.json", "stats.db", "auction_media.zip", "matrix_mongo_backup.json") + AUCTION_BACKUP_FILES
    if not doc or doc.file_name not in allowed:
        await update.message.reply_text("Reply to a backed-up file (media.json, stats.db, "
                                        "auction_*.json / auction_media.zip) with /restore")
        return
    if STORE.kind == "mongo":  # load a snapshot or an old backup file into MongoDB (replaces matching data)
        import shutil
        import tempfile
        tmpdir = tempfile.mkdtemp()
        path = os.path.join(tmpdir, doc.file_name)
        try:
            await (await ctx.bot.get_file(doc.file_id)).download_to_drive(path)
            if doc.file_name == "matrix_mongo_backup.json":
                with open(path, encoding="utf-8") as f:
                    STORE.import_all(json.load(f))
            elif doc.file_name == "auction_media.zip":
                await update.message.reply_text("ℹ️ auction_media.zip is not used with MongoDB. Nothing to restore.")
                return
            else:
                STORE.import_from_dir(tmpdir, overwrite=True)
            await update.message.reply_text(f"✅ {doc.file_name} restored into MongoDB. Restart the bot to reload.")
        except Exception as e:
            await update.message.reply_text(f"❌ Restore failed: {e}")
        finally:
            shutil.rmtree(tmpdir, ignore_errors=True)
        return
    path = os.path.join(DATA_DIR, "restore_tmp")
    await (await ctx.bot.get_file(doc.file_id)).download_to_drive(path)
    try:
        if doc.file_name == "media.json":
            with open(path) as f:
                data = json.load(f)
            MEDIA.clear()
            MEDIA.update({k: ([v] if isinstance(v, str) else list(v))
                          for k, v in data.items() if v})
            save_media_file()
            await update.message.reply_text(f"✅ Restored media for {len(MEDIA)} keys.")
        elif doc.file_name == "stats.db":
            src = sqlite3.connect(path)
            src.backup(db)
            src.close()
            await update.message.reply_text("✅ Stats restored. Restart the bot to reload.")
        elif doc.file_name == "auction_media.zip":
            import shutil
            shutil.unpack_archive(path, os.path.join(DATA_DIR, "auction_media"), "zip")
            await update.message.reply_text("✅ Auction media restored. Restart the bot.")
        else:  # auction settings json
            import shutil
            shutil.copy(path, os.path.join(DATA_DIR, doc.file_name))
            await update.message.reply_text(f"✅ {doc.file_name} restored. Restart the bot.")
    except Exception as e:
        await update.message.reply_text(f"❌ Restore failed: {e}")
    finally:
        if os.path.exists(path):
            os.remove(path)


async def files_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not owner_ok(update, perm="files"):
        return
    lines = [f"{'✅' if MEDIA.get(k) else '▫️'} {k.replace('auc_', 'auc')}"
             + (f" ({len(MEDIA[k])} files)" if len(MEDIA.get(k, [])) > 1 else "")
             for k in MEDIA_KEYS]
    await update.message.reply_text("Media status:\n" + "\n".join(lines))


# =====================================================================
#   CASH  (formerly "gems"): match earnings + /addcash + /cashranking + team-match betting
# =====================================================================
# Earned Cash is still stored in the stats table (column "gems", so old wallets carry over).
# Owner top-ups, bets and payouts are a separate adjustment saved in the same store ("cash").
CASH = STORE.load_json("cash", {})   # {"<uid>": {"d": adjustment, "n": last known name}}


def _cash_save():
    try:
        STORE.save_json("cash", CASH)
    except Exception as e:
        print("[cash] could not save:", e)


def cash_delta(uid) -> int:
    return int((CASH.get(str(uid)) or {}).get("d", 0))


def cash_add(uid, amount, name=None):
    e = CASH.setdefault(str(uid), {"d": 0, "n": name or ""})
    e["d"] = int(e.get("d", 0)) + int(amount)
    if name:
        e["n"] = name
    _cash_save()
    backup_soon()


WELCOME_BONUS = 2500  # one-time Cash gift when a player first starts the bot in DM


def welcome_bonus_claimed(uid) -> bool:
    return bool((CASH.get(str(uid)) or {}).get("wb"))


def claim_welcome_bonus(uid, name=None) -> bool:
    """Give the one-time welcome Cash. False if this player already got it."""
    if welcome_bonus_claimed(uid):
        return False
    CASH.setdefault(str(uid), {"d": 0, "n": name or ""})["wb"] = 1
    cash_add(uid, WELCOME_BONUS, name)
    return True


def cash_earned(uid, row=None) -> int:
    try:
        r = row if row is not None else STORE.get_stats(uid)
        return int(r["gems"] or 0) if r else 0
    except Exception:
        return 0


def cash_total(uid, row=None) -> int:
    return cash_earned(uid, row) + cash_delta(uid)


async def cashranking_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/cashranking - the richest players of the bot."""
    try:
        rows = STORE.all_stats()
    except Exception as e:
        print("[store] could not read stats:", e)
        rows = []
    board = {}  # uid (or name when the row has no id) -> [name, total]
    for r in rows:
        uid = r.get("uid", r.get("id"))
        key = uid if uid is not None else "n:" + str(r.get("name"))
        total = cash_earned(uid, r) + (cash_delta(uid) if uid is not None else 0)
        board[key] = [str(r.get("name") or "Player"), total]
    for k, e in CASH.items():  # people who only have owner top-ups / bets and never played
        try:
            key = int(k)
        except ValueError:
            continue
        if key not in board:
            board[key] = [e.get("n") or "Player", cash_delta(key)]
    top = sorted(board.items(), key=lambda kv: -kv[1][1])[:10]
    top = [t for t in top if t[1][1] > 0]
    me = update.effective_user.id
    if not top:
        return await update.message.reply_text("💵 No Cash yet. Play a match to earn some!")
    medals = ["🥇", "🥈", "🥉"] + [f"{i}." for i in range(4, 11)]
    body = "\n".join(f"{medals[i]} {html.escape(n)} · <b>{c:,}</b> 💵" for i, (_, (n, c)) in enumerate(top))
    await update.message.reply_text(
        f"<b>『 💵 CASH RANKING 』</b>\n{LINE}\n<blockquote>{body}</blockquote>"
        f"{LINE}\n👤 Your Cash: <b>{cash_total(me):,}</b> 💵", parse_mode=HTML)


async def addcash_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/addcash [Cash]  (owner / sudo) - reply to someone, or /addcash @user 500, or just /addcash 500 for yourself."""
    if not owner_ok(update, perm="cash"):
        return
    msg = update.message
    amount, uname = None, None
    for a in ctx.args or []:
        if a.startswith("@"):
            uname = a.lstrip("@").lower()
        else:
            try:
                amount = int(a.replace(",", ""))
            except ValueError:
                pass
    if amount is None:
        return await msg.reply_text("💵 Usage: /addcash [Cash]  (reply to a player, or /addcash @username [Cash])")
    if msg.reply_to_message and not uname:
        t = msg.reply_to_message.from_user
        uid, name = t.id, t.full_name
    elif uname:
        hit = known_unames.get(uname)
        if not hit:
            return await msg.reply_text(f"🤷 I don't know @{uname} yet. Reply to their message with /addcash instead.")
        uid, name = hit
    else:
        uid, name = update.effective_user.id, update.effective_user.full_name
    cash_add(uid, amount, name)
    await msg.reply_text(f"✅ {'Added' if amount >= 0 else 'Removed'} <b>{abs(amount):,}</b> 💵 "
                         f"{'to' if amount >= 0 else 'from'} {html.escape(name)}.\n"
                         f"Cash now: <b>{cash_total(uid):,}</b> 💵", parse_mode=HTML)


def cash_transfer(src, dst, amount: int, src_name: str = "", dst_name: str = ""):
    """Move Cash from one player to another in one step (one save)."""
    s = CASH.setdefault(str(src), {"d": 0, "n": src_name or ""})
    d = CASH.setdefault(str(dst), {"d": 0, "n": dst_name or ""})
    s["d"] = int(s.get("d", 0)) - amount
    d["d"] = int(d.get("d", 0)) + amount
    if src_name:
        s["n"] = src_name
    if dst_name:
        d["n"] = dst_name
    _cash_save()
    backup_soon()


async def give_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/give [amount] - reply to a player to send them some of your Cash.
    Also: /give @username [amount]  or  /give all (everything you have)."""
    msg, user = update.message, update.effective_user
    raw, uname = None, None
    for a in ctx.args or []:
        if a.startswith("@"):
            uname = a.lstrip("@").lower()
        else:
            raw = a.lower().replace(",", "")
    usage = ("💸 <b>Give Cash</b>\n<blockquote>Reply to a player's message with <code>/give [amount]</code>\n"
             "or send <code>/give @username [amount]</code></blockquote>"
             f"💵 Your Cash: <b>{cash_total(user.id):,}</b>")
    if raw is None:
        return await msg.reply_text(usage, parse_mode=HTML)
    if msg.reply_to_message and not uname:
        t = msg.reply_to_message.from_user
        if t is None:
            return await msg.reply_text("🚫 I can't send Cash to that message. Reply to a player.")
        tid, tname_ = t.id, t.full_name
        if t.is_bot:
            return await msg.reply_text("🤖 Bots don't need Cash.")
    elif uname:
        hit = known_unames.get(uname)
        if not hit:
            return await msg.reply_text(f"🤷 I don't know @{uname} yet. Reply to their message with /give instead.")
        tid, tname_ = hit
    else:
        return await msg.reply_text(usage, parse_mode=HTML)
    if tid == user.id:
        return await msg.reply_text("🚫 You can't give Cash to yourself.")
    have = cash_total(user.id)
    try:
        amount = have if raw == "all" else int(raw)
    except ValueError:
        return await msg.reply_text("🚫 Send a whole number, e.g. /give 100")
    if amount < 1:
        return await msg.reply_text("🚫 Give at least 1 💵.")
    if amount > have:
        return await msg.reply_text(f"🚫 Not enough Cash. You have <b>{have:,}</b> 💵.", parse_mode=HTML)
    cash_transfer(user.id, tid, amount, user.full_name, tname_)  # no await between the check and the move
    await msg.reply_text(
        f"<b>『 💸 CASH SENT 』</b>\n{LINE}\n"
        f"<blockquote>👤 From · {link(user.id, user.full_name)}\n"
        f"🎁 To · {link(tid, tname_)}\n"
        f"💵 Amount · <b>{amount:,}</b></blockquote>"
        f"{LINE}\n💰 Your Cash now: <b>{cash_total(user.id):,}</b> 💵", parse_mode=HTML)


async def help_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await update.message.reply_text(HELP_TEXT, parse_mode=HTML)


async def balance_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/balance - your own Cash."""
    user = update.effective_user
    earned, delta = cash_earned(user.id), cash_delta(user.id)
    await update.message.reply_text(
        f"<b>『 💵 WALLET 』</b>\n{LINE}\n👤 {link(user.id, user.full_name)}\n"
        f"<blockquote>💰 Balance · <b>{cash_total(user.id):,}</b>\n"
        f"🏏 Earned in matches · {earned:,}\nOther adjustments · {delta:+,}</blockquote>",
        parse_mode=HTML)


def save_match(ps, orange, purple, potm, winners=None, chat_id=None, kind=None):
    """Write one finished match into the database (MongoDB or stats.db).
    Solo: winner = player of the match. Team: winners = set of winning uids."""
    try:
        bstat_match_done(chat_id, kind)
    except Exception:
        pass
    lines, updates = [], []
    rows = STORE.get_stats_many([p.uid for p in ps])
    for p in ps:
        row = rows.get(p.uid) or {"best_w": 0, "best_r": 0, "form": ""}
        win = (p.uid in winners) if winners is not None else p is potm
        xp, gems = 20 + p.runs * 2 + p.wickets * 10, 5
        if p is orange:
            xp, gems = xp + 100, gems + 50
        if p is purple:
            xp, gems = xp + 100, gems + 50
        if p is potm:
            xp, gems = xp + 150, gems + 100
        if winners is not None and win:
            xp, gems = xp + 50, gems + 25
        best_w, best_r = row["best_w"], row["best_r"]
        if p.wickets > best_w or (p.wickets and p.wickets == best_w and p.runs_conceded < best_r):
            best_w, best_r = p.wickets, p.runs_conceded
        form = (row["form"] + ("W" if win else "L"))[-5:]
        if shop_user(p.uid).get("boost", 0) > time.time():
            xp *= 2
        updates.append({
            "uid": p.uid, "name": p.name, "hs": p.runs, "best_w": best_w, "best_r": best_r, "form": form,
            "inc": {"runs": p.runs, "balls": p.balls, "innings": int(p.batted), "fours": p.fours,
                    "sixes": p.sixes, "fifties": p.fifties, "hundreds": p.hundreds, "ducks": p.ducks,
                    "wkts": p.wickets, "bowl_balls": p.balls_bowled, "conceded": p.runs_conceded,
                    "hattricks": p.hattricks, "matches": 1, "wins": int(win), "orange": int(p is orange),
                    "purple": int(p is purple), "potm": int(p is potm), "xp": xp, "gems": gems}})
        lines.append(f"{nm(p)}: +{gems} 💵 Cash · +{xp} XP")
    try:
        STORE.update_matches(updates)
    except Exception as e:  # never break the game because the database hiccuped
        print("[store] could not save match stats:", e)
    gstats_add(chat_id, updates)
    daily_add(updates)
    monthly_add(updates)
    mode_add(updates, kind)
    return "\n".join(lines)


# ---------- /today : daily log (resets at midnight IST) ----------
_IST = datetime.timezone(datetime.timedelta(hours=5, minutes=30))
DAILY = STORE.load_json("daily", {})  # {"date": "YYYY-MM-DD", "users": {"<uid>": totals}}


def _daily_users() -> dict:
    today = datetime.datetime.now(_IST).date().isoformat()
    if DAILY.get("date") != today:
        DAILY.clear()
        DAILY.update(date=today, users={})
    return DAILY["users"]


def daily_add(updates):
    try:
        users = _daily_users()
        for u in updates:
            r = users.setdefault(str(u["uid"]), {})
            for k, v in u["inc"].items():
                r[k] = r.get(k, 0) + v
        STORE.save_json("daily", DAILY)
    except Exception as e:  # never break a finished match because of this
        print("[daily] could not save:", e)


async def target_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/target - runs needed in the chase that is on right now."""
    msg, chat_id = update.effective_message, update.effective_chat.id
    tg, g = tgames.get(chat_id), games.get(chat_id)
    if tg:
        if tg.innings == (4 if tg.test else 2) and tg.target:
            need = max(tg.target - tg.score, 0)
            text = f"🎯 <b>TARGET {tg.target}</b>\n{team_label(tg, tg.bat)}: <b>{tg.score}</b>\nNeed <b>{need}</b>"
            if not tg.test:
                left = max(tg.overs * 6 - tg.balls, 0)
                text += f" from <b>{left}</b> balls"
                if left:
                    text += f"\nRequired run rate <b>{need * 6 / left:.2f}</b>"
        else:
            text = "⏳ No target yet. It is set when the chase starts."
    elif g and g.duel and g.state not in ("lobby", "setup"):
        if g.bat_idx == 1:
            first, chaser = g.players[g.order[0]], g.players[g.order[1]]
            need = max(first.runs + 1 - chaser.runs, 0)
            text = f"🎯 <b>TARGET {first.runs + 1}</b>\n{nm(chaser)}: <b>{chaser.runs}</b>\nNeed <b>{need}</b>"
            if g.duel_overs:
                text += f" from <b>{max(g.duel_overs * 6 - chaser.balls, 0)}</b> balls"
        else:
            text = "⏳ No target yet. It is set when the second innings starts."
    elif g:
        text = "Solo matches have no target."
    else:
        text = "No match is running here."
    await msg.reply_text(text, parse_mode=HTML)


async def today_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/today - your stats for today (reply to someone to see theirs)."""
    msg = update.effective_message
    reply = msg.reply_to_message
    user = reply.from_user if reply and reply.from_user and not reply.from_user.is_bot else update.effective_user
    r = _daily_users().get(str(user.id), {})
    now = datetime.datetime.now(_IST)
    left = int((datetime.datetime.combine(now.date() + datetime.timedelta(days=1),
                                          datetime.time(), _IST) - now).total_seconds())
    g = lambda k: r.get(k, 0)
    head = (f"✨ <b>𝗠𝗔𝗧𝗥𝗜𝗫 𝗗𝗔𝗬 𝗥𝗘𝗣𝗢𝗥𝗧</b> ✨\n\n"
            f"<blockquote>👤 <b>{html.escape(user.full_name)}</b>\n🗓 {now.day} {now:%B %Y}</blockquote>\n")
    foot = f"⏳ <i>Fresh report in {left // 3600}h {left % 3600 // 60}m (IST)</i>"
    if not g("matches"):
        return await msg.reply_text(head + "<blockquote>🪑 Still on the bench today.\n"
                                    "Finish one match to open your report!</blockquote>\n" + foot,
                                    parse_mode=HTML)

    def points(t):  # today's impact points, also used for the day rank
        return (t.get("runs", 0) + t.get("fours", 0) + t.get("sixes", 0) * 2 + t.get("wkts", 0) * 20
                + t.get("wins", 0) * 10 + t.get("potm", 0) * 25)

    players = [points(t) for t in _daily_users().values()]
    mine = points(r)
    rank = 1 + sum(v > mine for v in players)
    medal = {1: "🥇", 2: "🥈", 3: "🥉"}.get(rank, "🏅")
    per_game = mine / g("matches")
    title = ("👑 LEGEND OF THE DAY" if per_game >= 80 else "🔥 MATCH WINNER" if per_game >= 50
             else "⚔️ FIGHTER" if per_game >= 25 else "🌱 WARMING UP")

    sr = g("runs") * 100 / g("balls") if g("balls") else 0
    eco = f"{g('conceded') * 6 / g('bowl_balls'):.1f}" if g("bowl_balls") else "—"
    overs = f"{g('bowl_balls') // 6}.{g('bowl_balls') % 6}"
    rate = g("wins") * 100 // g("matches")

    notes = []
    if g("potm"):
        notes.append(f"🌟 {g('potm')}× Player of the Match")
    if g("hattricks"):
        notes.append(f"🎩 {g('hattricks')}× Hat-trick")
    if g("hundreds"):
        notes.append(f"💯 {g('hundreds')}× Century")
    if g("fifties"):
        notes.append(f"⭐ {g('fifties')}× Fifty")
    if g("balls") and sr >= 250:
        notes.append("🚀 Explosive hitting")
    if g("ducks"):
        notes.append(f"🦆 {g('ducks')}× Duck... shake it off!")

    text = (
        head +
        f"<blockquote><b>{title}</b>\n"
        f"{medal} Day Rank  <b>#{rank}</b> of {len(players)}\n"
        f"💎 Impact  <b>{mine}</b> pts</blockquote>\n"
        f"<blockquote>🏏 <b>𝗕𝗔𝗧𝗧𝗜𝗡𝗚</b>\n"
        f"Runs  <b>{g('runs')}</b> <i>({g('balls')} balls)</i>\n"
        f"Strike Rate  <b>{sr:.1f}</b>\n"
        f"Fours  <b>{g('fours')}</b>   •   Sixes  <b>{g('sixes')}</b></blockquote>\n"
        f"<blockquote>🎯 <b>𝗕𝗢𝗪𝗟𝗜𝗡𝗚</b>\n"
        f"Wickets  <b>{g('wkts')}</b>\n"
        f"Overs  <b>{overs}</b>   •   Runs Given  <b>{g('conceded')}</b>\n"
        f"Economy  <b>{eco}</b></blockquote>\n"
        f"<blockquote>🏆 <b>𝗥𝗘𝗦𝗨𝗟𝗧𝗦</b>\n"
        f"Played  <b>{g('matches')}</b>   •   Won  <b>{g('wins')}</b>\n"
        f"Win Rate  <b>{rate}%</b></blockquote>\n"
        + (f"<blockquote>🌟 <b>𝗛𝗜𝗚𝗛𝗟𝗜𝗚𝗛𝗧𝗦</b>\n" + "\n".join(notes) + "</blockquote>\n" if notes else "")
        + foot)
    await msg.reply_text(text, parse_mode=HTML)


# ---------- /teamofthemonth : best playing XI of the month (IST) ----------
MONTHLY = STORE.load_json("monthly", {})  # {"YYYY-MM": {"<uid>": totals}}


def monthly_add(updates):
    try:
        month = datetime.datetime.now(_IST).strftime("%Y-%m")
        users = MONTHLY.setdefault(month, {})
        for u in updates:
            r = users.setdefault(str(u["uid"]), {})
            r["name"] = u["name"]
            for k, v in u["inc"].items():
                r[k] = r.get(k, 0) + v
        for old in sorted(MONTHLY)[:-2]:  # keep this month and the previous one
            del MONTHLY[old]
        STORE.save_json("monthly", MONTHLY)
    except Exception as e:  # never break a finished match because of this
        print("[monthly] could not save:", e)


def pick_xi(users: dict) -> dict:
    """{'bat': [...], 'all': [...], 'bowl': [...]} of (uid, totals): 5 batters, 2 all-rounders,
    4 bowlers. Spare places go to the next best players overall."""
    bat = lambda r: r.get("runs", 0) + r.get("fours", 0) + r.get("sixes", 0) * 2
    bowl = lambda r: r.get("wkts", 0) * 20
    total = lambda r: bat(r) + bowl(r) + r.get("wins", 0) * 10 + r.get("potm", 0) * 25
    left = dict(users)
    xi = {"all": [], "bat": [], "bowl": []}

    def take(role, n, score):
        best = sorted((u for u in left if score(left[u]) > 0),
                      key=lambda u: (-score(left[u]), -total(left[u])))[:n]
        xi[role] += [(u, left.pop(u)) for u in best]

    take("all", 2, lambda r: min(bat(r), bowl(r)))  # good at both
    take("bat", 5, bat)
    take("bowl", 4, bowl)
    for uid in sorted(left, key=lambda u: -total(left[u]))[:11 - sum(map(len, xi.values()))]:
        r = left[uid]
        role = "bowl" if bowl(r) > bat(r) else "bat"
        xi[role].append((uid, r))
    return xi


async def teamofthemonth_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/teamofthemonth [last] - the best playing XI of this (or the previous) month."""
    msg = update.effective_message
    day = datetime.datetime.now(_IST).date()
    if ctx.args and ctx.args[0].lower() == "last":
        day = day.replace(day=1) - datetime.timedelta(days=1)
    users = MONTHLY.get(day.strftime("%Y-%m"), {})
    all_time = False
    if len(users) < 11:  # not enough monthly data yet: use career stats
        career = {}
        for r in STORE.all_stats():
            if r.get("matches"):
                uid = r.get("uid", r.get("id"))
                career[str(uid if uid is not None else r.get("name"))] = {k: v for k, v in r.items() if v is not None}
        if len(career) > len(users):
            users, all_time = career, True
    if not users:
        return await msg.reply_text("🗓 No finished matches recorded yet.", parse_mode=HTML)
    xi = pick_xi(users)
    picked = [p for role in xi.values() for p in role]
    value = lambda r: (r.get("runs", 0) + r.get("fours", 0) + r.get("sixes", 0) * 2 + r.get("wkts", 0) * 20
                       + r.get("wins", 0) * 10 + r.get("potm", 0) * 25)
    leaders = [u for u, _ in sorted(picked, key=lambda p: -value(p[1]))[:2]]
    number, blocks = 0, []
    for role, head in (("bat", "🏏 <b>BATTERS</b>"), ("all", "⚡ <b>ALL-ROUNDERS</b>"),
                       ("bowl", "⚾ <b>BOWLERS</b>")):
        rows = []
        for uid, r in xi[role]:
            number += 1
            tag = " 👑 <b>(C)</b>" if uid == leaders[0] else " 🎖 <b>(VC)</b>" if uid in leaders else ""
            runs, wkts = f"{r.get('runs', 0)} runs", f"{r.get('wkts', 0)} wkts"
            stat = runs if role == "bat" else wkts if role == "bowl" else f"{runs} · {wkts}"
            rows.append(f"{number}. <b>{html.escape(str(r.get('name') or 'Player'))}</b>{tag}\n"
                        f"      └ {stat} · {r.get('matches', 0)} M")
        if rows:
            blocks.append(f"{head}\n<blockquote>" + "\n".join(rows) + "</blockquote>")
    note = "" if number == 11 else f"\n<i>Only {number} players so far. Play more to fill the XI!</i>"
    title, period = (("ALL-TIME XI", f"Career stats · {day:%B} XI needs 11 players first") if all_time
                     else ("TEAM OF THE MONTH", f"{day:%B %Y}"))
    await msg.reply_text(f"🏆 <b>{title}</b> 🏆\n📅 {period}\n{LINE}\n"
                         + "\n".join(blocks) + note, parse_mode=HTML)


# ---------- /leaderboard (whole bot) and /gleaderboard (this group) ----------
GSTATS = STORE.load_json("gstats", {})  # {"<chat id>": {"<uid>": {"name": ..., totals of matches in that group}}}
_LB_SUM = ("runs", "wkts", "sixes", "fifties", "hundreds", "ducks", "gems")
LB_CATS = {  # code: (button, title, stats column, button colour); listed in menu order
    "run": ("🔥 Run Machines", "🔥 RUN MACHINES", "runs", "success"),
    "wkt": ("🎯 Wicket Hunters", "🎯 WICKET HUNTERS", "wkts", "primary"),
    "six": ("🚀 Six Smashers", "🚀 SIX SMASHERS", "sixes", "primary"),
    "hs": ("💥 Best Knock", "💥 BEST KNOCK", "hs", "success"),
    "ton": ("👑 Century Kings", "👑 CENTURY KINGS", "hundreds", "success"),
    "fif": ("⭐ Fifty Stars", "⭐ FIFTY STARS", "fifties", "primary"),
    "duck": ("🦆 Duck Club", "🦆 DUCK CLUB", "ducks", "danger"),
    "cash": ("💰 Rich List", "💰 RICH LIST", "gems", "danger"),
}


def _lb_btn(label: str, data: str, style: str):
    """A coloured button: style is primary (blue), success (green) or danger (red)."""
    return InlineKeyboardButton(label, callback_data=data, api_kwargs={"style": style})


LB_PAGE = 20


def gstats_add(chat_id, updates):
    """Add one finished match to the totals of the group it was played in."""
    if not chat_id:
        return
    try:
        group = GSTATS.setdefault(str(chat_id), {})
        for u in updates:
            r = group.setdefault(str(u["uid"]), {})
            r["name"] = u["name"]
            r["hs"] = max(r.get("hs", 0), u["hs"])
            for k in _LB_SUM:
                r[k] = r.get(k, 0) + u["inc"][k]
        STORE.save_json("gstats", GSTATS)
    except Exception as e:  # never break a finished match because of this
        print("[gstats] could not save:", e)


def _lb_values(scope: str, chat_id: int, cat: str):
    """[(value, uid, name)], best first."""
    col = LB_CATS[cat][2]
    vals = {}
    if scope == "g":
        for uid, r in GSTATS.get(str(chat_id), {}).items():
            vals[int(uid)] = (r.get(col, 0), r.get("name"))
    else:
        for r in STORE.all_stats():
            uid = r.get("uid", r.get("id"))
            key = uid if uid is not None else "n:" + str(r.get("name"))
            v = r.get(col) or 0
            if cat == "cash":
                v = cash_earned(uid, r) + (cash_delta(uid) if uid is not None else 0)
            vals[key] = (v, r.get("name"))
        if cat == "cash":  # people who only have top-ups / bets and never played
            for k, e in CASH.items():
                if str(k).lstrip("-").isdigit() and int(k) not in vals:
                    vals[int(k)] = (cash_delta(int(k)), e.get("n"))
    return sorted(((v, uid, str(n or "Player")) for uid, (v, n) in vals.items() if v > 0),
                  key=lambda x: (-x[0], x[2].lower()))


def _lb_who(uid, name: str) -> str:
    flag = jersey = ""
    if isinstance(uid, int):
        try:
            import miniapp as profile_mode
            c = profile_mode.country_of(uid)
            flag = f"{c[0]} " if c else ""
        except Exception:
            pass
        n = jersey_of(uid)
        jersey = f"[#{n}] " if n is not None else ""
    return flag + jersey + html.escape(name[:40])


def _lb_menu(scope: str):
    title = "STADIUM LEGENDS" if scope == "g" else "MATRIX LEGENDS"
    btns = [_lb_btn(c[0], f"lbrank:{scope}:{k}:0", c[3]) for k, c in LB_CATS.items()]
    # one wide button on top and at the bottom, pairs in between
    kb = InlineKeyboardMarkup([btns[:1]] + [btns[i:i + 2] for i in range(1, len(btns) - 1, 2)] + [btns[-1:]])
    where = "Heroes of this group" if scope == "g" else "Heroes of every group"
    return f"『 🏟 <b>{title}</b> 』\n{LINE}\n<blockquote>{where}\nChoose your battle 👇</blockquote>", kb


def _lb_page(scope: str, chat_id: int, cat: str, page: int):
    try:
        rows = _lb_values(scope, chat_id, cat)
    except Exception as e:
        print("[leaderboard] could not read stats:", e)
        rows = []
    pages = max(1, (len(rows) + LB_PAGE - 1) // LB_PAGE)
    page = max(0, min(page, pages - 1))
    medals = {1: "🥇", 2: "🥈", 3: "🥉"}
    body = "\n".join(f"{medals.get(i, f'<code>{i:>2}</code>')} {_lb_who(uid, name)}  ➜  <b>{v:,}</b>"
                     for i, (v, uid, name) in enumerate(rows[page * LB_PAGE:(page + 1) * LB_PAGE], page * LB_PAGE + 1))
    where = "This group" if scope == "g" else "All groups"
    text = (f"『 <b>{LB_CATS[cat][1]}</b> 』\n{LINE}\n<blockquote>{body or 'No entries yet.'}</blockquote>\n"
            f"🌍 {where} · 👥 {len(rows)} players · 📄 {page + 1}/{pages}")
    nav = []
    if page > 0:
        nav.append(_lb_btn("◀️ Prev", f"lbrank:{scope}:{cat}:{page - 1}", "primary"))
    if page < pages - 1:
        nav.append(_lb_btn("Next ▶️", f"lbrank:{scope}:{cat}:{page + 1}", "primary"))
    kb = [nav] if nav else []
    kb.append([_lb_btn("🏟 All Rankings", f"lbrank:{scope}:menu:0", "success")])
    return text, InlineKeyboardMarkup(kb)


def _sim_innings(bats, bowls, overs, target=None):
    """Quick random innings for /testscorecard. Fills the Player stats; returns (score, wkts, balls, outs)."""
    for p in bats:
        p.batted = False
    bats[0].batted = bats[1].batted = True
    striker, non, nxt = bats[0], bats[1], 2
    bowlers = bowls[-5:]
    score = wk = balls = 0
    outs = set()
    while balls < overs * 6 and wk < len(bats) - 1:
        bw = bowlers[(balls // 6) % len(bowlers)]
        r = random.choices([0, 1, 2, 3, 4, 6, "W"], weights=[24, 28, 10, 2, 14, 12, 10])[0]
        balls += 1
        striker.balls += 1
        bw.balls_bowled += 1
        if r == "W":
            wk += 1
            bw.wickets += 1
            outs.add(striker.uid)
            if wk >= len(bats) - 1:
                break
            striker = bats[nxt]
            striker.batted = True
            nxt += 1
        else:
            striker.runs += r
            bw.runs_conceded += r
            score += r
            striker.fours += r == 4
            striker.sixes += r == 6
            if r % 2:
                striker, non = non, striker
        if balls % 6 == 0:
            striker, non = non, striker
        if target is not None and score > target:
            break
    return score, wk, balls, outs


async def testscorecard_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/testscorecard - a sample 11 v 11 scorecard (owners / sudo only)."""
    u = update.effective_user
    if not u or not _is_staff(u.id):
        return
    names = ["Rohit", "Virat Kohli", "Shubman", "Surya", "Hardik", "Jadeja", "Pant", "Axar", "Bumrah", "Shami", "Siraj",
             "Warner", "Smith", "Labuschagne", "Head", "Maxwell", "Stoinis", "Carey", "Cummins", "Starc", "Hazlewood", "Zampa"]
    g = _types.SimpleNamespace(chat_id=update.effective_chat.id, overs=10, tour=None, teams={"A": [], "B": []}, players={})
    for k, n in enumerate(names[:22]):
        uid = 900000 + k
        g.players[uid] = Player(uid=uid, name=n)
        g.teams["A" if k < 11 else "B"].append(uid)
    A = [g.players[x] for x in g.teams["A"]]
    B = [g.players[x] for x in g.teams["B"]]
    s1, w1, b1, o1 = _sim_innings(A, B, 10)
    s2, w2, b2, o2 = _sim_innings(B, A, 10, target=s1)
    inn = {"A": {"score": s1, "wkts": w1, "balls": b1}, "B": {"score": s2, "wkts": w2, "balls": b2}}
    if s2 > s1:
        result = f"🏆 {tname('B')} won by <b>{10 - w2}</b> wicket{'s' if 10 - w2 != 1 else ''} ({60 - b2} balls left)"
        winners = set(g.teams["B"])
    elif s2 < s1:
        result = f"🏆 {tname('A')} won by <b>{s1 - s2}</b> runs"
        winners = set(g.teams["A"])
    else:
        result, winners = "🤝 <b>MATCH TIED!</b>", set()
    ps = list(g.players.values())
    pool = [p for p in ps if p.uid in winners] or ps
    potm = max(pool, key=lambda p: p.runs + 5 * p.wickets)
    orange = max(ps, key=lambda p: p.runs)
    purple = max(ps, key=lambda p: (p.wickets, -p.runs_conceded))
    purple = purple if purple.wickets else None
    card = team_final_card(g, inn, o1 | o2, result, "Test scorecard — sample data only.", orange, purple, potm)
    await say_long(ctx, g.chat_id, card)



async def leaderboard_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/leaderboard - rankings across the whole bot."""
    text, kb = _lb_menu("a")
    await update.message.reply_text(text, parse_mode=HTML, reply_markup=kb)


async def gleaderboard_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/gleaderboard - rankings of this group only."""
    if update.effective_chat.type not in ("group", "supergroup"):
        await update.message.reply_text("Use /gleaderboard in a group. For the whole bot use /leaderboard.")
        return
    text, kb = _lb_menu("g")
    await update.message.reply_text(text, parse_mode=HTML, reply_markup=kb)


async def leaderboard_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    _, scope, cat, page = q.data.split(":")
    await q.answer()
    if cat != "menu" and cat not in LB_CATS:
        return
    text, kb = _lb_menu(scope) if cat == "menu" else _lb_page(scope, q.message.chat.id, cat, int(page))
    try:
        await q.edit_message_text(text, parse_mode=HTML, reply_markup=kb)
    except TelegramError:
        pass


# ---------- /halloffame: all-time records, legends and winners ----------
HOF_CHAMPS = STORE.load_json("hof_champs", [])  # tournament champions, newest last


def hof_add_champion(title: str, team: str, players=None, group: str = "") -> None:
    """Call this when a tournament ends, e.g. hof_add_champion("IPL 1", "Mumbai", ["A", "B"], chat_title)."""
    try:
        HOF_CHAMPS.append({"title": str(title)[:60], "team": str(team)[:60], "players": [str(p)[:30] for p in (players or [])][:15],
                           "group": str(group)[:60], "ts": int(time.time())})
        del HOF_CHAMPS[:-200]
        STORE.save_json("hof_champs", HOF_CHAMPS)
    except Exception as e:
        print("[hof] could not save champion:", e)


def _hof_rows():
    try:
        return list(STORE.all_stats())
    except Exception as e:
        print("[hof] could not read stats:", e)
        return []


def _hof_best(rows, col, label, fmt=None):
    best = max(rows, key=lambda r: r.get(col) or 0, default=None)
    if not best or not (best.get(col) or 0):
        return f"{label} ➜ <i>no record yet</i>"
    v = best.get(col)
    uid = best.get("uid", best.get("id"))
    return f"{label} ➜ <b>{fmt(best) if fmt else f'{v:,}'}</b> · {_lb_who(uid, str(best.get('name') or 'Player'))}"


def _hof_page(page: str) -> str:
    rows = _hof_rows()
    head = {"rec": "📜 ALL-TIME RECORDS", "leg": "👑 LEGENDS", "win": "🏆 WINNERS"}[page]
    if page == "rec":
        bw = max((r for r in rows if r.get("best_w")), key=lambda r: (r["best_w"], -(r.get("best_r") or 0)), default=None)
        bowl = (f"🎯 Best Bowling ➜ <b>{bw['best_w']}/{bw.get('best_r', 0)}</b> · "
                f"{_lb_who(bw.get('uid', bw.get('id')), str(bw.get('name') or 'Player'))}") if bw else "🎯 Best Bowling ➜ <i>no record yet</i>"
        body = "\n".join([
            _hof_best(rows, "hs", "💥 Highest Score"), bowl,
            _hof_best(rows, "runs", "🔥 Most Runs"), _hof_best(rows, "wkts", "🎯 Most Wickets"),
            _hof_best(rows, "sixes", "🚀 Most Sixes"), _hof_best(rows, "hundreds", "👑 Most Centuries"),
            _hof_best(rows, "hattricks", "🎩 Most Hat-tricks")])
    elif page == "leg":
        body = "\n".join([
            _hof_best(rows, "orange", "🟠 Orange Caps"), _hof_best(rows, "purple", "🟣 Purple Caps"),
            _hof_best(rows, "potm", "🌟 Player of the Match"), _hof_best(rows, "wins", "🥇 Most Wins"),
            _hof_best(rows, "fifties", "⭐ Most Fifties"), _hof_best(rows, "matches", "🏟 Most Matches")])
    else:
        champs = "\n".join(
            f"🏆 <b>{html.escape(c.get('title', 'Tournament'))}</b> ➜ {html.escape(c.get('team', '?'))}"
            + (f"\n      <i>{html.escape(', '.join(c['players'][:6]))}</i>" if c.get("players") else "")
            for c in reversed(HOF_CHAMPS[-8:])) or "<i>No tournament champions yet.</i>"
        medals = ["🥇", "🥈", "🥉", "4️⃣", "5️⃣"]
        top = sorted((r for r in rows if r.get("wins")), key=lambda r: -(r.get("wins") or 0))[:5]
        wins = "\n".join(f"{medals[i]} {_lb_who(r.get('uid', r.get('id')), str(r.get('name') or 'Player'))} ➜ <b>{r['wins']:,}</b> wins"
                         for i, r in enumerate(top)) or "<i>No match winners yet.</i>"
        body = f"<b>Tournament Champions</b>\n{champs}\n\n<b>Match Champions</b>\n{wins}"
    return f"『 🏛 <b>HALL OF FAME</b> 』\n{LINE}\n<b>{head}</b>\n<blockquote>{body}</blockquote>"


def _hof_kb(page: str):
    names = {"rec": "📜 Records", "leg": "👑 Legends", "win": "🏆 Winners"}
    return InlineKeyboardMarkup([[_lb_btn(("• " if k == page else "") + v, f"hof:{k}", "primary") for k, v in names.items()]])


async def halloffame_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/halloffame - all-time records, legends and winners of the whole bot."""
    await update.message.reply_text(_hof_page("rec"), parse_mode=HTML, reply_markup=_hof_kb("rec"))


async def halloffame_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    page = q.data.split(":")[1]
    await q.answer()
    if page not in ("rec", "leg", "win"):
        return
    try:
        await q.edit_message_text(_hof_page(page), parse_mode=HTML, reply_markup=_hof_kb(page))
    except TelegramError:
        pass  # "message is not modified" when the same tab is tapped again


# ---------- head to head (/h2h) ----------
# One record per pair of players, written when a 1v1 or a team / tournament match finishes:
# {"<low uid>:<high uid>": {"n": {uid: name}, "duel": {"w": {uid: wins}, "t": ties},
#                           "team": {"w": {uid: wins}, "t": ties}, "last": [winner uid or 0, ...]}}
H2H = STORE.load_json("h2h", {})


def h2h_record(kind: str, pairs):
    """kind: 'duel' or 'team'. pairs: [(uid1, name1, uid2, name2, winner uid or None for a tie)]."""
    try:
        for u1, n1, u2, n2, win in pairs:
            if u1 == u2:
                continue
            a, b = sorted((u1, u2))
            rec = H2H.setdefault(f"{a}:{b}", {"n": {}, "duel": {"w": {}, "t": 0},
                                              "team": {"w": {}, "t": 0}, "last": []})
            rec["n"][str(u1)], rec["n"][str(u2)] = n1, n2
            k = rec[kind]
            if win is None:
                k["t"] += 1
            else:
                k["w"][str(win)] = k["w"].get(str(win), 0) + 1
            rec["last"] = (rec["last"] + [win or 0])[-5:]
        STORE.save_json("h2h", H2H)
    except Exception as e:  # never break a finished match because of this
        print("[h2h] could not save:", e)


async def h2h_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/h2h - reply to someone's message: your head-to-head record against them (1v1 + team matches)."""
    msg, me = update.message, update.effective_user
    other_u = _reply_target(update)
    if not other_u:
        await msg.reply_text("Reply to a player's message with /h2h to see your head-to-head record against them.")
        return
    if other_u.id == me.id:
        await msg.reply_text("You can't have a head-to-head record against yourself 😄 Reply to someone else.")
        return
    a, b = sorted((me.id, other_u.id))
    rec = H2H.get(f"{a}:{b}")
    mine, theirs = html.escape(me.full_name), html.escape(other_u.full_name)

    def part(kind):
        k = (rec or {}).get(kind, {"w": {}, "t": 0})
        w1, w2, t = k["w"].get(str(me.id), 0), k["w"].get(str(other_u.id), 0), k["t"]
        return w1, w2, t, w1 + w2 + t

    d1, d2, dt, dn = part("duel")
    t1, t2, tt, tn = part("team")
    total = dn + tn
    if not total:
        await msg.reply_text(f"No head-to-head matches yet between {me.full_name} and {other_u.full_name}.\n"
                             "Play a ⚔️ /1v1 or face each other in a team match!")
        return
    w1, w2, ties = d1 + t1, d2 + t2, dt + tt
    if w1 > w2:
        verdict = f"👑 <b>{mine}</b> leads {w1}–{w2}"
    elif w2 > w1:
        verdict = f"👑 <b>{theirs}</b> leads {w2}–{w1}"
    else:
        verdict = f"⚖️ All square at {w1}–{w2}"
    filled = round(10 * w1 / (w1 + w2)) if w1 + w2 else 5
    bar = "🟩" * filled + "🟥" * (10 - filled)
    form = "".join("🤝" if x == 0 else ("🟢" if x == me.id else "🔴") for x in rec["last"])
    lines = []
    if dn:
        lines.append(f"⚔️ 1v1 · <b>{d1}–{d2}</b>" + (f" · {dt} tie{'s' if dt != 1 else ''}" if dt else "") + f" ({dn})")
    if tn:
        lines.append(f"🏏 Team matches · <b>{t1}–{t2}</b>" + (f" · {tt} tie{'s' if tt != 1 else ''}" if tt else "") + f" ({tn})")
    text = (f"<b>『 ⚔️ HEAD TO HEAD 』</b>\n{LINE}\n🟢 <b>{mine}</b>  🆚  🔴 <b>{theirs}</b>\n{LINE}\n"
            f"<blockquote>🏆 {total} match{'es' if total != 1 else ''} played\n"
            f"🟢 {mine}: <b>{w1}</b> win{'s' if w1 != 1 else ''}\n🔴 {theirs}: <b>{w2}</b> win{'s' if w2 != 1 else ''}"
            + (f"\n🤝 Ties: <b>{ties}</b>" if ties else "") + "</blockquote>"
            f"{bar}\n{verdict}\n\n<blockquote>" + "\n".join(lines) + "</blockquote>"
            f"📈 Last {len(rec['last'])}: {form}")
    await msg.reply_text(text, parse_mode=HTML)


TIERS = [(5, "Academy"), (10, "Club"), (20, "Pro"), (10 ** 9, "Legend")]


# ---------- jersey numbers (/jersey) ----------
JERSEYS = STORE.load_json("jerseys", {})   # {"<uid>": number}  - one player per number


def jersey_of(uid):
    v = JERSEYS.get(str(uid))
    return int(v) if v is not None else None


async def jersey_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/jersey [number 0-99] - take a jersey number for your /usercard. One player per number."""
    msg, user = update.message, update.effective_user
    mine = jersey_of(user.id)
    if not ctx.args:
        await msg.reply_text(
            (f"👕 Your jersey is <b>#{mine}</b>.\n" if mine is not None else "👕 You have no jersey yet.\n")
            + "Take one with <code>/jersey [0-99]</code>", parse_mode=HTML)
        return
    try:
        n = int(ctx.args[0].lstrip("#"))
    except ValueError:
        await msg.reply_text("👕 Send a number from 0 to 99, e.g. <code>/jersey 18</code>", parse_mode=HTML)
        return
    if not 0 <= n <= 99:
        await msg.reply_text("👕 Jersey numbers go from 0 to 99.")
        return
    if mine == n:
        await msg.reply_text(f"👕 #{n} is already yours.")
        return
    owner = next((u for u, v in JERSEYS.items() if int(v) == n and u != str(user.id)), None)
    if owner:
        who = ""
        try:
            who = " by " + html.escape((STORE.get_stats(int(owner)) or {}).get("name") or "")
        except Exception:
            pass
        await msg.reply_text(f"🚫 Jersey <b>#{n}</b> is already taken{who.rstrip()}. Pick another number.",
                             parse_mode=HTML)
        return
    JERSEYS[str(user.id)] = n  # the old number (if any) is free again
    try:
        STORE.save_json("jerseys", JERSEYS)
        backup_soon()
    except Exception as e:
        print("[jersey] could not save:", e)
    await msg.reply_text(f"👕 Jersey <b>#{n}</b> is yours! It now shows on your /usercard.", parse_mode=HTML)


# ---------- /usercard picture ----------
def _card_font(size: int, bold: bool = False):
    from PIL import ImageFont
    names = (["DejaVuSans-Bold.ttf", "Roboto-Bold.ttf", "arialbd.ttf", "LiberationSans-Bold.ttf"] if bold
             else ["DejaVuSans.ttf", "Roboto-Regular.ttf", "arial.ttf", "LiberationSans-Regular.ttf"])
    for n in names:
        for d in ("", "/usr/share/fonts/truetype/dejavu/", "/usr/share/fonts/truetype/liberation/",
                  "/Library/Fonts/", "C:/Windows/Fonts/"):
            try:
                return ImageFont.truetype(d + n, size)
            except Exception:
                continue
    try:
        return ImageFont.load_default(size)
    except TypeError:
        return ImageFont.load_default()


# ---------- fonts that can draw ANY name (fancy letters, symbols, CJK, Arabic, emoji...) ----------
import functools as _ft
import glob as _glob
import os as _os
import unicodedata as _ud

_FONT_ROOTS = [_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), "fonts"),
               "/usr/share/fonts", "/usr/local/share/fonts", _os.path.expanduser("~/.fonts"),
               "/Library/Fonts", "/System/Library/Fonts", "C:/Windows/Fonts"]
# tried in this order for every character the main font cannot draw
_FALLBACK_HINTS = ["DejaVuSans", "NotoSans-", "NotoSansSymbols2", "NotoSansSymbols-", "NotoSansMath",
                   "NotoSansCJK", "NotoSansJP", "NotoSansKR", "NotoSansSC", "NotoSansArabic",
                   "NotoSansDevanagari", "NotoSansBengali", "NotoSansTamil", "NotoSansThai",
                   "NotoSansHebrew", "NotoSansGeorgian", "NotoSansArmenian", "NotoSansEthiopic",
                   "NotoSansMono", "Symbola", "FreeSans", "unifont", "arialuni", "seguisym", "msyh", "arial"]


@_ft.lru_cache(maxsize=1)
def _all_font_files():
    files = []
    for root in _FONT_ROOTS:
        for ext in ("ttf", "otf", "ttc"):
            files += _glob.glob(_os.path.join(root, "**", f"*.{ext}"), recursive=True)
    return sorted(set(files))


@_ft.lru_cache(maxsize=None)
def _font_chain(size: int, bold: bool):
    from PIL import ImageFont
    files = _all_font_files()
    chain, seen = [], set()
    for hint in _FALLBACK_HINTS:
        h = hint.lower()
        cand = [f for f in files if h in _os.path.basename(f).lower()
                and not any(w in _os.path.basename(f).lower() for w in ("italic", "oblique", "light", "thin", "condensed", "ui"))]
        if not cand:
            continue
        cand.sort(key=lambda f: (("bold" in _os.path.basename(f).lower()) != bold, len(f)))
        for f in cand[:1]:
            if f in seen:
                continue
            try:
                chain.append(ImageFont.truetype(f, size))
                seen.add(f)
            except Exception:
                pass
    if not chain:
        chain.append(_card_font(size, bold))
    else:
        chain.insert(0, _card_font(size, bold))  # the card's usual font stays first
    return chain


@_ft.lru_cache(maxsize=1)
def _emoji_font():
    from PIL import ImageFont
    for f in _all_font_files():
        if "coloremoji" in _os.path.basename(f).lower():
            try:
                return ImageFont.truetype(f, 109)  # CBDT colour fonts only work at 109px
            except Exception:
                pass
    return None


_GLYPH_CACHE = {}


def _has_glyph(font, ch: str) -> bool:
    key = (id(font), ch)
    if key in _GLYPH_CACHE:
        return _GLYPH_CACHE[key]
    try:
        m = font.getmask(ch)
        nd = font.getmask("\uffff")
        ok = (m.size != nd.size or bytes(m) != bytes(nd)) and (ch.isspace() or m.getbbox() is not None)
    except Exception:
        ok = False
    _GLYPH_CACHE[key] = ok
    return ok


def _is_emoji(ch: str) -> bool:
    o = ord(ch)
    return o >= 0x1F000 or 0x2600 <= o <= 0x27BF or 0x2B00 <= o <= 0x2BFF or o in (0x2122, 0x2139, 0x00A9, 0x00AE)


def _split_runs(text: str, size: int, bold: bool):
    """-> list of [font | 'emoji', string]; every character goes to the first font that can draw it."""
    chain = _font_chain(size, bold)
    runs = []

    def add(kind, s):
        if runs and runs[-1][0] is kind:
            runs[-1][1] += s
        else:
            runs.append([kind, s])

    def place(ch, depth=0):
        if ch in "\u200b\u200c\u200d\ufe0e\ufe0f" or _ud.category(ch) == "Cf":
            return
        if ch.isspace():
            add(chain[0], " ")
            return
        if _ud.category(ch) in ("Mn", "Mc", "Me") and runs and runs[-1][0] != "emoji" and _has_glyph(runs[-1][0], ch):
            add(runs[-1][0], ch)  # keep accents / combining marks on their base letter
            return
        if _is_emoji(ch) and ord(ch) >= 0x1F000 and _emoji_font():
            add("emoji", ch)
            return
        for f in chain:
            if _has_glyph(f, ch):
                add(f, ch)
                return
        if _is_emoji(ch) and _emoji_font():
            add("emoji", ch)
            return
        norm = _ud.normalize("NFKC", ch)  # e.g. 𝓜 -> M, ａ -> a, ① -> 1
        if norm != ch and depth < 2:
            for c in norm:
                place(c, depth + 1)

    for ch in text:
        place(ch)
    return runs


def _emoji_img(ch: str, size: int):
    from PIL import Image, ImageDraw
    f = _emoji_font()
    im = Image.new("RGBA", (160, 160), (0, 0, 0, 0))
    ImageDraw.Draw(im).text((10, 10), ch, font=f, embedded_color=True)
    bb = im.getbbox()
    if not bb:
        return None
    im = im.crop(bb)
    h = int(size * 1.05)
    return im.resize((max(1, int(im.width * h / im.height)), h), Image.LANCZOS)


def _mixed_width(text: str, size: int, bold: bool = True) -> float:
    from PIL import Image, ImageDraw
    d = ImageDraw.Draw(Image.new("RGB", (1, 1)))
    w = 0.0
    for kind, s in _split_runs(text, size, bold):
        w += len(s) * size * 1.1 if kind == "emoji" else d.textlength(s, font=kind)
    return w


def _draw_mixed(img, xy, text: str, size: int, bold: bool, fill, anchor: str = "l", stroke=None):
    """Draw `text` with per-character font fallback. anchor: 'l' = x is the left edge, 'm' = x is the centre."""
    from PIL import ImageDraw
    d = ImageDraw.Draw(img)
    x, y = xy
    runs = _split_runs(text, size, bold)
    if anchor == "m":
        x -= _mixed_width(text, size, bold) / 2
    base = y + size * 0.36  # shared baseline so mixed fonts line up
    for kind, s in runs:
        if kind == "emoji":
            for ch in s:
                em = _emoji_img(ch, size)
                if em is None:
                    continue
                img.paste(em, (int(x), int(base - em.height * 0.84)), em)
                x += em.width + 2
        else:
            if stroke:
                d.text((x, base), s, font=kind, fill=fill, anchor="ls", stroke_width=stroke[0], stroke_fill=stroke[1])
            else:
                d.text((x, base), s, font=kind, fill=fill, anchor="ls")
            x += d.textlength(s, font=kind)


def _card_png_classic(r: dict, uid: int, name: str, lvl: int, cur: int, tier: str, role: str,
              streak: int, jersey, avatar: bytes = None, country: str = None) -> bytes:
    """A 1060x580 stats card: stats tiles on the left, jersey number + round profile picture on the right."""
    import io
    from PIL import Image, ImageDraw, ImageFilter, ImageOps
    W, H = 1060, 580
    BLUE, WHITE, DIM = (74, 144, 255), (240, 245, 255), (140, 165, 215)
    img = Image.new("RGB", (W, H))
    d = ImageDraw.Draw(img)
    for y in range(H):  # dark navy gradient
        t = y / H
        d.line([(0, y), (W, y)], fill=(int(6 + 8 * t), int(20 - 6 * t), int(58 - 18 * t)))
    img = img.convert("RGBA")
    lay = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    ld = ImageDraw.Draw(lay)
    ld.polygon([(300, 0), (780, 0), (640, H), (150, H)], fill=(20, 70, 170, 70))  # soft diagonal panels
    ld.polygon([(780, 0), (W, 0), (W, H), (700, H)], fill=(10, 50, 140, 110))
    img = Image.alpha_composite(img, lay)
    d = ImageDraw.Draw(img)
    d.rectangle([0, 0, W, 4], fill=BLUE)
    d.rectangle([0, H - 4, W, H], fill=BLUE)

    def center(x, y, text, font, fill):
        d.text((x, y), text, font=font, fill=fill, anchor="mm")

    # header
    d.rounded_rectangle([34, 12, 146, 32], 10, outline=(40, 90, 190), fill=(12, 32, 84))
    d.text((90, 22), f"UID · {uid}", font=_card_font(11), fill=BLUE, anchor="mm")
    if country:  # the player's country, as a second pill beside the UID
        cf = _card_font(11, True)
        label = country.upper()[:22]
        cw = int(d.textlength(label, font=cf)) + 26
        d.rounded_rectangle([154, 12, 154 + cw, 32], 10, outline=(60, 170, 110), fill=(10, 52, 40))
        d.text((154 + cw // 2, 22), label, font=cf, fill=(110, 235, 160), anchor="mm")
    nm = (name or "PLAYER").upper()
    ns = 44  # font size; shrinks until the name fits (any symbols / languages / emoji are supported)
    while _mixed_width(nm, ns, True) > 560 and ns > 20:
        ns -= 2
    _draw_mixed(img, (36, 74), nm, ns, True, BLUE)
    d = ImageDraw.Draw(img)
    d.text((36, 108), f"{tier.upper()}  ·  {role.upper()}  ·  LVL {lvl}", font=_card_font(14), fill=DIM, anchor="lm")
    if streak >= 2:
        d.rounded_rectangle([36, 124, 160, 146], 8, fill=(70, 46, 10), outline=(210, 150, 50))
        d.text((98, 135), f"{streak} WIN STREAK", font=_card_font(11, True), fill=(255, 190, 90), anchor="mm")

    # jersey number
    jf = _card_font(70, True)
    d.text((620, 52), f"#{jersey}" if jersey is not None else "#--", font=jf, fill=BLUE, anchor="mm")
    d.text((620, 98), "JERSEY" if jersey is not None else "SET WITH /JERSEY", font=_card_font(10), fill=DIM, anchor="mm")

    d.line([(36, 160), (716, 160)], fill=(40, 90, 190), width=1)  # section rule
    d.line([(371, 175), (371, 440)], fill=(30, 70, 150), width=1)
    d.line([(735, 30), (735, 550)], fill=(30, 70, 150), width=1)

    avg = r["runs"] / r["innings"] if r["innings"] else 0
    sr = r["runs"] / r["balls"] * 100 if r["balls"] else 0
    eco = r["conceded"] / (r["bowl_balls"] / 6) if r["bowl_balls"] else 0
    wr = r["wins"] / r["matches"] * 100 if r["matches"] else 0
    bavg = r["conceded"] / r["wkts"] if r["wkts"] else 0
    bsr = r["bowl_balls"] / r["wkts"] if r["wkts"] else 0
    bat = [("RUNS", f"{r['runs']:,}"), ("AVERAGE", f"{avg:.1f}"), ("S / R", f"{sr:.1f}"),
           ("50S/100S", f"{r['fifties']}/{r['hundreds']}"), ("HIGHEST", f"{r['hs']}"), ("MOM", f"{r['potm']}"),
           ("4S / 6S", f"{r['fours']}/{r['sixes']}"), ("DUCKS", f"{r['ducks']}")]
    bowl = [("WICKETS", f"{r['wkts']}"), ("ECONOMY", f"{eco:.2f}"), ("HAT-TRICKS", f"{r['hattricks']}"),
            ("WIN RATE", f"{wr:.1f}%"), ("BALLS", f"{r['bowl_balls']}"), ("RUNS CON.", f"{r['conceded']}"),
            ("BOWL AVG", f"{bavg:.1f}"), ("BOWL SR", f"{bsr:.1f}")]

    def block(x0, title, items):
        d.rounded_rectangle([x0, 168, x0 + 96, 186], 5, fill=(14, 36, 92), outline=(40, 90, 190))
        d.text((x0 + 48, 177), title, font=_card_font(11, True), fill=BLUE, anchor="mm")
        for i, (lab, val) in enumerate(items):
            col, row = i % 2, i // 2
            x, y = x0 + col * 175, 198 + row * 62
            first = i == 0
            d.rounded_rectangle([x, y, x + 165, y + 54], 10,
                                fill=(16, 44, 110) if first else (8, 22, 64),
                                outline=(50, 110, 230) if first else (22, 52, 120))
            center(x + 82, y + 20, val, _card_font(24), BLUE if first else WHITE)
            center(x + 82, y + 41, lab, _card_font(9), DIM)

    block(36, "BATTING", bat)
    block(386, "BOWLING", bowl)

    # form dots with a glow
    d.text((36, 470), "FORM", font=_card_font(11), fill=DIM, anchor="lm")
    glow = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    gd = ImageDraw.Draw(glow)
    form = (r.get("form") or "")[-5:]
    dots = []
    for i, c in enumerate(form):
        cx = 100 + i * 28
        col = (60, 230, 90) if c == "W" else (235, 70, 70)
        dots.append((cx, col))
        gd.ellipse([cx - 14, 470 - 14, cx + 14, 470 + 14], fill=col + (140,))
    glow = glow.filter(ImageFilter.GaussianBlur(5))
    img = Image.alpha_composite(img, glow)
    d = ImageDraw.Draw(img)
    for cx, col in dots:
        d.ellipse([cx - 9, 461, cx + 9, 479], fill=col, outline=(20, 30, 40))
    if not dots:
        d.text((100, 470), "—", font=_card_font(14), fill=DIM, anchor="lm")

    # XP bar + footer
    d.rounded_rectangle([36, 502, 716, 508], 3, fill=(14, 30, 78))
    fill_to = 36 + int(680 * min(cur, 1000) / 1000)
    if fill_to > 40:
        d.rounded_rectangle([36, 502, fill_to, 508], 3, fill=BLUE)
    d.text((36, 528), f"XP {cur}/1000  ·  {r['matches']} MATCHES  ·  {r['wins']} WINS  ·  MATRIX CASH {cash_total(uid, r):,}",
           font=_card_font(11), fill=DIM, anchor="lm")
    d.text((36, 560), "#MatrixCricket", font=_card_font(10), fill=(70, 110, 190), anchor="lm")

    # round profile picture
    cx, cy, R = 888, 290, 112
    halo = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    hd = ImageDraw.Draw(halo)
    hd.rounded_rectangle([752, 150, 1024, 432], 36, fill=(30, 100, 255, 55))
    hd.ellipse([cx - R - 14, cy - R - 14, cx + R + 14, cy + R + 14], outline=(60, 140, 255, 230), width=8)
    halo = halo.filter(ImageFilter.GaussianBlur(9))
    img = Image.alpha_composite(img, halo)
    d = ImageDraw.Draw(img)
    d.rounded_rectangle([752, 150, 1024, 432], 36, outline=(40, 100, 220), width=2)
    for bx, by, sx, sy in ((752, 150, 1, 1), (1024, 150, -1, 1), (752, 432, 1, -1), (1024, 432, -1, -1)):  # corner brackets
        d.line([(bx, by), (bx + 22 * sx, by)], fill=BLUE, width=3)
        d.line([(bx, by), (bx, by + 22 * sy)], fill=BLUE, width=3)
    pic = None
    if avatar:
        try:
            pic = ImageOps.fit(Image.open(io.BytesIO(avatar)).convert("RGB"), (2 * R, 2 * R), Image.LANCZOS)
        except Exception:
            pic = None
    if pic is None:  # no picture: the first letter on a blue disc
        pic = Image.new("RGB", (2 * R, 2 * R), (18, 52, 130))
        _draw_mixed(pic, (R, R), ((name or "?").strip() or "?")[:1].upper(), 110, True, BLUE, anchor="m")
    mask = Image.new("L", (2 * R * 3, 2 * R * 3), 0)  # supersampled mask = smooth circle edge
    ImageDraw.Draw(mask).ellipse([0, 0, 2 * R * 3 - 1, 2 * R * 3 - 1], fill=255)
    mask = mask.resize((2 * R, 2 * R), Image.LANCZOS)
    d.ellipse([cx - R - 6, cy - R - 6, cx + R + 6, cy + R + 6], fill=(10, 30, 80), outline=(50, 130, 255), width=4)
    img.paste(pic, (cx - R, cy - R), mask)
    d = ImageDraw.Draw(img)
    d.text((888, 470), (f"#{jersey}  ·  " if jersey is not None else "") + tier.upper(), font=_card_font(16, True),
           fill=BLUE, anchor="mm")
    d.text((888, 500), f"LEVEL {lvl}", font=_card_font(12), fill=DIM, anchor="mm")

    out = io.BytesIO()
    img.convert("RGB").save(out, format="PNG")
    return out.getvalue()



# ---------- /usercard: the Matrix Cricket Bot poster-style card ----------
_CARD_TEMPLATE_PATHS = [os.path.join(ASSET_DIR, "usercard_template.png"),
                        os.path.join(os.path.dirname(os.path.abspath(__file__)), "assets", "usercard_template.png"),
                        os.path.join(os.path.dirname(os.path.abspath(__file__)), "usercard_template.png")]


def _patch(img, box, feather: int = 8):
    """Erase the old text inside `box`: blend the pixels just left of it into the ones just right of it,
    with soft edges so no visible rectangle is left behind."""
    from PIL import Image, ImageDraw, ImageFilter
    f = feather
    x0, y0, x1, y1 = box[0] - f, box[1] - f, box[2] + f, box[3] + f
    w, h = x1 - x0, y1 - y0
    left = img.crop((x0 - 4, y0, x0 - 1, y1)).resize((1, h), Image.BOX).resize((w, h))
    right = img.crop((x1 + 1, y0, x1 + 4, y1)).resize((1, h), Image.BOX).resize((w, h))
    grad = Image.linear_gradient("L").rotate(90).resize((w, h))  # black on the left -> white on the right
    fill = Image.composite(right, left, grad)
    mask = Image.new("L", (w, h), 0)
    ImageDraw.Draw(mask).rectangle([f, f, w - f - 1, h - f - 1], fill=255)
    mask = mask.filter(ImageFilter.GaussianBlur(f / 2.2))
    img.paste(fill, (x0, y0), mask)


def _card_upper(text: str) -> str:
    """Upper-case a name; fancy maths-style letters (𝓜𝓼) are turned into plain letters first so they upper-case too."""
    return "".join(_ud.normalize("NFKC", c) if 0x1D400 <= ord(c) <= 0x1D7FF else c for c in text).upper()


def _poster_text(img, center, text, size, fill=(255, 255, 255), maxw=None, italic=True,
                 stroke=(2, (4, 18, 60)), minsize=14, bold=True):
    """Centred text (any characters), shrunk to maxw, slanted like the template's lettering."""
    from PIL import Image
    text = str(text)
    while maxw and size > minsize and _mixed_width(text, size, bold) > maxw:
        size -= 2
    pad = size
    w = int(_mixed_width(text, size, bold)) + 2 * pad
    hh = int(size * 2)
    lay = Image.new("RGBA", (w, hh), (0, 0, 0, 0))
    mid = size * 0.9
    _draw_mixed(lay, (w / 2, mid), text, size, bold, fill, anchor="m", stroke=stroke)
    if italic:
        yb = mid + size * 0.36
        k = 0.2
        lay = lay.transform(lay.size, Image.AFFINE, (1, k, -k * yb, 0, 1, 0), Image.BICUBIC)
    img.alpha_composite(lay, (int(center[0] - w / 2), int(center[1] - mid)))


# Kit colours per country: (shirt, lettering / trim). None keeps the template's blue and orange.
_KITS = {
    "india": None,
    "pakistan": ((0, 112, 60), (255, 255, 255)),
    "australia": ((246, 190, 0), (0, 92, 52)),
    "england": ((26, 40, 110), (225, 30, 50)),
    "south africa": ((0, 122, 77), (255, 200, 40)),
    "new zealand": ((32, 32, 36), (255, 255, 255)),
    "sri lanka": ((12, 50, 140), (255, 196, 0)),
    "bangladesh": ((0, 106, 78), (244, 42, 65)),
    "afghanistan": ((0, 74, 200), (230, 40, 40)),
    "west indies": ((122, 20, 46), (255, 196, 0)),
    "nepal": ((200, 16, 46), (255, 255, 255)),
    "ireland": ((0, 154, 68), (255, 255, 255)),
    "zimbabwe": ((206, 17, 38), (255, 210, 0)),
    "netherlands": ((240, 100, 0), (255, 255, 255)),
    "scotland": ((48, 32, 108), (255, 255, 255)),
    "united arab emirates": ((170, 20, 34), (255, 255, 255)),
    "united states": ((14, 30, 78), (215, 40, 60)),
    "canada": ((200, 16, 30), (255, 255, 255)),
    "south korea": ((225, 232, 245), (205, 30, 55)),
}


def _kit_of(country):
    if not country:
        return None
    key = country.strip().lower()
    key = {"usa": "united states", "uae": "united arab emirates", "korea": "south korea"}.get(key, key)
    if key in _KITS:
        return _KITS[key]
    hue = sum(map(ord, key)) * 37 % 360  # any other country gets its own steady colour
    import colorsys
    return tuple(int(c * 255) for c in colorsys.hsv_to_rgb(hue / 360, 0.8, 0.65)), (255, 255, 255)


def _tint(img, colour, ref_s, ref_v):
    """img recoloured to `colour`, keeping the folds and shadows of the cloth."""
    from PIL import Image
    th, ts, tv = Image.new("RGB", (1, 1), colour).convert("HSV").getpixel((0, 0))
    _, s, v = img.convert("RGB").convert("HSV").split()
    return Image.merge("HSV", (Image.new("L", img.size, th),
                               s.point(lambda x: min(255, x * ts // ref_s)),
                               v.point(lambda x: min(255, x * tv // ref_v)))).convert("RGBA")


def _card_png(r: dict, uid: int, name: str, lvl: int, cur: int, tier: str, role: str,
              streak: int, jersey, avatar: bytes = None, country: str = None) -> bytes:
    """1672x941 "Player Stats" poster (assets/usercard_template.png + usercard_jersey.png).
    Falls back to the old plain card if the template files are missing."""
    import io
    from PIL import Image, ImageDraw, ImageOps
    base = os.path.dirname(os.path.abspath(__file__))
    tpl, msk = (next((p for p in (os.path.join(ASSET_DIR, f), os.path.join(base, "assets", f), os.path.join(base, f)) if os.path.exists(p)), None)
                for f in ("usercard_template.png", "usercard_jersey.png"))
    if tpl is None or msk is None:
        return _card_png_classic(r, uid, name, lvl, cur, tier, role, streak, jersey, avatar, country)
    img = Image.open(tpl).convert("RGBA")
    WHITE, ORANGE = (255, 255, 255), (255, 138, 30)

    # ---- the jersey: colour and name follow the country, number follows /jersey
    kit = _kit_of(country)
    letters = ORANGE
    if kit:
        shirt, letters = kit
        cloth, trim, _ = Image.open(msk).convert("RGB").split()
        img = Image.composite(_tint(img, shirt, 235, 205), img, cloth)
        img = Image.composite(_tint(img, letters, 225, 245), img, trim)
    dark = (8, 16, 40) if sum(letters) > 250 else WHITE
    _poster_text(img, (311, 368), (country or "INDIA").upper(), 36, letters, maxw=118, italic=False,
                 stroke=(1, dark), minsize=12)
    if jersey is not None:
        _poster_text(img, (310, 441), str(jersey), 128, letters, maxw=130, italic=False, stroke=(2, dark))

    def put(x, y, text, size, align="r", maxw=110, fill=WHITE):
        text = str(text)
        while size > 12 and _mixed_width(text, size, True) > maxw:
            size -= 1
        w = _mixed_width(text, size, True)
        cx = x - w / 2 if align == "r" else x + w / 2 if align == "l" else x
        _poster_text(img, (cx, y), text, size, fill, italic=False, stroke=None)
        return w

    # ---- header: picture, name, XP, tier and role
    NAVY = (10, 36, 100)
    R = 70
    pic = None
    if avatar:
        try:
            pic = ImageOps.fit(Image.open(io.BytesIO(avatar)).convert("RGB"), (2 * R, 2 * R), Image.LANCZOS)
        except Exception:
            pic = None
    if pic is None:  # no profile picture: the back of their own jersey
        pic = img.crop((201, 297, 421, 517)).convert("RGB").resize((2 * R, 2 * R), Image.LANCZOS)
    mask = Image.new("L", (6 * R, 6 * R), 0)
    ImageDraw.Draw(mask).ellipse([0, 0, 6 * R - 1, 6 * R - 1], fill=255)
    img.paste(pic, (1205 - R, 277 - R), mask.resize((2 * R, 2 * R), Image.LANCZOS))
    d = ImageDraw.Draw(img)
    w = put(1295, 257, name or "Player", 34, "l", maxw=205)
    tx = 1295 + w + 20
    d.ellipse([tx - 12, 245, tx + 12, 269], fill=(30, 150, 255))
    d.line([(tx - 6, 257), (tx - 1, 262), (tx + 6, 252)], fill=WHITE, width=4)
    d.rounded_rectangle([1540, 242, 1640, 272], 10, fill=(30, 130, 240))
    put(1590, 257, tier.upper(), 21, "c", maxw=90)
    put(1298, 318, f"{r['xp']:,} EXP", 25, "l", maxw=150)
    put(1616, 318, f"{role.upper()} · LVL {lvl}", 18, "r", maxw=180, fill=NAVY)
    d.rounded_rectangle([1298, 337, 1610, 347], 5, fill=(150, 185, 235))
    d.rounded_rectangle([1298, 337, 1298 + max(10, 312 * cur // 1000), 347], 5, fill=(20, 110, 235))

    # ---- numbers (the other captions are part of the template)
    avg = r["runs"] / r["innings"] if r["innings"] else 0
    sr = r["runs"] / r["balls"] * 100 if r["balls"] else 0
    eco = r["conceded"] / (r["bowl_balls"] / 6) if r["bowl_balls"] else 0
    for x, val, label in ((1222, r["runs"], "RUNS"), (1393, r["wkts"], "WICKETS"), (1555, r["matches"], "MATCHES")):
        put(x, 440, _short_num(val), 25, "c")
        put(x, 461, label, 13, "c", fill=(175, 210, 255))
    for x, y, val in (
            (1386, 503, r["hs"]), (1386, 544, f"{sr:.1f}"), (1386, 585, f"{r['hundreds']} / {r['fifties']}"),
            (1630, 503, f"{avg:.2f}"), (1630, 544, f"{r['fours']} / {r['sixes']}"), (1630, 585, r["ducks"]),
            (1386, 686, f"{r['bowl_balls'] // 6}.{r['bowl_balls'] % 6}"), (1386, 721, r["hattricks"]),
            (1630, 686, f"{eco:.2f}"), (1386, 820, r["potm"]), (1630, 820, _short_num(cash_total(uid, r)))):
        put(x, y, val, 23)
    put(1418, 820, "Matrix Cash", 18, "l", maxw=106)  # the template's "Cash" caption is erased

    out = io.BytesIO()
    img.convert("RGB").save(out, format="JPEG", quality=93, subsampling=0)
    return out.getvalue()


def _short_num(n) -> str:
    """1,234 stays as is; very big numbers become 12.5M / 3.2B / 1.1T ... so they always fit."""
    n = int(n)
    if abs(n) < 10_000_000:
        return f"{n:,}"
    units = ["", "K", "M", "B", "T", "Qa", "Qi", "Sx", "Sp", "Oc", "No", "Dc"]
    i = 0
    v = float(n)
    while abs(v) >= 1000 and i < len(units) - 1:
        v /= 1000
        i += 1
    return f"{v:.2f}".rstrip("0").rstrip(".") + units[i]


def _usercard_text(r, uid, name, lvl, cur, pct, bar, tier, role, avg, sr, eco, wr, form) -> str:
    """The message under the /usercard picture: one icon per stat, one box per section."""
    streak = len(r["form"]) - len(r["form"].rstrip("W")) if r["form"] else 0
    hot = f" · 🔥 {streak} win streak" if streak >= 2 else ""
    overs = f"{r['bowl_balls'] // 6}.{r['bowl_balls'] % 6}"
    return (
        f"<b>『 🏏 MATRIX PLAYER CARD 』</b>\n{LINE}\n"
        f"👤 <b>{name}</b>{{JERSEY}}\n"
        f"{{COUNTRY}}"
        f"🎖 <b>{tier}</b> · {role} · Level <b>{lvl}</b>{hot}\n"
        f"✨ {bar} <b>{pct}%</b> · {cur}/1,000 XP\n"
        f"💰 Matrix Cash: <b>{_short_num(cash_total(uid, r))}</b>\n\n"
        f"🏏 <b>BATTING</b>\n"
        f"<blockquote>🏅 Runs: <b>{_short_num(r['runs'])}</b>\n"
        f"🔝 Highest: <b>{r['hs']}</b>\n"
        f"⚖️ Average: <b>{avg:.2f}</b>\n"
        f"⚡ Strike Rate: <b>{sr:.1f}</b>\n"
        f"💣 6s | 4s: <b>{r['sixes']}</b> | <b>{r['fours']}</b>\n"
        f"💯 100s | 50s: <b>{r['hundreds']}</b> | <b>{r['fifties']}</b>\n"
        f"🦆 Ducks: <b>{r['ducks']}</b></blockquote>\n"
        f"⚾ <b>BOWLING</b>\n"
        f"<blockquote>🎯 Wickets: <b>{_short_num(r['wkts'])}</b>\n"
        f"🏆 Best: <b>{r['best_w']}/{r['best_r']}</b>\n"
        f"🎩 Hat-tricks: <b>{r['hattricks']}</b>\n"
        f"⏱ Overs: <b>{overs}</b>\n"
        f"📉 Economy: <b>{eco:.2f}</b></blockquote>\n"
        f"🏆 <b>MATCHES &amp; AWARDS</b>\n"
        f"<blockquote>🎮 Matches: <b>{_short_num(r['matches'])}</b> · Wins: <b>{_short_num(r['wins'])}</b> ({wr:.0f}%)\n"
        f"🌟 POTM: <b>{r['potm']}</b>\n"
        f"🟠 Orange Caps: <b>{r['orange']}</b> · 🟣 Purple Caps: <b>{r['purple']}</b>\n"
        f"📈 Form: {form}</blockquote>")


# ---------- /usercard tabs: Overall | Solo | Team | Tournament ----------
MSTATS = STORE.load_json("mstats", {})  # {"<uid>": {"solo"|"team"|"tour": totals}}
MODE_NAMES = {"all": "Overall", "solo": "Solo", "team": "Team", "tour": "Tournament"}


def mode_add(updates, kind):
    if kind not in MODE_NAMES:
        return
    try:
        for u in updates:
            r = MSTATS.setdefault(str(u["uid"]), {}).setdefault(kind, {})
            for k, v in u["inc"].items():
                r[k] = r.get(k, 0) + v
            r["hs"] = max(r.get("hs", 0), u["hs"])
        STORE.save_json("mstats", MSTATS)
    except Exception as e:  # never break a finished match because of this
        print("[mstats] could not save:", e)


def tour_history(uid) -> dict:
    """Totals from every saved tournament scorecard, so matches played before the tabs existed count."""
    r = {}
    try:
        import tournament_mode
        for t in tournament_mode.DB.get("items", {}).values():
            for m in t.get("matches", []):
                card = m.get("card")
                if m.get("status") != "done" or not card:
                    continue
                for side in ("a", "b"):
                    for p in card.get(side, []):
                        if p.get("uid") != uid:
                            continue
                        add = {"matches": 1, "innings": int(p.get("bat", 0)), "runs": p.get("runs", 0),
                               "balls": p.get("balls", 0), "fours": p.get("fours", 0), "sixes": p.get("sixes", 0),
                               "wkts": p.get("wkts", 0), "bowl_balls": p.get("bb", 0), "conceded": p.get("rc", 0),
                               "fifties": int(50 <= p.get("runs", 0) < 100), "hundreds": int(p.get("runs", 0) >= 100),
                               "potm": int(card.get("potm") == uid),
                               "wins": int(str((m.get("res") or {}).get("winner") or "").lower() == side)}
                        for k, v in add.items():
                            r[k] = r.get(k, 0) + v
                        r["hs"] = max(r.get("hs", 0), p.get("runs", 0))
    except Exception:
        logging.getLogger("cricket").exception("could not read tournament history")
    return r


def usercard_kb(uid, on="all"):
    btn = lambda m: Btn(("• " if m == on else "") + MODE_NAMES[m], callback_data=f"uc:{m}:{uid}")
    return Markup([[btn("all"), btn("solo")], [btn("team"), btn("tour")]])


def mode_text(uid, mode, name) -> str:
    r = MSTATS.get(str(uid), {}).get(mode)
    if mode == "tour":
        old = tour_history(uid)
        if old.get("matches", 0) >= (r or {}).get("matches", 0):
            r = old
    head = f"🪪 <b>{MODE_NAMES[mode].upper()} RECORD</b>\n👤 <b>{html.escape(name)}</b>\n"
    if not r:
        return head + ("<blockquote>No matches recorded here yet. Your next one will show up.\n"
                       "Older matches are counted in Overall.</blockquote>")
    g = lambda k: r.get(k, 0)
    avg = g("runs") / g("innings") if g("innings") else 0
    sr = g("runs") * 100 / g("balls") if g("balls") else 0
    eco = g("conceded") * 6 / g("bowl_balls") if g("bowl_balls") else 0
    return (head + f"<blockquote>🎮 Matches <b>{g('matches')}</b>  |  Wins <b>{g('wins')}</b>  |  POTM <b>{g('potm')}</b></blockquote>\n"
            f"<blockquote>🏏 Runs <b>{g('runs')}</b>  |  Highest <b>{g('hs')}</b>\n"
            f"Average <b>{avg:.2f}</b>  |  SR <b>{sr:.1f}</b>\n"
            f"4s <b>{g('fours')}</b>  |  6s <b>{g('sixes')}</b>  |  50s <b>{g('fifties')}</b>  |  100s <b>{g('hundreds')}</b></blockquote>\n"
            f"<blockquote>⚾ Wickets <b>{g('wkts')}</b>  |  Economy <b>{eco:.2f}</b>\n"
            f"Overs <b>{g('bowl_balls') // 6}.{g('bowl_balls') % 6}</b>  |  Hat-tricks <b>{g('hattricks')}</b></blockquote>")


async def usercard_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    _, mode, uid = q.data.split(":")
    uid = int(uid)
    r = STORE.get_stats(uid)
    if not r:
        return await q.answer("No stats yet.", show_alert=True)
    if mode == "all":
        lvl, cur = r["xp"] // 1000 + 1, r["xp"] % 1000
        pct = cur // 10
        bar = "▰" * (pct // 10) + "▱" * (10 - pct // 10)
        tier = next(t for lim, t in TIERS if lvl < lim)
        bat_s, bowl_s = r["runs"], r["wkts"] * 8
        role = ("All Rounder" if min(bat_s, bowl_s) and max(bat_s, bowl_s) / min(bat_s, bowl_s) < 2
                else "Batter" if bat_s >= bowl_s else "Bowler")
        text = _usercard_text(
            r, uid, html.escape(r["name"]), lvl, cur, pct, bar, tier, role,
            r["runs"] / r["innings"] if r["innings"] else 0, r["runs"] * 100 / r["balls"] if r["balls"] else 0,
            r["conceded"] * 6 / r["bowl_balls"] if r["bowl_balls"] else 0,
            r["wins"] * 100 / r["matches"] if r["matches"] else 0,
            "".join("🟢" if c == "W" else "🔴" for c in r["form"]) or "—")
        jersey = jersey_of(uid)
        text = text.replace("{JERSEY}", f" · 👕 <b>#{jersey}</b>" if jersey is not None else "").replace("{COUNTRY}", "")
    else:
        text = mode_text(uid, mode, r["name"])
    await q.answer()
    try:
        if q.message.photo or q.message.video or q.message.animation:
            await q.edit_message_caption(caption=text, parse_mode=HTML, reply_markup=usercard_kb(uid, mode))
        else:
            await q.edit_message_text(text, parse_mode=HTML, reply_markup=usercard_kb(uid, mode))
    except TelegramError:
        pass


# ---------- /shop and /card (paid with Matrix Cash) ----------
SHOP = STORE.load_json("shop", {})  # {"<uid>": {"cards": [...], "card": "rare", "boost": until}}
CARDS = {"common": ("🏏", "Gully Cricket", 0, (150, 160, 175)), "uncommon": ("⚡", "Thunder Striker", 1000, (60, 190, 100)),
         "rare": ("❄️", "Frozen Nerves", 2500, (60, 130, 240)), "epic": ("👑", "Royal Throne", 6000, (165, 90, 235)),
         "legendary": ("☄️", "Doomsday", 15000, (255, 96, 40))}
BOOSTS = {"1": 500, "3": 1000, "5": 1300, "10": 2000}  # days -> price


def shop_user(uid) -> dict:
    return SHOP.get(str(uid)) or {}


def owned_cards(uid) -> list:
    return ["common"] + shop_user(uid).get("cards", [])


def shop_view(uid, page="home"):
    """Shop front with two counters (cards, power-ups), so each screen stays short."""
    money = f"💰 Wallet: <b>{_short_num(cash_total(uid))}</b> Cash"
    back = [Btn("◀️ Back", callback_data=f"sh:home:x:{uid}")]
    if page == "cards":
        text = f"🃏 <b>CARD VAULT</b>\n{money}\n<blockquote>Collect a card and show it off with /card</blockquote>"
        rows = [[Btn(f"{i} {n}  |  " + ("Owned ✅" if k in owned_cards(uid) else f"{price:,}"),
                     callback_data=f"sh:ask:{k}:{uid}")] for k, (i, n, price, _) in CARDS.items() if price]
    elif page == "boost":
        text = f"🚀 <b>POWER-UPS</b>\n{money}\n<blockquote>Turbo XP: every match gives double XP</blockquote>"
        rows = [[Btn(f"Turbo XP  {d} day{'s' if d != '1' else ''}  |  {price:,}", callback_data=f"sh:ask:b{d}:{uid}")]
                for d, price in BOOSTS.items()]
    else:
        text = (f"🏪 <b>MATRIX DUGOUT STORE</b>\n{money}\n"
                "<blockquote>Gear up for your next match. Pick a counter.</blockquote>")
        return text, Markup([[Btn("🃏 Card Vault", callback_data=f"sh:cards:x:{uid}")],
                             [Btn("🚀 Power-Ups", callback_data=f"sh:boost:x:{uid}")],
                             [Btn("🎒 My Locker", callback_data=f"sh:inv:x:{uid}")]])
    return text, Markup(rows + [back])


async def shop_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    text, kb = shop_view(update.effective_user.id)
    await update.effective_message.reply_text(text, parse_mode=HTML, reply_markup=kb)


def inventory_view(uid):
    mine = shop_user(uid).get("card", "common")
    left = shop_user(uid).get("boost", 0) - time.time()
    text = "🎒 <b>MY LOCKER</b>\nTap a card to use it on /card."
    if left > 0:
        text += f"\n🚀 Turbo XP: <b>{int(left // 86400)}d {int(left % 86400 // 3600)}h</b> left"
    rows = [[Btn(f"{CARDS[k][0]} {CARDS[k][1]}" + ("  ✅" if k == mine else ""), callback_data=f"sh:use:{k}:{uid}")]
            for k in owned_cards(uid)]
    rows.append([Btn("🏪 Store", callback_data=f"sh:home:x:{uid}")])
    return text, Markup(rows)


async def shop_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    _, act, item, uid = q.data.split(":")
    uid = int(uid)
    if q.from_user.id != uid:
        return await q.answer("Open your own with /shop.", show_alert=True)
    boost = BOOSTS.get(item[1:]) if item.startswith("b") else None
    price = boost or (CARDS[item][2] if item in CARDS else 0)
    title = f"{item[1:]}-day Turbo XP" if boost else (f"{CARDS[item][1]} Card" if item in CARDS else "")
    note, alert = None, False
    if act == "ask":
        if not boost and item in owned_cards(uid):
            return await q.answer("You already own this card.", show_alert=True)
        await q.answer()
        view = (f"🛍 <b>{title}</b>\n<blockquote>Price: <b>{price:,}</b> Cash\n"
                f"Your balance: <b>{_short_num(cash_total(uid))}</b></blockquote>",
                Markup([[Btn("✅ Buy", callback_data=f"sh:buy:{item}:{uid}"),
                         Btn("◀️ Back", callback_data=f"sh:home:x:{uid}")]]))
    else:
        if act == "buy":  # no await between the check and the payment, so a double tap can't overspend
            if not boost and item in owned_cards(uid):
                return await q.answer("You already own this card.", show_alert=True)
            if cash_total(uid) < price:
                return await q.answer("Not enough Matrix Cash.", show_alert=True)
            u = SHOP.setdefault(str(uid), {})
            cash_add(uid, -price, q.from_user.full_name)
            if boost:
                u["boost"] = max(u.get("boost", 0), time.time()) + int(item[1:]) * 86400
            else:
                u.setdefault("cards", []).append(item)
                u["card"] = item
            note, alert = f"✅ Bought: {title}", True
        elif act == "use" and item in owned_cards(uid):
            SHOP.setdefault(str(uid), {})["card"] = item
            note = f"{CARDS[item][1]} card selected"
        STORE.save_json("shop", SHOP)
        await q.answer(note, show_alert=alert)
        view = inventory_view(uid) if act in ("inv", "use") else shop_view(uid, act)
    try:
        await q.edit_message_text(view[0], parse_mode=HTML, reply_markup=view[1])
    except TelegramError:
        pass


# Card art lives in assets/card_<key>.jpg (1070 x 1470). Per card: number colour, photo box,
# crowns that sit on top of the photo, centre of the name plate, centres of the two rows of ratings.
_GOLD, _ICE = (255, 208, 30), (80, 222, 255)
_CROWN = lambda x1, y1, x2, y2: [(x1, y2), (x1, y1 + 15), ((x1 + x2) // 2, y1), (x2, y1 + 15), (x2, y2)]
CARD_ART = {
    "common": (_ICE, (268, 304, 812, 803), [_CROWN(460, 765, 610, 835)], 925, (1070, 1253)),
    "uncommon": (_GOLD, (268, 304, 812, 803), [_CROWN(462, 750, 604, 835)], 925, (1074, 1256)),
    "rare": (_ICE, (268, 304, 812, 803), [_CROWN(458, 755, 615, 835)], 925, (1071, 1253)),
    "epic": (_GOLD, (270, 336, 810, 800), [_CROWN(476, 300, 600, 362), _CROWN(450, 725, 630, 835)], 922, (1069, 1252)),
    "legendary": ((90, 255, 30), (265, 232, 818, 766), [_CROWN(450, 722, 625, 825)], 878, (1037, 1242)),
}


def _card_word(img, center, text, size, colour):
    """Slanted bold lettering with a dark edge, centred on `center`."""
    from PIL import Image
    w, h = int(_mixed_width(text, size)) + size, size * 2
    layer = Image.new("RGBA", (w, h), (0, 0, 0, 0))
    for dx, dy in ((-3, 0), (3, 0), (0, -3), (0, 3), (5, 6)):
        _draw_mixed(layer, (w // 2 + dx, h // 2 + dy), text, size, True, (5, 6, 12), "m")
    _draw_mixed(layer, (w // 2, h // 2), text, size, True, colour, "m")
    layer = layer.transform((w, h), Image.Transform.AFFINE, (1, 0.2, -0.2 * h / 2, 0, 1, 0),
                            resample=Image.Resampling.BICUBIC)
    img.paste(layer, (center[0] - w // 2, center[1] - h // 2), layer)


def _player_card_png(name, rarity, stats, avatar=None) -> bytes:
    """The card art with this player's photo, name and four ratings on it."""
    import io
    from PIL import Image, ImageDraw, ImageOps
    colour, box, crowns, name_y, rows = CARD_ART[rarity]
    here = os.path.dirname(os.path.abspath(__file__))
    paths = [os.path.join(d, f"card_{rarity}{ext}") for d in (ASSET_DIR, os.path.join(here, "assets"), here)
             for ext in (".png", ".jpg")]
    path = next((p for p in paths if os.path.isfile(p)), paths[0])  # added with /addpng
    art = Image.open(path).convert("RGB")
    if art.size != (1070, 1470):
        art = art.resize((1070, 1470))
    img = art.copy()
    size = (box[2] - box[0], box[3] - box[1])
    pic = None
    if avatar:
        try:
            pic = ImageOps.fit(Image.open(io.BytesIO(avatar)).convert("RGB"), size)
        except Exception:
            pass
    if pic:
        img.paste(pic, box[:2])
        mask = Image.new("L", art.size, 0)  # put the crowns back over the photo
        for shape in crowns:
            ImageDraw.Draw(mask).polygon(shape, fill=255)
        img.paste(art, (0, 0), mask)
    elif name[:1].upper() != "M":  # the art already shows an M: cover it for other initials
        cx, cy = (box[0] + box[2]) // 2, (box[1] + box[3]) // 2
        ImageDraw.Draw(img).rectangle((cx - 140, cy - 125, cx + 140, cy + 125), fill=(8, 10, 18))
        _card_word(img, (cx, cy), (name[:1] or "?").upper(), 220, colour)
    fit = 96
    while fit > 48 and _mixed_width(name, fit) > 500:
        fit -= 4
    while len(name) > 3 and _mixed_width(name, fit) > 500:
        name = name[:-1]
    _card_word(img, (548, name_y), name, fit, (245, 248, 255))
    for i, (_, value) in enumerate(stats):
        _card_word(img, ((314, 790)[i % 2], rows[i // 2]), str(value), 92, colour)
    out = io.BytesIO()
    img.save(out, "JPEG", quality=92)
    return out.getvalue()


def card_ratings(r) -> list:
    """FIFA-style ratings from 40 to 99. They stay modest until a player has 20 matches."""
    g = lambda k: (r or {}).get(k, 0) or 0
    seen = min(g("matches") / 20, 1)
    score = lambda value, best: max(0.0, min(value / best, 1.0))
    rate = lambda part: round(40 + 59 * part * seen)
    bat = power = bowl = 0.0
    if g("balls"):
        bat = 0.6 * score(g("runs") / max(g("innings"), 1), 30) + 0.4 * score(g("runs") * 100 / g("balls"), 350)
        power = score((g("fours") + g("sixes")) / g("balls"), 0.5)
    if g("bowl_balls"):
        eco = g("conceded") * 6 / g("bowl_balls")
        bowl = 0.6 * score(g("wkts") / max(g("matches"), 1), 1.2) + 0.4 * score(24 - eco, 14)
    win = score(g("wins") / max(g("matches"), 1), 0.7)
    overall = 0.5 * max(bat, bowl) + 0.2 * min(bat, bowl) + 0.15 * power + 0.15 * win
    return [("BATTING", rate(bat)), ("BOWLING", rate(bowl)), ("POWER", rate(power)), ("OVERALL", rate(overall))]


async def card_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/card - your player card (reply to someone to see theirs)."""
    msg = update.effective_message
    reply = msg.reply_to_message
    user = reply.from_user if reply and reply.from_user and not reply.from_user.is_bot else update.effective_user
    rarity = shop_user(user.id).get("card", "common")
    r = STORE.get_stats(user.id) or {}
    stats = card_ratings(r)
    avatar = None
    try:
        photos = await ctx.bot.get_user_profile_photos(user.id, limit=1)
        if photos.photos:
            f = await ctx.bot.get_file(photos.photos[0][-1].file_id)
            avatar = bytes(await f.download_as_bytearray())
    except Exception:
        pass
    caption = (f"{CARDS[rarity][0]} <b>{CARDS[rarity][1]} Player Card</b>\n👤 {link(user.id, user.full_name)}\n"
               "Upgrade it in /shop")
    try:
        png = await asyncio.to_thread(_player_card_png, user.full_name, rarity, stats, avatar)
        await msg.reply_photo(png, caption=caption, parse_mode=HTML)
    except Exception:
        logging.getLogger("cricket").exception("player card image failed")
        await msg.reply_text(caption + "\n<blockquote>" + "\n".join(f"{a}: <b>{b}</b>" for a, b in stats)
                             + "</blockquote>", parse_mode=HTML)


async def user_card(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/user_card - your stats, or reply to someone's message to see theirs."""
    msg = update.message
    target = msg.reply_to_message.from_user if msg.reply_to_message else update.effective_user
    try:
        r = STORE.get_stats(target.id)
    except Exception as e:
        print("[store] could not read stats:", e)
        r = None
    if not r or not r["matches"]:
        await msg.reply_text("No stats yet. Play a match first! 🏏")
        return
    lvl, cur = r["xp"] // 1000 + 1, r["xp"] % 1000
    pct = cur // 10
    bar = "▰" * (pct // 10) + "▱" * (10 - pct // 10)
    tier = next(t for lim, t in TIERS if lvl < lim)
    bat_s, bowl_s = r["runs"], r["wkts"] * 8
    if min(bat_s, bowl_s) and max(bat_s, bowl_s) / min(bat_s, bowl_s) < 2:
        role = "All Rounder"
    else:
        role = "Batter" if bat_s >= bowl_s else "Bowler"
    avg = r["runs"] / r["innings"] if r["innings"] else 0
    sr = r["runs"] / r["balls"] * 100 if r["balls"] else 0
    eco = r["conceded"] / (r["bowl_balls"] / 6) if r["bowl_balls"] else 0
    wr = r["wins"] / r["matches"] * 100
    form = "".join("🟢" if c == "W" else "🔴" for c in r["form"]) or "—"
    name = html.escape(r["name"])
    text = _usercard_text(r, target.id, name, lvl, cur, pct, bar, tier, role, avg, sr, eco, wr, form)
    chat_id = update.effective_chat.id
    jersey = jersey_of(target.id)
    streak = len(r["form"]) - len(r["form"].rstrip("W")) if r["form"] else 0
    gen = await Generating(ctx, chat_id, "🪪 <b>Generating user card...</b>").start()
    avatar = None
    try:  # the person's own profile picture goes in the round frame of the card
        photos = await ctx.bot.get_user_profile_photos(target.id, limit=1)
        if photos.total_count and photos.photos:
            f = await ctx.bot.get_file(photos.photos[0][-1].file_id)
            avatar = bytes(await f.download_as_bytearray())
    except Exception:
        avatar = None
    plain = text.replace("{JERSEY}", f" · 👕 <b>#{jersey}</b>" if jersey is not None else "").replace("{COUNTRY}", "")
    try:
        import asyncio
        try:
            import miniapp as profile_mode
            ctry = profile_mode.country_of(target.id)  # (flag, name) or None
        except Exception:
            ctry = None
        png = await asyncio.to_thread(_card_png, r, target.id, r["name"], lvl, cur, tier, role, streak, jersey, avatar,
                                      ctry[1] if ctry else None)
        await gen.stop()  # the card is ready: remove the note, then post it
        cap = text
        if jersey is not None:
            cap = cap.replace("{JERSEY}", f" · 👕 <b>#{jersey}</b>")
        if ctry:
            cap = cap.replace("{COUNTRY}", f"🌍 {ctry[0]} <b>{html.escape(ctry[1])}</b>\n")
        cap = cap.replace("{JERSEY}", "").replace("{COUNTRY}", "")
        if len(html.unescape(re.sub(r"<[^>]+>", "", cap))) <= 1000:
            await _retry(ctx.bot.send_photo, chat_id, png, caption=cap, parse_mode=HTML, reply_markup=usercard_kb(target.id))
        else:  # too long for a caption: picture first, then the full text card
            await _retry(ctx.bot.send_photo, chat_id, png)
            await say(ctx, chat_id, cap, usercard_kb(target.id))
        return
    except Exception:
        logging.getLogger("cricket").exception("usercard image failed, sending the text card")
    await gen.stop()
    try:  # fallback: the old text card
        if avatar is not None:
            await ctx.bot.send_photo(chat_id, avatar, caption=plain, parse_mode=HTML, reply_markup=usercard_kb(target.id))
            return
    except TelegramError:
        pass
    if MEDIA.get("user_card"):
        if await say_media(ctx, chat_id, "user_card", plain, usercard_kb(target.id)):
            return
    await say(ctx, chat_id, plain, usercard_kb(target.id))


async def user_ranks_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/user_ranks - all-time leaders of the whole bot: runs, wickets, sixes, fours, HS, best figures."""
    msg = update.message
    try:
        rows = STORE.all_stats()
    except Exception as e:
        print("[store] could not read bot stats:", e)
        rows = []
    if not rows:
        await msg.reply_text("No stats yet. Play a match first! 🏏")
        return
    medals = ["🥇", "🥈", "🥉", "4️⃣", "5️⃣"]

    def board(title, key, fmt, rows_=None, sort_key=None):
        pool = rows_ if rows_ is not None else [r for r in rows if r.get(key)]
        pool = sorted(pool, key=sort_key or (lambda r: -r[key]))[:5]
        if not pool:
            return f"<b>{title}</b>\n—"
        body = "\n".join(f"{medals[i]} {html.escape(str(r.get('name') or 'Player'))} · {fmt(r)}"
                         for i, r in enumerate(pool))
        return f"<b>{title}</b>\n{body}"

    best = [r for r in rows if r.get("best_w")]
    sections = [
        board("🟠 MOST RUNS", "runs", lambda r: f"{r['runs']} runs"),
        board("🟣 MOST WICKETS", "wkts", lambda r: f"{r['wkts']} wkts"),
        board("💥 MOST SIXES", "sixes", lambda r: f"{r['sixes']} sixes"),
        board("🎯 MOST FOURS", "fours", lambda r: f"{r['fours']} fours"),
        board("🔥 HIGHEST SCORE", "hs", lambda r: f"{r['hs']} runs"),
        board("⚾ BEST FIGURES", "best_w", lambda r: f"{r['best_w']}/{r['best_r']}",
              rows_=best, sort_key=lambda r: (-r["best_w"], r["best_r"])),
    ]
    text = (f"🏏 <b>MATRIX CRICKET BOT · ALL-TIME LEADERS</b>\n👥 Players: {len(rows)}\n{LINE}\n\n"
            + "\n".join(f"<blockquote>{sec}</blockquote>" for sec in sections))
    await msg.reply_text(text, parse_mode=HTML)


# ---------- /botstats : bot-wide statistics ----------
BOT_VERSION = "1.0.0"
_BOOT_TIME = time.time()
BSTAT = STORE.load_json("botstats", {"seen": {}, "done": 0})   # seen: {uid: [first seen, last seen]} (epoch secs)
BSTAT.setdefault("seen", {})
BSTAT.setdefault("done", 0)
_BSTAT_SAVED = [0.0]


def _bstat_save(force: bool = False):
    if force or time.time() - _BSTAT_SAVED[0] > 60:  # at most once a minute
        _BSTAT_SAVED[0] = time.time()
        try:
            STORE.save_json("botstats", BSTAT)
        except Exception as e:
            print("[botstats] could not save:", e)


def bstat_seen(uid: int):
    """Called for every update: remembers when each user first and last used the bot."""
    now = int(time.time())
    e = BSTAT["seen"].get(str(uid))
    if e is None:
        BSTAT["seen"][str(uid)] = [now, now]
        _bstat_save(True)
    else:
        e[1] = now
        _bstat_save()


def bstat_match_done(chat_id=None, kind=None):
    BSTAT["done"] = int(BSTAT.get("done", 0)) + 1
    if kind:
        k = BSTAT.setdefault("kinds", {})
        k[kind] = int(k.get(kind, 0)) + 1
    if chat_id:
        gr = BSTAT.setdefault("groups", {})
        gr[str(chat_id)] = int(gr.get(str(chat_id), 0)) + 1
    _bstat_save(True)


def _fmt_uptime(secs: float) -> str:
    secs = int(secs)
    d, rem = divmod(secs, 86400)
    h, rem = divmod(rem, 3600)
    m = rem // 60
    if d:
        return f"{d} Day{'s' if d != 1 else ''} {h} Hr"
    if h:
        return f"{h} Hr {m} Min"
    return f"{m} Min"


async def bothealth_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/bothealth - owner-only live checks for Telegram, storage and optional modules."""
    if not owner_ok(update, strict=True):
        return

    checks = {}
    try:
        if STORE.kind == "mongo":
            STORE.client.admin.command("ping")
        else:
            STORE.db.execute("SELECT 1").fetchone()
        checks["Storage"] = "OK"
    except Exception as e:
        checks["Storage"] = f"FAILED · {type(e).__name__}: {e}"

    try:
        me = await ctx.bot.get_me()
        checks["Telegram API"] = f"OK · @{me.username}" if me.username else "OK"
    except Exception as e:
        checks["Telegram API"] = f"FAILED · {type(e).__name__}: {e}"

    checks["Tournament module"] = "Loaded" if "tournament_mode" in sys.modules else "NOT LOADED"
    checks["Club module"] = "Loaded" if "club_mode" in sys.modules else "Not loaded"
    checks["Auction module"] = "Loaded" if "auction_mode" in sys.modules else "Not loaded"
    checks["Automatic backup"] = ("MongoDB managed" if STORE.kind == "mongo" else
                                   ("Enabled" if BACKUP_OK else "Disabled · restore/backup needs attention"))

    live_solo = sum(1 for g in games.values() if getattr(g, "state", "") in SOLO_LIVE)
    live_team = sum(1 for g in tgames.values() if getattr(g, "state", "") in PLAY_STATES)
    stuck = sum(1 for g in tgames.values() if getattr(g, "tour", None) and
                getattr(g, "state", "") == "busy" and not getattr(g, "resolving", False))
    uptime = _fmt_uptime(time.time() - _PROCESS_STARTED_AT)
    lines = [f"<b>{html.escape(k)}:</b> {html.escape(str(v))}" for k, v in checks.items()]
    lines += [f"<b>Uptime:</b> {html.escape(uptime)}",
              f"<b>Live matches:</b> {live_solo + live_team} (solo {live_solo}, team {live_team})",
              f"<b>Restorable tournament matches:</b> {sum(1 for g in tgames.values() if g.tour)}",
              f"<b>Stale busy matches:</b> {stuck}",
              f"<b>Storage mode:</b> {html.escape(str(STORE.kind))}"]
    healthy = checks["Storage"] == "OK" and checks["Telegram API"].startswith("OK") and checks["Tournament module"] == "Loaded"
    heading = "🟢 BOT HEALTH · OK" if healthy else "🟠 BOT HEALTH · CHECK REQUIRED"
    await update.effective_message.reply_text(
        f"<b>『 {heading} 』</b>\n{LINE}\n" + "\n".join(lines), parse_mode=HTML)


CHAT_TITLES: dict = {}   # group id -> title (filled as the bot sees messages)


def _sudo_ids():
    """Sudo users kept by the auction module (None when that module can't list them)."""
    for name in ("sudo_ids", "list_sudo", "get_sudo", "sudo_list"):
        fn = getattr(auction_mode, name, None) if auction_mode else None
        if callable(fn):
            try:
                return {int(x) for x in fn()}
            except Exception:
                pass
    for name in ("SUDO", "SUDO_USERS", "sudo"):
        v = getattr(auction_mode, name, None) if auction_mode else None
        if isinstance(v, (set, list, tuple, dict)):
            try:
                return {int(x) for x in v}
            except Exception:
                pass
    return None


def _bs_tree(*items):
    out = []
    for i, (k, v) in enumerate(items):
        out.append(f"{'└' if i == len(items) - 1 else '├'} {k}: <b>{v}</b>")
    return "\n".join(out)


def _bs_live():
    solo = sum(1 for g in games.values() if getattr(g, "state", "") in SOLO_LIVE)
    team = sum(1 for g in tgames.values() if getattr(g, "state", "") in PLAY_STATES)
    tour = sum(1 for g in tgames.values() if getattr(g, "tour", None) and getattr(g, "state", "") in PLAY_STATES)
    return solo, team - tour, tour


def _bs_user_numbers(rows):
    now = time.time()
    day_start = now - now % 86400  # UTC midnight
    seen = BSTAT["seen"]
    ids = {str(r.get("uid", r.get("id"))) for r in rows if r.get("uid", r.get("id")) is not None}
    ids |= {str(u) for u in known_users} | set(seen)
    return {"total": len(ids),
            "d1": sum(1 for _, last in seen.values() if now - last < 86400),
            "d7": sum(1 for _, last in seen.values() if now - last < 7 * 86400),
            "new": sum(1 for first, _ in seen.values() if first >= day_start)}


async def _bs_group_name(ctx, cid: int) -> str:
    if cid in CHAT_TITLES:
        return CHAT_TITLES[cid]
    try:
        c = await asyncio.wait_for(ctx.bot.get_chat(cid), 4)
        CHAT_TITLES[cid] = c.title or f"Group {cid}"
    except Exception:
        CHAT_TITLES[cid] = f"Group {cid}"
    return CHAT_TITLES[cid]


async def _bs_render(ctx, page: str):
    """Text of one /botstats page."""
    try:
        rows = STORE.all_stats()
    except Exception as e:
        print("[store] could not read bot stats:", e)
        rows = []
    now = time.time()
    stamp = time.strftime("%d %b %Y · %H:%M:%S UTC", time.gmtime(now))
    foot = f"\n{LINE}\n🕒 <i>Updated: {stamp}</i>"
    u = _bs_user_numbers(rows)
    ls, lt, lo = _bs_live()
    live = ls + lt + lo
    done = int(BSTAT.get("done", 0))
    runs = sum(int(r.get("runs") or 0) for r in rows)
    wkts = sum(int(r.get("wkts") or 0) for r in rows)
    overs = sum(int(r.get("bowl_balls") or 0) for r in rows) // 6
    kinds = BSTAT.get("kinds", {})

    if page == "users":
        return (f"<b>『 🏏 PLAYER REGISTRY 』</b>\n{LINE}\n"
                f"<blockquote>" + _bs_tree(("Total Users", f"{u['total']:,}"), ("New Today", f"{u['new']:,}"),
                                           ("Active 24h", f"{u['d1']:,}"), ("Active 7d", f"{u['d7']:,}"),
                                           ("Banned", f"{len(BANNED):,}")) + "</blockquote>\n"
                f"🏏 <b>CAREER TOTALS</b>\n<blockquote>"
                + _bs_tree(("Runs", f"{runs:,}"), ("Wickets", f"{wkts:,}"), ("Overs bowled", f"{overs:,}"))
                + "</blockquote>" + foot)
    if page == "groups":
        counts = BSTAT.get("groups", {})
        ordered = sorted(known_chats, key=lambda c: -int(counts.get(str(c), 0)))
        top = ordered[:10]
        names = await asyncio.gather(*[_bs_group_name(ctx, c) for c in top])
        lines = [f"{i}. <b>{html.escape(n)}</b>\n   <code>{c}</code> · {int(counts.get(str(c), 0))} matches"
                 for i, (c, n) in enumerate(zip(top, names), 1)]
        more = f"\n<i>Showing the top 10 of {len(ordered)} groups.</i>" if len(ordered) > 10 else ""
        return (f"<b>『 🏟 STADIUMS 』</b>\n{LINE}\n"
                f"🏟 Total Groups: <b>{len(known_chats):,}</b>\n\n"
                + ("\n".join(lines) if lines else "No groups yet.") + more + foot)
    if page == "matches":
        return (f"<b>『 ⚔️ MATCH CENTER 』</b>\n{LINE}\n"
                f"<blockquote>" + _bs_tree(("Total Matches", f"{done + live:,}"), ("Completed", f"{done:,}"),
                                           ("Active now", f"{live:,}")) + "</blockquote>\n"
                f"🔥 <b>LIVE RIGHT NOW</b>\n<blockquote>"
                + _bs_tree(("Solo", ls), ("Team", lt), ("Tournament", lo)) + "</blockquote>\n"
                f"📊 <b>COMPLETED BY TYPE</b>\n<blockquote>"
                + _bs_tree(("Solo", f"{int(kinds.get('solo', 0)):,}"), ("Team", f"{int(kinds.get('team', 0)):,}"),
                           ("Tournament", f"{int(kinds.get('tour', 0)):,}"))
                + "</blockquote>\n<i>Type counts start from the day this dashboard was added.</i>" + foot)
    if page == "overlords":
        sudo = _sudo_ids()
        ids = sorted(OWNER_IDS)
        names = []
        for uid in ids:
            try:
                c = await asyncio.wait_for(ctx.bot.get_chat(uid), 4)
                nm_ = c.full_name or c.first_name or str(uid)
            except Exception:
                nm_ = str(uid)
            names.append(f"👑 <a href=\"tg://user?id={uid}\">{html.escape(nm_)}</a> · <code>{uid}</code>")
        sudo_line = f"{len(sudo):,}" if sudo is not None else "—"
        return (f"<b>『 🛡 STAFF ROOM 』</b>\n{LINE}\n"
                f"<blockquote>" + _bs_tree(("Owners", len(ids)), ("Sudo staff", sudo_line))
                + "</blockquote>\n" + "\n".join(names) + foot)
    if page == "system":
        t0 = time.perf_counter()
        try:
            if STORE.kind == "mongo":
                STORE.client.admin.command("ping")
            else:
                STORE.db.execute("SELECT 1").fetchone()
            db = f"Online ({(time.perf_counter() - t0) * 1000:.2f} ms)"
        except Exception as e:
            db = f"Offline · {type(e).__name__}"
        t1 = time.perf_counter()
        try:
            me = await ctx.bot.get_me()
            api = f"Connected ({(time.perf_counter() - t1) * 1000:.0f} ms) · @{me.username}"
        except Exception as e:
            api = f"Error · {type(e).__name__}"
        try:
            import telegram
            lib = f"python-telegram-bot {telegram.__version__}"
        except Exception:
            lib = "python-telegram-bot"
        mods = ", ".join(f"{n} {'✅' if m in sys.modules else '➖'}"
                         for n, m in (("Tournament", "tournament_mode"), ("Club", "club_mode"),
                                      ("Auction", "auction_mode")))
        return (f"<b>『 🖥 SERVER STATUS 』</b>\n{LINE}\n"
                f"<blockquote>" + _bs_tree(("Uptime", _fmt_uptime(now - _BOOT_TIME)), ("Database", db),
                                           ("Telegram API", html.escape(api)),
                                           ("Maintenance", "ON 🔒" if BOT_LOCKED[0] else "OFF (Normal)"),
                                           ("Storage", html.escape(str(STORE.kind))), ("Version", BOT_VERSION),
                                           ("Library", lib)) + "</blockquote>\n"
                f"🧩 {mods}" + foot)
    if page == "owner":
        return (f"<b>『 🔐 CONTROL ROOM 』</b>\n{LINE}\n"
                "<blockquote>/lockbot · /unlockbot — maintenance mode\n"
                "/bothealth — live health check\n/ban · /unban · /banlist — manage bans\n"
                "/broadcast — message every user and group\n/dummybroadcast — test a broadcast, sent only to you\n/backup · /restore — database backup\n"
                "/setplayzone · /setchannel — change the group and channel links</blockquote>" + foot)
    # home
    return (f"<b>『 📊 MATRIX CRICKET · LIVE BOARD 』</b>\n{LINE}\n"
            f"🏏 <b>{u['total']:,}</b> players · <b>{u['d1']:,}</b> active today · <b>{u['new']:,}</b> new\n"
            f"🏟 <b>{len(known_chats):,}</b> stadiums (groups)\n"
            f"⚔️ <b>{done + live:,}</b> matches · <b>{done:,}</b> finished · <b>{live:,}</b> live\n\n"
            f"<blockquote>🏆 {runs:,} runs  ·  🎯 {wkts:,} wickets  ·  ⏱ {overs:,} overs</blockquote>"
            f"<i>Active = used the bot in the last 24 hours.</i>" + foot)


def _bs_markup(page: str, staff: bool):
    def b(label, data, style=None):
        return InlineKeyboardButton(label, callback_data=data)
    refresh = b("♻️ Update", f"bs:r:{page}")
    if not staff:
        return InlineKeyboardMarkup([[refresh]])
    rows = [[b("🏏 Players", "bs:users"), b("🏟 Stadiums", "bs:groups"), b("⚔️ Matches", "bs:matches")],
            [b("🛡 Staff", "bs:overlords"), b("🖥 Server", "bs:system")],
            [refresh, b("🔐 Control Room", "bs:owner")]]
    if page != "home":
        rows.append([b("🏠 Home", "bs:home")])
    return InlineKeyboardMarkup(rows)


async def botstats_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/botstats - bot-wide dashboard. Everyone sees the overview; owners and sudo users get the
    Users / Groups / Matches / Overlords / System / Owner Panel buttons."""
    staff = bool(update.effective_user and _is_staff(update.effective_user.id))
    text = await _bs_render(ctx, "home")
    await update.message.reply_text(text, parse_mode=HTML, reply_markup=_bs_markup("home", staff),
                                    disable_web_page_preview=True)


async def botstats_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    parts = q.data.split(":")
    page = parts[2] if parts[1] == "r" and len(parts) > 2 else parts[1]
    staff = _is_staff(q.from_user.id)
    if page != "home" and not staff:
        await q.answer("Staff only.", show_alert=True)
        return
    await q.answer("Refreshed ✅" if parts[1] == "r" else None)
    text = await _bs_render(ctx, page)
    try:
        await q.edit_message_text(text, parse_mode=HTML, reply_markup=_bs_markup(page, staff),
                                  disable_web_page_preview=True)
    except BadRequest as e:
        if "not modified" not in str(e).lower():
            raise


async def edit_any(msg, text, reply_markup=None, parse_mode=None):
    """Edit a message whether it is plain text or a photo/video/GIF with caption."""
    try:
        if msg.text is not None:
            await msg.edit_text(text, reply_markup=reply_markup, parse_mode=HTML)
        else:
            await msg.edit_caption(caption=text, reply_markup=reply_markup,
                                   parse_mode=HTML)
    except BadRequest as e:
        if "not modified" not in str(e).lower():
            raise


# ---------- join a running match ----------
async def join_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/join - ask to join a running solo match; the host must accept."""
    chat, user, msg = update.effective_chat, update.effective_user, update.message
    g = games.get(chat.id)
    if not g or g.state == "setup":
        await msg.reply_text("No match is running. Use /start to create one.")
        return
    if g.duel:
        await msg.reply_text("⚔️ This is a 1v1 match. Only two players can play.")
        return
    if g.state == "lobby":
        await joingame(update, ctx)
        return
    if user.id in g.removed:
        await msg.reply_text("You were removed from this match, so you can't rejoin it.")
        return
    if user.id in g.players:
        await msg.reply_text("You're already in this match.")
        return
    if len(g.order) >= MAX_PLAYERS:
        await msg.reply_text("The match is full.")
        return
    if user.id in g.join_requests:
        await msg.reply_text("Your request is already waiting for the host.")
        return
    try:  # also verifies the user has started the bot in DM
        await ctx.bot.send_message(
            user.id, "📨 Join request sent to the host. I'll DM you when it's answered.")
    except Forbidden:
        await msg.reply_text(
            "Start me in DM first, then send /join again 👇",
            reply_markup=Markup([[Btn("💬 Start Bot in DM", url=f"https://t.me/{ctx.bot.username}?start=welcome")]]))
        return
    g.join_requests[user.id] = user.full_name
    kb = Markup([[Btn("✅ Accept", callback_data=f"jn:yes:{user.id}"),
                  Btn("❌ Reject", callback_data=f"jn:no:{user.id}")]])
    await say(ctx, chat.id,
              f"🙋 {link(user.id, user.full_name)} wants to join the match!\n"
              f"👑 Host {link(g.host_id, g.host_name)}, please confirm.", kb)
    ctx.job_queue.run_once(join_expire, 60, data=(chat.id, user.id),
                           name=f"jreq:{chat.id}:{user.id}")


async def join_expire(ctx):
    chat_id, uid = ctx.job.data
    g = games.get(chat_id)
    if g and g.join_requests.pop(uid, None):
        await say(ctx, chat_id, "⌛ A join request expired.")


async def jn_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    _, ans, uid_s = q.data.split(":")
    uid = int(uid_s)
    g = games.get(q.message.chat_id)
    if not g:
        await q.answer("This match has ended.", show_alert=True)
        return
    if q.from_user.id != g.host_id:
        await q.answer("Only the host can confirm.", show_alert=True)
        return
    name = g.join_requests.pop(uid, None)
    if name is None:
        await q.answer("This request is no longer active.", show_alert=True)
        return
    cancel_jobs(ctx, f"jreq:{g.chat_id}:{uid}")
    await q.answer()
    if ans == "no":
        await edit_any(q.message, f"❌ Host rejected {link(uid, name)}.")
        try:
            await ctx.bot.send_message(uid, "❌ The host rejected your join request.")
        except Forbidden:
            pass
        return
    if len(g.order) >= MAX_PLAYERS:
        await edit_any(q.message, f"⚠️ {link(uid, name)} can't be added right now.")
        return
    g.players[uid] = Player(uid, name)
    g.order.append(uid)  # joins the end of the batting order
    ug_add(uid, g.chat_id)
    await edit_any(q.message, f"✅ {link(uid, name)} joined the match! "
                              f"They bat last. [{len(g.order)}/{MAX_PLAYERS}]")
    try:
        await ctx.bot.send_message(uid, "✅ The host accepted you. You're in the match!")
    except Forbidden:
        pass


# ---------- tournament: placeholder player starts the bot mid-match ----------
async def relink_live_ghosts(ctx, user):
    """A placeholder (negative-id) player of a live tournament match talks to the bot / presses Start:
    swap the fake id for the real Telegram id everywhere in the match, so he can bat / bowl on his turn
    without the host re-adding him."""
    if not user or user.is_bot or not user.username:
        return
    key = user.username.lower()
    new = user.id
    for g in list(tgames.values()):
        try:
            if not getattr(g, "tour", None):
                continue
            hit = [(o, p) for o, p in g.players.items()
                   if isinstance(o, int) and o < 0 and str(p.name).strip().lstrip("@").lower() == key]
            if not hit or new in g.players:
                continue
            old, p = hit[0]
            del g.players[old]
            p.uid = new
            p.name = user.full_name or p.name
            p.dm_ok = new in known_users
            g.players[new] = p
            rm = lambda u: new if u == old else u
            for side in g.teams:
                g.teams[side] = [rm(u) for u in g.teams[side]]
            for d in (g.captains, g.vcs):
                for k in list(d):
                    d[k] = rm(d[k])
            for attr in ("out", "all_out", "rebat_used"):
                st = getattr(g, attr, None)
                if isinstance(st, set) and old in st:
                    st.discard(old); st.add(new)
            for attr in ("striker", "non_striker", "bowler", "last_bowler"):
                if getattr(g, attr, None) == old:
                    setattr(g, attr, new)
            g.bowl_hist = [(rm(u), v) for u, v in g.bowl_hist]
            if old in g.bets:
                g.bets[new] = g.bets.pop(old)
            ps = g.__dict__.get("pship")
            if ps and isinstance(ps.get("by"), dict) and old in ps["by"]:
                ps["by"][new] = ps["by"].pop(old)
            pend = getattr(g, "impact_pending", None)
            if isinstance(pend, dict):
                if pend.get("uid") == old:
                    pend["uid"] = new
                if isinstance(pend.get("bench"), list):
                    pend["bench"] = [rm(u) for u in pend["bench"]]
            ug_add(new, g.chat_id)
            try:
                persist_live_team_matches(force=True)
            except Exception:
                pass
            txt = f"✅ {html.escape(str(p.name))} is linked and can play now"
            if p.dm_ok:
                txt += " - DM connected!"
            else:
                txt += ". Please open the bot in DM and press /start so you can get your turn prompts."
            await ctx.bot.send_message(g.chat_id, txt, parse_mode="HTML")
        except Exception:
            logging.getLogger("cricket").exception("relink_live_ghosts")


# ---------- broadcast ----------
async def track(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Remember every DM user and group the bot sees, for /broadcast."""
    chat = update.effective_chat
    if not chat:
        return
    u = update.effective_user
    if u and not u.is_bot:
        try:
            bstat_seen(u.id)
        except Exception:
            pass
    if u and u.username and known_unames.get(u.username.lower()) != (u.id, u.full_name):
        known_unames[u.username.lower()] = (u.id, u.full_name)  # lets the host /add @username
        STORE.add_uname(u.username.lower(), u.id, u.full_name)
    if chat.type == ChatType.PRIVATE and chat.id not in known_users:
        known_users.add(chat.id)
        name = update.effective_user.full_name if update.effective_user else ""
        STORE.add_user(chat.id, name)
    elif chat.type in (ChatType.GROUP, ChatType.SUPERGROUP) and chat.id not in known_chats:
        known_chats.add(chat.id)
        STORE.add_chat(chat.id, chat.title or "")
    if chat.type in (ChatType.GROUP, ChatType.SUPERGROUP) and chat.title:
        CHAT_TITLES[chat.id] = chat.title
    if u and not u.is_bot and u.username:
        await relink_live_ghosts(ctx, u)


# =====================================================================
#                       /ban  /unban  /banlist
# =====================================================================
# /lockbot (owner only): the bot is under maintenance. Everyone except the owners gets a maintenance
# message and nothing else works until the owner sends /unlockbot (or /lockbot off).
_lk = STORE.load_json("botlock", {})
BOT_LOCKED = [bool(_lk.get("on")) if isinstance(_lk, dict) else False]
LOCK_MODES = ("team", "solo", "auction")
MODES_LOCKED = set(_lk.get("modes", [])) if isinstance(_lk, dict) else set()
AUCTION_HANDLERS = []  # filled when auction_mode registers, so its commands and buttons can be locked


def _locked_mode(update: Update):
    """Which locked mode this command / button belongs to, or None."""
    if not MODES_LOCKED:
        return None
    q, msg = update.callback_query, update.message
    data = (q.data or "") if q else ""
    words = ((msg.text or "") if msg else "").split()
    cmd = words[0][1:].split("@")[0].lower() if words and words[0].startswith("/") else ""
    if "team" in MODES_LOCKED and (data in ("mode:team", "mode:duo", "t:again", "t:again2") or cmd == "2v2"):
        return "team"
    if "solo" in MODES_LOCKED and (data == "mode:solo" or data == "duel:accept"
                                   or data.startswith(("vsb:yes", "gm:", "again:", "lob:join", "lob:start")) or cmd in ("1v1", "vsbot")):
        return "solo"
    if "auction" in MODES_LOCKED:
        chat = update.effective_chat
        if data == "auction":
            return "auction"
        cricket = bool(chat and (chat.id in games or chat.id in tgames))
        if (q or cmd) and words != ["/start"]:  # plain /start always works
            if cmd in ("join", "teams") and in_auction(update) and not cricket:
                return "auction"
            if any(h.check_update(update) not in (None, False) for h in AUCTION_HANDLERS):
                return "auction"
    return None


async def _set_mode_lock(msg, mode: str, on: bool):
    MODES_LOCKED.add(mode) if on else MODES_LOCKED.discard(mode)
    _set_lock(BOT_LOCKED[0])
    await msg.reply_text(f"🔒 <b>{mode.title()} mode locked.</b> Matches already running can finish." if on
                         else f"🔓 <b>{mode.title()} mode unlocked.</b>", parse_mode=HTML)
_LOCK_NOTE: dict = {}  # chat id -> when the maintenance note was last sent there (avoids spamming a group)
MAINTENANCE_TEXT = ("🛠 <b>BOT IS UNDER MAINTENANCE</b>\n"
                    "<blockquote>We're making things better right now.\n"
                    "Please try again a little later. Thank you for your patience! 🏏</blockquote>")


def _set_lock(on: bool):
    BOT_LOCKED[0] = on
    try:
        STORE.save_json("botlock", {"on": on, "modes": sorted(MODES_LOCKED)})
        backup_soon()
    except Exception as e:
        print("[lockbot] could not save:", e)


async def lock_gate(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Runs before every other handler (group -3): while the bot is locked only the owners get through."""
    u = update.effective_user
    if u and u.id in OWNER_IDS:
        return
    if not BOT_LOCKED[0]:
        mode = _locked_mode(update)
        if not mode:
            return
        note = f"🔒 {mode.title()} mode is locked right now. Please try again later."
        try:
            if update.callback_query:
                await update.callback_query.answer(note, show_alert=True)
            else:
                await update.message.reply_text(note)
        except TelegramError:
            pass
        raise ApplicationHandlerStop
    try:
        if update.callback_query:
            await update.callback_query.answer("🛠 The bot is under maintenance. Please try again later.", show_alert=True)
        elif update.message and (update.message.text or update.message.caption or "").startswith("/"):
            chat = update.effective_chat
            now = time.time()
            if chat and (chat.type == ChatType.PRIVATE or now - _LOCK_NOTE.get(chat.id, 0) > 30):
                _LOCK_NOTE[chat.id] = now
                await update.message.reply_text(MAINTENANCE_TEXT, parse_mode=HTML)
    except TelegramError:
        pass
    raise ApplicationHandlerStop


async def lockbot_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/lockbot - put the bot under maintenance (owner only). /lockbot off unlocks it again."""
    user, msg = update.effective_user, update.message
    if not user or user.id not in OWNER_IDS:
        return
    arg = ctx.args[0].lower() if ctx.args else ""
    if arg in LOCK_MODES:
        await _set_mode_lock(msg, arg, not (len(ctx.args) > 1 and ctx.args[1].lower() == "off"))
        return
    if arg and arg not in ("off", "unlock", "open"):  # a typo must not lock the whole bot
        await msg.reply_text("Usage: /lockbot · /lockbot team · /lockbot solo · /lockbot auction")
        return
    if arg:
        MODES_LOCKED.clear()
        _set_lock(False)
        await msg.reply_text("🔓 <b>Bot unlocked.</b> Everyone can use it again.", parse_mode=HTML)
        return
    _set_lock(True)
    await msg.reply_text("🔒 <b>Bot locked.</b>\nEveryone except the owners now gets “Bot is under maintenance”, "
                         "including players in running matches.\nSend /unlockbot when you're done.",
                         parse_mode=HTML)


async def unlockbot_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    user, msg = update.effective_user, update.message
    if not user or user.id not in OWNER_IDS:
        return
    arg = ctx.args[0].lower() if ctx.args else ""
    if arg in LOCK_MODES:
        await _set_mode_lock(msg, arg, False)
        return
    if arg:
        await msg.reply_text("Usage: /unlockbot · /unlockbot team · /unlockbot solo · /unlockbot auction")
        return
    MODES_LOCKED.clear()
    _set_lock(False)
    await msg.reply_text("🔓 <b>Bot unlocked.</b> Everyone can use it again.", parse_mode=HTML)


# =====================================================================
# A banned user can't use the bot at all: every command, button and number they send is ignored.
_b = STORE.load_json("banned", {})
BANNED = {int(k): v for k, v in (_b.items() if isinstance(_b, dict) else [])}  # uid -> {"name", "reason"}


def _save_bans():
    STORE.save_json("banned", {str(k): v for k, v in BANNED.items()})


def _is_staff(uid: int) -> bool:
    return (uid in OWNER_IDS or bool(SUDOACCESS.get(uid))
            or bool(auction_mode and auction_mode.is_sudo(uid)))


async def ban_gate(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Runs before every other handler (group -2): a banned user gets nothing."""
    u = update.effective_user
    if not u or u.id not in BANNED or _is_staff(u.id):
        return
    try:
        if update.callback_query:
            await update.callback_query.answer("🚫 You are banned from using this bot.", show_alert=True)
        elif update.message and (update.message.text or update.message.caption or "").startswith("/"):
            await update.message.reply_text("🚫 You are banned from using this bot.")
    except TelegramError:
        pass
    raise ApplicationHandlerStop


async def _ban_target(update, ctx):
    """-> (uid, name) from a replied message, a numeric id or a known @username; None if not found."""
    msg = update.message
    r = msg.reply_to_message
    if r and r.from_user and not r.from_user.is_bot:
        return r.from_user.id, r.from_user.full_name, list(ctx.args)
    args = list(ctx.args)
    if args:
        raw = args[0].lstrip("@")
        if raw.lstrip("-").isdigit():
            return int(raw), BANNED.get(int(raw), {}).get("name") or raw, args[1:]
        hit = known_unames.get(raw.lower())
        if hit:
            return hit[0], hit[1], args[1:]
    return None


async def arenatest_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/arenatest [players 1-10] - owners only: sends a sample Solo Arena image, or says exactly what is missing."""
    msg, u = update.message, update.effective_user
    if not u or u.id not in OWNER_IDS:
        return
    if make_solo_arena_image is None:
        await msg.reply_text(f"❌ graphics.py (solo arena) could not be imported: {_ARENA_IMPORT_ERR}")
        return
    n = 7
    if ctx.args and ctx.args[0].isdigit():
        n = max(1, min(10, int(ctx.args[0])))
    sample = ["Ronaldo7", "Thala_Fan", "MatrixKing", "CricMaster", "DhoniForever",
              "Legend7", "PowerHitter", "Dream11", "StrikerX", "GameChanger"][:n]
    buf = await asyncio.to_thread(make_solo_arena_image, sample)
    if buf is None:
        d = getattr(solo_arena_image, "_SA_DIR", "?")
        files = ["solo_arena_full.png", "solo_arena_small.png", "Montserrat-Italic.ttf"]
        state = ", ".join(f"{f}: {'ok' if os.path.exists(solo_arena_image._sa_path(f)) else 'MISSING'}" for f in files)
        await msg.reply_text(f"❌ Image failed. Looked in: {d}, its parent folder and the working folder\n{state}\nSee the bot log for the error.")
        return
    await ctx.bot.send_photo(msg.chat_id, buf, caption=f"✅ Solo Arena image works ({n} players)")


async def check_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/check @username | /check <id> | reply + /check - tells whether that user has started the bot in DM."""
    msg = update.message
    hit = await _ban_target(update, ctx)
    if not hit:
        raw = (ctx.args[0].lstrip("@") if ctx.args else "")
        if raw:
            await msg.reply_text(
                f"❓ I don't know @{html.escape(raw)} yet, so they have not started me "
                "(or never sent a message where I can see it).\nAsk them to open the bot and press Start.",
                reply_markup=start_dm_kb(ctx), parse_mode=HTML)
        else:
            await msg.reply_text("Usage: /check @username\nor reply to a user with /check, or /check <user id>")
        return
    uid, name, _ = hit
    started = None
    try:  # a silent probe: shows no message to the user, fails only if they never started / blocked the bot
        await ctx.bot.send_chat_action(uid, "typing")
        started = True
    except Forbidden:
        started = False
    except TelegramError:  # unclear (network, flood): fall back to what the bot has saved
        started = True if uid in known_users else None
    if started:
        known_users.add(uid)
        text = f"✅ {link(uid, str(name))} has <b>started</b> the bot. They are ready to play."
        kb = None
    elif started is False:
        known_users.discard(uid)
        text = (f"❌ {link(uid, str(name))} has <b>not started</b> the bot (or blocked it).\n"
                "Ask them to tap the button below and press <b>Start</b>.")
        kb = start_dm_kb(ctx)
    else:
        text = f"⚠️ I couldn't check {link(uid, str(name))} right now. Try again in a moment."
        kb = None
    await msg.reply_text(text, parse_mode=HTML, reply_markup=kb)


async def ban_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/ban (reply) | /ban @username | /ban <id>  [reason]  - owner / sudo only."""
    msg = update.message
    if not owner_ok(update, perm="ban"):
        return
    hit = await _ban_target(update, ctx)
    if not hit:
        await msg.reply_text("Usage: reply to the user with /ban [reason]\nor /ban @username [reason]\n"
                             "or /ban <user id> [reason]\n(@username works for people the bot has seen.)")
        return
    uid, name, rest = hit
    if _is_staff(uid):
        await msg.reply_text("🚫 You can't ban the bot owner or a sudo user.")
        return
    if uid in BANNED:
        await msg.reply_text(f"{html.escape(str(name))} is already banned.")
        return
    by = update.effective_user
    BANNED[uid] = {"name": str(name), "reason": " ".join(rest)[:200], "by": by.id,
                   "by_name": by.full_name, "at": int(time.time())}
    _save_bans()
    await msg.reply_text(f"🔨 <b>BANNED</b>\n{link(uid, str(name))} (<code>{uid}</code>) can no longer use the bot."
                         + f"\n📝 Reason: {html.escape(' '.join(rest)[:200] or 'Not given')}"
                         + f"\n👮 Banned by: {link(by.id, by.full_name)}",
                         parse_mode=HTML)


async def unban_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    msg = update.message
    if not owner_ok(update, perm="ban"):
        return
    hit = await _ban_target(update, ctx)
    if not hit:
        await msg.reply_text("Usage: reply to the user with /unban, or /unban @username, or /unban <user id>")
        return
    uid, name, _ = hit
    if uid not in BANNED:
        await msg.reply_text("That user isn't banned.")
        return
    me, info = update.effective_user.id, BANNED[uid]
    if me not in OWNER_IDS and info.get("by") != me:
        who = html.escape(info.get("by_name") or "the owner")
        await msg.reply_text(f"🚫 Only {who} (who banned this user) or the owner can unban.", parse_mode=HTML)
        return
    BANNED.pop(uid)
    _save_bans()
    await msg.reply_text(f"✅ <b>UNBANNED</b>\n{link(uid, str(name))} can use the bot again.", parse_mode=HTML)


async def banlist_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not owner_ok(update, perm="ban"):
        return
    if not BANNED:
        await update.message.reply_text("No one is banned.")
        return
    rows = []
    for i, (uid, v) in enumerate(BANNED.items(), 1):
        by = link(v["by"], v.get("by_name") or str(v["by"])) if v.get("by") else "Unknown (old ban)"
        when = time.strftime("%d %b %Y", time.localtime(v["at"])) if v.get("at") else "—"
        rows.append(f"<b>{i}. {link(uid, v['name'])}</b>\n"
                    f"├ 🆔 <code>{uid}</code>\n"
                    f"├ 📝 Reason: {html.escape(v.get('reason') or 'Not given')}\n"
                    f"├ 👮 Banned by: {by}\n"
                    f"└ 📅 Date: {when}")
    await say_long(ctx, update.effective_chat.id,
                   f"🔨 <b>BANNED USERS ({len(BANNED)})</b>\n{LINE}\n" + "\n\n".join(rows))


BC_USAGE = ("📣 <b>Broadcast</b>\n\n"
            "Reply to any message (text, photo, video…) with:\n"
            "<code>/broadcast</code> - everyone\n"
            "<code>/broadcast users</code> - DM users only\n"
            "<code>/broadcast groups</code> - groups only\n"
            "<code>/dummybroadcast</code> - test, only you get it\n\n"
            "Or send plain text: <code>/broadcast groups Hello everyone!</code>\n\n"
            "<b>Buttons:</b> tap <b>➕ Add button</b> on the confirmation, then send "
            "a link, @username or <code>Name - link</code>.")

BC_BUTTON = re.compile(r"\[([^\[\]\n]+)\|\s*((?:https?://|tg://|t\.me/)[^\s\[\]]+)\s*\]")


def bc_split_buttons(text: str):
    """Take the lines made only of [Label | link] out of `text` -> (remaining text, keyboard or None)."""
    body, rows = [], []
    for line in text.split("\n"):
        found = BC_BUTTON.findall(line)
        if found and not BC_BUTTON.sub("", line).strip():
            rows.append([InlineKeyboardButton(label.strip(), url=url) for label, url in found])
        else:
            body.append(line)
    return "\n".join(body).strip(), Markup(rows) if rows else None


BC_TYPED = re.compile(r"^\[?\s*(.+?)[\s|:–—-]+((?:https?://|tg://|t\.me/|@)[^\s\]]+)\s*\]?$")


BC_LINK_ONLY = re.compile(r"^(?:https?://|tg://|t\.me/|@)\S+$")


def bc_read_buttons(text: str):
    """One 'Name - link' or just a link per line -> list of buttons, or None if any line is neither."""
    out = []
    for line in filter(None, (x.strip() for x in text.split("\n"))):
        if BC_LINK_ONLY.match(line):
            label, url = "", line
        else:
            m = BC_TYPED.match(line)
            if not m:
                return None
            label, url = m.group(1).strip(" |:–—-["), m.group(2)
        if url.startswith("@"):
            url = "https://t.me/" + url[1:]
        url = url.replace("t.me/@", "t.me/")
        if not label:  # no name given: make one from the link
            name = re.match(r"(?:https?://)?t\.me/(\w+)/?$", url)
            label = f"📢 Join {name.group(1).replace('_', ' ')}" if name else "🔗 Open link"
        out.append(InlineKeyboardButton(label, url=url))
    return out or None


def bc_panel(ids, payload):
    """Confirmation text and keyboard for the pending broadcast."""
    groups = sum(1 for i in ids if i < 0)
    rows = payload.get("rows") or []
    add = [Btn("➕ Add button", callback_data="bc:row")]
    if rows:
        add = [Btn("➕ Below", callback_data="bc:row"), Btn("➕ Beside", callback_data="bc:same"),
               Btn("🗑 Remove all", callback_data="bc:clear")]
    kb = Markup([add, [Btn("✅ Send", callback_data="bc:yes"), Btn("✖️ Cancel", callback_data="bc:no")]])
    text = (f"📣 <b>Broadcast preview</b>\nTarget: <b>{payload['target']}</b>\n"
            f"Recipients: <b>{len(ids)}</b> (👤 {len(ids) - groups} · 💬 {groups})\n"
            f"Buttons: <b>{sum(len(r) for r in rows)}</b>\n\nSend it now?")
    return text, kb


class BcWaiting(filters.MessageFilter):
    def filter(self, message):
        return bool(message.from_user) and message.from_user.id in bc_wait


async def bc_button_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """The owner typed the button(s) after tapping ➕."""
    msg, uid = update.message, update.effective_user.id
    job = pending_bc.get(uid)
    if not job or not has_perm(uid, "broadcast"):
        bc_wait.pop(uid, None)
        return
    new = bc_read_buttons(msg.text)
    if not new:
        await msg.reply_text("That's not a link. Send a link or @username, like:\n@yourchannel\n\nOr tap ✖️ Cancel above.")
        return
    ids, payload = job
    color = payload.get("color")
    if color:
        new = [InlineKeyboardButton(b.text, url=b.url, api_kwargs={"style": color}) for b in new]
    old = payload.get("rows") or []
    rows = [list(r) for r in old]
    if bc_wait[uid] == "same" and rows:
        rows[-1].extend(new)
    else:
        rows.extend([b] for b in new)
    payload["rows"] = rows
    try:
        await bc_send(ctx.bot, msg.chat_id, payload)  # preview
    except TelegramError as e:
        payload["rows"] = old
        await msg.reply_text(f"❌ That didn't work: {e}\nCheck the link and send it again.")
        return
    bc_wait.pop(uid, None)
    text, kb = bc_panel(ids, payload)
    await msg.reply_text(text, reply_markup=kb, parse_mode=HTML)


async def broadcast(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    msg = update.message
    if not owner_ok(update, perm="broadcast"):
        return
    if update.effective_chat.type != ChatType.PRIVATE:
        await msg.reply_text("Please use /broadcast in my DM.")
        return
    parts = (msg.text or "").split(maxsplit=1)
    rest = parts[1] if len(parts) > 1 else ""
    target = "all"
    first = rest.split(maxsplit=1)[0].lower() if rest else ""
    if first in ("users", "groups", "all"):
        target, rest = first, rest[len(first):].strip()
    rest, markup = bc_split_buttons(rest)
    dummy = parts[0].split("@")[0].lower() == "/dummybroadcast"  # test run: only the sender gets it
    if dummy:
        target = "dummy (only you)"
    src = msg.reply_to_message
    if src and rest:  # replying: the replied message is what gets sent
        await msg.reply_text("When replying, add only button lines after /broadcast.\n"
                             "Format: [Label | https://link]")
        return
    if src:
        payload = {"kind": "copy", "chat_id": src.chat_id, "msg_id": src.message_id}
    elif rest:
        payload = {"kind": "text", "text": rest}
    else:
        await msg.reply_text(BC_USAGE, parse_mode=HTML)
        return
    users = STORE.user_ids() if target != "groups" else []
    groups = STORE.chat_ids() if target != "users" else []
    if dummy:
        users, groups = [update.effective_user.id], []
    ids = users + groups
    if not ids:
        await msg.reply_text("No recipients saved yet.")
        return
    payload["rows"] = [list(r) for r in markup.inline_keyboard] if markup else []
    payload["target"] = target
    bc_wait.pop(update.effective_user.id, None)
    if markup:  # show the owner exactly what will go out; a bad link fails here, not for everyone
        try:
            await bc_send(ctx.bot, msg.chat_id, payload)
        except TelegramError as e:
            await msg.reply_text(f"❌ Couldn't build the message: {e}\nCheck your button links.")
            return
    pending_bc[update.effective_user.id] = (ids, payload)
    text, kb = bc_panel(ids, payload)
    await msg.reply_text(text, reply_markup=kb, parse_mode=HTML)


async def bc_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not has_perm(q.from_user.id, "broadcast"):
        await q.answer("You don't have broadcast access.", show_alert=True)
        return
    uid, action = q.from_user.id, q.data.split(":")[1]
    mode = bc_wait.pop(uid, None)
    if action in ("primary", "success", "danger", "plain"):  # colour picked for the next button
        await q.answer()
        job = pending_bc.get(uid)
        if not job:
            await edit_any(q.message, "⌛ Nothing pending. Use /broadcast again.")
            return
        job[1]["color"] = None if action == "plain" else action
        bc_wait[uid] = mode or "row"
        await edit_any(q.message, "Now send a link or @username:\n@yourchannel\n\n"
                                  "To choose the button name:\nJoin channel - @yourchannel")
        return
    if action in ("row", "same", "clear"):
        await q.answer()
        job = pending_bc.get(uid)
        if not job:
            await edit_any(q.message, "⌛ Nothing pending. Use /broadcast again.")
        elif action == "clear":
            job[1]["rows"] = []
            text, kb = bc_panel(*job)
            await edit_any(q.message, text, reply_markup=kb)
        else:
            bc_wait[uid] = action
            job[1]["color"] = None
            colors = Markup([[_lb_btn("Blue", "bc:primary", "primary"), _lb_btn("Green", "bc:success", "success")],
                             [_lb_btn("Red", "bc:danger", "danger"),
                              InlineKeyboardButton("Default", callback_data="bc:plain")]])
            await q.message.reply_text("🎨 Choose the button colour:", reply_markup=colors)
        return
    job = pending_bc.pop(uid, None)
    await q.answer()
    if q.data == "bc:no":
        await edit_any(q.message, "❌ Broadcast cancelled.")
        return
    if not job:
        await edit_any(q.message, "⌛ Nothing pending. Use /broadcast again.")
        return
    ids, payload = job
    await edit_any(q.message, f"📣 Broadcasting to {len(ids)} chats…")
    ctx.application.create_task(run_broadcast(ctx, q.from_user.id, ids, payload))


async def bc_send(bot, cid, payload):
    """Send one broadcast message, with its buttons if it has any."""
    markup = Markup(payload["rows"]) if payload.get("rows") else None
    if payload["kind"] == "copy":
        await bot.copy_message(cid, payload["chat_id"], payload["msg_id"], reply_markup=markup)
    else:
        await bot.send_message(cid, payload["text"], reply_markup=markup)


async def run_broadcast(ctx, owner_id, ids, payload):
    ok = failed = removed = 0
    for cid in ids:
        for _ in range(2):  # one retry after a flood-wait
            try:
                await bc_send(ctx.bot, cid, payload)
                ok += 1
                break
            except RetryAfter as e:
                await asyncio.sleep(e.retry_after + 1)
            except Forbidden:  # blocked the bot / bot was kicked
                STORE.remove_chat(cid)
                known_users.discard(cid)
                known_chats.discard(cid)
                removed += 1
                break
            except TelegramError:
                failed += 1
                break
        else:
            failed += 1
        await asyncio.sleep(0.05)  # stay under Telegram's rate limits
    await ctx.bot.send_message(
        owner_id, f"✅ Broadcast finished\n📨 Delivered: {ok}\n"
                  f"🚫 Blocked or removed: {removed}\n⚠️ Failed: {failed}")


async def leavesolo(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/leavesolo - leave the solo lobby (not allowed once the match has started)."""
    chat, user, msg = update.effective_chat, update.effective_user, update.message
    g = games.get(chat.id)
    if not g or g.state == "setup":
        await msg.reply_text("There's no open lobby here.")
        return
    if g.duel:
        await msg.reply_text("⚔️ Use /endgame to cancel a 1v1 challenge.")
        return
    if g.state != "lobby":
        await msg.reply_text("🚫 The match has already started, so you can't leave now.")
        return
    if user.id not in g.players:
        await msg.reply_text("You're not in the lobby.")
        return
    del g.players[user.id]
    ug_drop(user.id, chat.id)
    await msg.reply_text(f"👋 {link(user.id, user.full_name)} left the lobby. "
                         f"[{len(g.players)}/{MAX_PLAYERS}]", parse_mode=HTML)


def cancel_jobs(ctx, name):
    for j in ctx.job_queue.get_jobs_by_name(name):
        j.schedule_removal()


def cleanup(ctx, g):
    ctx.job_queue.run_once(_sweep_job, 0, data=g.chat_id)  # delete any leftover short-lived messages
    cancel_jobs(ctx, f"lobby:{g.chat_id}")
    cancel_jobs(ctx, f"warn:{g.chat_id}")
    cancel_jobs(ctx, f"move:{g.chat_id}")
    cancel_jobs(ctx, f"duel:{g.chat_id}")
    for uid in g.players:
        ug_drop(uid, g.chat_id)
    games.pop(g.chat_id, None)


def tour_host_ok(g, uid) -> bool:
    """True when `g` is a tournament match and `uid` is one of that tournament's hosts (main host or co-host)."""
    if not getattr(g, "tour", None):
        return False
    try:
        import tournament_mode as tmod
        tour = tmod._tour(g.tour[0])
        return bool(tour) and tmod._is_host(tour, uid)
    except Exception:
        return False


def is_match_host(g, user_id) -> bool:
    """Match setup is for the host only (plus the tournament hosts in a tournament match)."""
    return user_id == g.host_id or tour_host_ok(g, user_id)


async def is_admin(ctx, g, user_id) -> bool:
    if g and (user_id == g.host_id or tour_host_ok(g, user_id)):
        return True
    m = await ctx.bot.get_chat_member(g.chat_id, user_id)
    return m.status in ("administrator", "creator")


def striker(g) -> Player:
    return g.players[g.order[g.bat_idx]]


def pick_bowler(g):
    """Advance to the next player who is not the current striker."""
    n = len(g.order)
    while True:
        g.bowl_ptr = (g.bowl_ptr + 1) % n
        if g.bowl_ptr != g.bat_idx:
            break
    g.bowler_id = g.order[g.bowl_ptr]
    g.spell_balls = 0


# ---------- start & menus ----------
async def seticon_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Owner: /seticon playzone <premium emoji>  -> that button label gets the premium emoji as its icon."""
    msg = update.effective_message
    if not update.effective_user or update.effective_user.id not in OWNER_IDS:
        return
    text = msg.text or ""
    ents = [e for e in (msg.entities or []) if e.type == "custom_emoji" and e.custom_emoji_id]
    key = text[len(text.split()[0]):ents[0].offset].strip() if ents else ""
    if not ents or not key:
        await msg.reply_text("Usage: <code>/seticon playzone</code> + one premium emoji.\n"
                             "The word must be part of the button text (playzone, channel, registration, "
                             "add to group, support, solo, team, auction, tournament, commands...).",
                             parse_mode=HTML)
        return
    import miniapp as styled_buttons
    styled_buttons.set_icon(key, ents[0].custom_emoji_id)
    on = ""
    await msg.reply_text(f"✅ Icon saved for <b>{html.escape(key)}</b>. Send /start to see it.{on}",
                         parse_mode=HTML)


async def emojiid_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Send /emojiid + premium emoji (or reply to a message with them) to get their ids for button_icons.json."""
    msg = update.effective_message
    found = []
    for m in (msg, msg.reply_to_message):
        if not m:
            continue
        text = m.text or m.caption or ""
        for e in (m.entities or m.caption_entities or []):
            if e.type == "custom_emoji" and e.custom_emoji_id:
                found.append((m.parse_entity(e) if m.text else m.parse_caption_entity(e), e.custom_emoji_id))
    if not found:
        await msg.reply_text("Send <code>/emojiid</code> followed by premium emoji (or reply to a message "
                             "that has them) and I will give you their ids.", parse_mode=HTML)
        return
    await msg.reply_text("\n".join(f"{html.escape(ch)} <code>{cid}</code>" for ch, cid in found),
                         parse_mode=HTML)


async def emojipack_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Owners / sudo: /emojipack <t.me/addemoji/... link> lists every emoji of that pack with its id."""
    msg, u = update.effective_message, update.effective_user
    if not u or not _is_staff(u.id):
        return
    name = ctx.args[0].rstrip("/").split("/")[-1] if ctx.args else ""
    if not name:
        await msg.reply_text("Usage: <code>/emojipack https://t.me/addemoji/PackName</code>", parse_mode=HTML)
        return
    try:
        pack = await ctx.bot.get_sticker_set(name)
    except TelegramError as e:
        await msg.reply_text(f"I couldn't open that pack: {html.escape(str(e))}", parse_mode=HTML)
        return
    rows = [f"{i}. {html.escape(x.emoji or '')} <code>{x.custom_emoji_id}</code>"
            for i, x in enumerate(pack.stickers, 1) if x.custom_emoji_id]
    if not rows:
        await msg.reply_text("That is a sticker pack, not a premium emoji pack.")
        return
    for start_at in range(0, len(rows), 50):
        await msg.reply_text("\n".join(rows[start_at:start_at + 50]), parse_mode=HTML)


async def setemoji_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Owners / sudo. /setemoji <premium emoji...> | /setemoji 🏏 <premium emoji> | /setemoji <pack link>"""
    msg, u = update.effective_message, update.effective_user
    if not u or not _is_staff(u.id):
        return
    added = {}
    link_arg = next((a for a in ctx.args or [] if "addemoji/" in a), None)
    if link_arg:  # a whole pack: the first premium emoji for each normal one
        try:
            pack = await ctx.bot.get_sticker_set(link_arg.rstrip("/").split("/")[-1])
        except TelegramError as e:
            await msg.reply_text(f"I couldn't open that pack: {html.escape(str(e))}", parse_mode=HTML)
            return
        for x in pack.stickers:
            if x.emoji and x.custom_emoji_id:
                added.setdefault(x.emoji.replace("\ufe0f", ""), x.custom_emoji_id)
    else:
        source = msg if any(e.type == "custom_emoji" for e in msg.entities or []) else msg.reply_to_message
        ents = [e for e in ((source.entities or []) if source else []) if e.type == "custom_emoji"]
        for e in ents:
            added[source.parse_entity(e).replace("\ufe0f", "")] = e.custom_emoji_id
        first = ctx.args[0].replace("\ufe0f", "") if ctx.args else ""
        # "/setemoji 🏏 <premium>": put that premium emoji in place of 🏏, whatever it looks like
        # as a reply the command holds only 🏏; in one message it holds 🏏 and then the premium emoji
        replied = source is not msg
        if ents and first and not first.isascii() and (replied or len(ents) == 1):
            added = {first: ents[0].custom_emoji_id}
    if not added:
        await msg.reply_text("Usage:\n<code>/setemoji</code> + premium emoji\n"
                             "<code>/setemoji https://t.me/addemoji/PackName</code>", parse_mode=HTML)
        return
    PREMIUM.update(added)
    save_premium()
    await msg.reply_text(f"✅ Saved {len(added)} premium emoji ({len(PREMIUM)} in total).\n"
                         + " ".join(list(added)[:40]), parse_mode=HTML)


async def delemoji_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Owners / sudo. /delemoji 🏏  or  /delemoji all"""
    msg, u = update.effective_message, update.effective_user
    if not u or not _is_staff(u.id):
        return
    key = ctx.args[0].replace("\ufe0f", "") if ctx.args else ""
    if key == "all":
        PREMIUM.clear()
    elif PREMIUM.pop(key, None) is None:
        await msg.reply_text("Usage: /delemoji 🏏  or  /delemoji all")
        return
    save_premium()
    await msg.reply_text("✅ Removed.")


async def start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if update.effective_chat.type == ChatType.PRIVATE:
        uid = update.effective_user.id
        known_users.add(uid)
        try:
            if claim_welcome_bonus(uid, update.effective_user.full_name):
                await say(ctx, uid, f"🎁 <b>WELCOME BONUS!</b>\n{LINE}\n"
                                    f"<blockquote>💸 <b>+{WELCOME_BONUS:,} Cash</b> added to your balance.\n"
                                    "Use /balance to check it.</blockquote>")
        except Exception:
            logging.getLogger("cricket").exception("welcome bonus failed")
        for cid in ug_chats(uid):
            gm = games.get(cid) or tgames.get(cid)  # solo, team AND tournament matches
            if gm and uid in gm.players and not gm.players[uid].dm_ok:
                gm.players[uid].dm_ok = True
                await say(ctx, gm.chat_id, f"✅ {nm(gm.players[uid])} is ready, DM connected!")
        if ctx.args and ctx.args[0] == "country":  # "Choose in DM" button of /country in a group
            try:
                import miniapp as profile_mode
                await profile_mode.country_picker(update, ctx)
                return
            except Exception:
                logging.getLogger("cricket").exception("country picker failed")
        name = html.escape(update.effective_user.first_name)
        add_url = f"https://t.me/{ctx.bot.username}?startgroup=true"
        pz, chl = playzone_link(), channel_link()
        kb = Markup([
            [Btn("🎮 Playzone", url=pz) if pz else Btn("🎮 Playzone", callback_data="noop"),
             Btn("📣 Channel", url=chl) if chl else Btn("📣 Channel", callback_data="noop")],
            [Btn("🪪 Player Registration", callback_data="reg:start")],
            [Btn("🚀 Add to Group", url=add_url)],
            [Btn("🎧 Contact Support", url=SUPPORT_URL)],
        ])
        await say_media(
            ctx, update.effective_chat.id, "welcome",
            f"<b>『 🏏 MATRIX CRICKET BOT 』</b>\n{LINE}\n"
            f"👋 Welcome, <b>{name}</b>!\n"
            "<i>Hand cricket with your friends, right inside Telegram.</i>\n\n"
            "<blockquote>⚡ Solo, Team and 1v1 matches\n🔨 Live player auctions\n"
            "🏆 Full tournaments with playoffs\n💵 Cash, bets and coin flips</blockquote>"
            "🎯 <b>How it works</b>\n"
            "<blockquote>1️⃣ Add me to a group and send /start\n2️⃣ Bowlers send their delivery (1–6) here in DM\n"
            "3️⃣ Batters play their shot in the group</blockquote>"
            "📖 Send /help for every command.\n<i>Tap below to get started 👇</i>", kb)
        return
    if update.effective_chat.id in games or update.effective_chat.id in tgames:
        await update.message.reply_text(
            "⚠️ A match is already running in this group. Finish it first, "
            "or ask an admin to use /endgame.")
        return
    await say_media(ctx, update.effective_chat.id, "group_welcome", WELCOME,
                    menu_kb(update.effective_user.id))


_WELCOMED: dict = {}  # (chat_id, user_id) -> time, so the join notice and the chat_member update don't both greet


async def _welcome_user(ctx, chat, u):
    if u.is_bot:
        return
    now = time.time()
    if now - _WELCOMED.get((chat.id, u.id), 0) < 30:
        return
    _WELCOMED[(chat.id, u.id)] = now
    if len(_WELCOMED) > 2000:
        for k in [k for k, t in _WELCOMED.items() if now - t > 60]:
            _WELCOMED.pop(k, None)
    group = html.escape(chat.title or "the group")
    who = f"@{html.escape(u.username)}" if u.username else link(u.id, u.full_name)
    kb = Markup([[Btn("💬 Start Bot in DM", url=f"https://t.me/{ctx.bot.username}?start=welcome")]])  # any param except "register" (auction registration) = normal /start
    bonus = "" if welcome_bonus_claimed(u.id) else f"🎁 Welcome Bonus : <b>{WELCOME_BONUS} Cash</b> 💸\n"
    text = (f"👋 {who}, Welcome to <b>{group}</b>.\n\n"
            f"<blockquote>{bonus}"
            "🏏 Play Solo, Team &amp; Tournament matches</blockquote>\n"
            "👇 <b>Click the button below to start me in DM</b>")
    try:
        await say_media(ctx, chat.id, "welcome_member", text, kb)
        logging.getLogger("cricket").info("welcome sent to %s in %s", u.id, chat.id)
    except Exception:
        logging.getLogger("cricket").exception("welcome message failed in chat %s", chat.id)


async def welcome_new_member(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Telegram's 'X joined' service message -> greet each new member (max 5 per message)."""
    msg, chat = update.effective_message, update.effective_chat
    if not msg or not msg.new_chat_members or chat.type == ChatType.PRIVATE:
        return
    logging.getLogger("cricket").info("join notice in %s: %s", chat.id, [u.id for u in msg.new_chat_members])
    for u in [u for u in msg.new_chat_members if not u.is_bot][:5]:
        await _welcome_user(ctx, chat, u)


async def welcome_member_update(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Fallback for groups where Telegram sends no join notice (needs the bot to be an admin)."""
    cm = update.chat_member
    if not cm or update.effective_chat.type == ChatType.PRIVATE:
        return
    was_in = cm.old_chat_member.status in ("member", "administrator", "creator") or (
        cm.old_chat_member.status == "restricted" and getattr(cm.old_chat_member, "is_member", False))
    now_in = cm.new_chat_member.status in ("member", "administrator", "creator") or (
        cm.new_chat_member.status == "restricted" and getattr(cm.new_chat_member, "is_member", False))
    if now_in and not was_in:
        await _welcome_user(ctx, update.effective_chat, cm.new_chat_member.user)


async def menu_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    chat_id, uid = q.message.chat_id, q.from_user.id
    action, _, arg = q.data.partition(":")
    g = games.get(chat_id)

    if action == "other":
        await q.answer()
        await say_media(ctx, chat_id, "group_welcome", WELCOME, menu_kb(uid))
        return
    if action == "help":
        await q.answer()
        await say(ctx, chat_id, HELP_TEXT)
        return
    if action == "auction":
        if auction_mode is None:
            await q.answer("Auction mode is not installed on this bot.", show_alert=True)
        elif games.get(chat_id) or tgames.get(chat_id):
            await q.answer("A cricket match is running here. End it first.", show_alert=True)
        else:
            await auction_mode.open_from_menu(update, ctx)
        return
    if action == "soon":  # modes that are not built yet
        await q.answer(f"{arg.title()} mode is coming soon!", show_alert=True)
        return
    if action == "mc":  # cancel the start menu: starter or a group admin only
        allowed = str(uid) == arg
        if not allowed:
            try:
                allowed = (await ctx.bot.get_chat_member(chat_id, uid)).status in (
                    "administrator", "creator")
            except TelegramError:
                pass
        if not allowed:
            await q.answer("Only the person who started this or an admin can cancel.",
                           show_alert=True)
            return
        await q.answer()
        await edit_any(q.message, "❌ Cancelled.")
        return
    if action == "mode":
        if arg == "team":
            await team_menu(q, ctx)
            return
        if arg == "duo":
            await duo_menu(q, ctx)
            return
        if g or chat_id in tgames:
            await q.answer("A game is already running here.", show_alert=True)
            return
        games[chat_id] = Game(chat_id, uid, q.from_user.full_name,
                              chat_title=q.message.chat.title or "")
        await q.answer()
        await edit_any(q.message, 
            "<b>『 🧍 SOLO MODE 』</b>\n" + LINE + "\nSelect balls per bowler spell 👇",
            reply_markup=SPELL_KB, parse_mode=HTML)
        return

    if not g or g.state != "setup" or uid != g.host_id:
        await q.answer("Only the host can use these buttons.", show_alert=True)
        return
    await q.answer()
    if action == "cancel":
        cleanup(ctx, g)
        await edit_any(q.message, "❌ Match cancelled.")
    elif action == "spell":
        g.spell = int(arg)
        await edit_any(q.message, 
            f"👑 <b>HOST:</b> {link(g.host_id, g.host_name)}\n" + LINE +
            "\nSelect gameplay mode 👇", reply_markup=MODE_KB, parse_mode=HTML)
    elif action == "back":
        await edit_any(q.message, 
            "<b>『 🧍 SOLO MODE 』</b>\n" + LINE + "\nSelect balls per bowler spell 👇",
            reply_markup=SPELL_KB, parse_mode=HTML)
    elif action == "gm":
        g.spam_free = arg == "spam"
        await open_lobby(ctx, g, q.message)


async def noop_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await update.callback_query.answer()  # intentionally does nothing


async def again_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    chat_id = q.message.chat_id
    if chat_id in games or chat_id in tgames:
        await q.answer("A game is already running here.", show_alert=True)
        return
    _, spell, spam = q.data.split(":")
    g = Game(chat_id, q.from_user.id, q.from_user.full_name,
             spell=int(spell), spam_free=spam == "1",
             chat_title=q.message.chat.title or "")
    games[chat_id] = g
    await q.answer()
    await open_lobby(ctx, g)


# ---------- lobby ----------
def solo_lobby_text(g: Game) -> str:
    mode = "🛡 Spam-Free" if g.spam_free else "⚔️ Normal"
    names = "\n".join(f"{i}. {nm(p)}" for i, p in enumerate(g.players.values(), 1)) or "<i>No players yet</i>"
    return (f"⚡ <b>SOLO LOBBY OPEN</b>\n"
            f"👑 Host: {link(g.host_id, g.host_name)}\n"
            f"🎯 Spell: {g.spell} balls | {mode}\n\n"
            f"👥 <b>Players {len(g.players)}/{MAX_PLAYERS}</b>\n<blockquote>{names}</blockquote>\n"
            f"⏳ Auto-locks {LOBBY_SECONDS}s after opening (min {MIN_PLAYERS} players)")


def solo_lobby_kb():
    return Markup([[Btn("🏏 Join Solo", callback_data="lob:join")],
                   [Btn("🚀 Force Start", callback_data="lob:start"),
                    Btn("❌ Cancel", callback_data="lob:cancel")]])


async def update_solo_lobby(ctx, g: Game):
    """Re-write the lobby message with everyone who has joined."""
    m = g.__dict__.get("lobby_msg")
    if not m:
        return
    mid, has_caption = m
    try:
        if has_caption:
            await ctx.bot.edit_message_caption(chat_id=g.chat_id, message_id=mid, caption=solo_lobby_text(g),
                                               parse_mode=HTML, reply_markup=solo_lobby_kb())
        else:
            await ctx.bot.edit_message_text(solo_lobby_text(g), chat_id=g.chat_id, message_id=mid,
                                            parse_mode=HTML, reply_markup=solo_lobby_kb())
    except TelegramError:
        logging.getLogger("cricket").warning("could not update the solo lobby in %s", g.chat_id)


async def close_lobby_buttons(ctx, g: Game):
    m = g.__dict__.pop("lobby_msg", None)
    if m:
        try:
            await ctx.bot.edit_message_reply_markup(chat_id=g.chat_id, message_id=m[0], reply_markup=None)
        except TelegramError:
            pass


async def open_lobby(ctx, g: Game, msg=None):
    g.state = "lobby"
    text = solo_lobby_text(g)
    if msg and not MEDIA.get("lobby"):
        await edit_any(msg, text, reply_markup=solo_lobby_kb(), parse_mode=HTML)
        sent = msg
    else:
        if msg:
            try:
                await msg.delete()
            except Exception:
                pass
        sent = await say_media(ctx, g.chat_id, "lobby", text, solo_lobby_kb())
    if sent is not None:
        g.__dict__["lobby_msg"] = (sent.message_id, bool(sent.photo or sent.video or sent.animation))
    ctx.job_queue.run_once(lobby_warn, LOBBY_SECONDS - 30, data=g.chat_id,
                           name=f"warn:{g.chat_id}")
    ctx.job_queue.run_once(lobby_lock, LOBBY_SECONDS, data=g.chat_id,
                           name=f"lobby:{g.chat_id}")


async def lobby_warn(ctx):
    g = games.get(ctx.job.data)
    if g and g.state == "lobby":
        await say_tmp(ctx, g.chat_id, "⏳ <b>30 SECONDS REMAINING!</b> Join now: /joingame", tag="lobbywarn")


async def lobby_lock(ctx):
    g = games.get(ctx.job.data)
    if not g or g.state != "lobby":
        return
    if len(g.players) < MIN_PLAYERS:
        await close_lobby_buttons(ctx, g)
        cleanup(ctx, g)
        await say(ctx, g.chat_id, "❌ Not enough players. Lobby closed.")
        return
    await start_game(ctx, g)


async def joingame(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    chat, user = update.effective_chat, update.effective_user
    g = games.get(chat.id)
    if not g or g.state != "lobby":
        await update.message.reply_text("No open lobby. Use /start to create one.")
        return
    if g.duel:
        await update.message.reply_text("⚔️ This is a 1v1 challenge. Tap its Accept button to play.")
        return
    if user.id in g.players:
        await update.message.reply_text("You're already in the lobby.")
        return
    if len(g.players) >= MAX_PLAYERS:
        await update.message.reply_text("Lobby is full.")
        return
    dm_ok = True
    try:  # can the bot DM this player yet?
        await ctx.bot.send_message(
            user.id, "✅ You're in the Solo lobby. I'll DM you when it's your turn to bowl.")
    except Forbidden:
        dm_ok = False
    if games.get(chat.id) is not g or g.state != "lobby":
        return
    g.players[user.id] = Player(user.id, user.full_name, dm_ok=dm_ok)
    ug_add(user.id, chat.id)
    await update_solo_lobby(ctx, g)
    text = f"✅ {link(user.id, user.full_name)} joined! [{len(g.players)}/{MAX_PLAYERS}]"
    kb = None
    if not dm_ok:
        text += ("\n⚠️ Tap the button and press <b>Start</b> so I can DM you "
                 "when it's your turn to bowl.")
        kb = Markup([[Btn("💬 Start Bot in DM",
                          url=f"https://t.me/{ctx.bot.username}?start=welcome")]])
    await update.message.reply_text(text, reply_markup=kb, parse_mode=HTML)


async def solo_lobby_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """The Join Solo / Force Start / Cancel buttons under the solo lobby."""
    q = update.callback_query
    chat_id, user = q.message.chat.id, q.from_user
    action = q.data.split(":")[1]
    g = games.get(chat_id)
    if not g or g.duel or g.state != "lobby":
        return await q.answer("This lobby is no longer open.", show_alert=True)
    if action == "join":
        if user.id in g.players:
            return await q.answer("You're already in the lobby.")
        if len(g.players) >= MAX_PLAYERS:
            return await q.answer("Lobby is full.", show_alert=True)
        dm_ok = True
        try:
            await ctx.bot.send_message(
                user.id, "✅ You're in the Solo lobby. I'll DM you when it's your turn to bowl.")
        except Forbidden:
            dm_ok = False
        if games.get(chat_id) is not g or g.state != "lobby" or user.id in g.players:
            return await q.answer()
        g.players[user.id] = Player(user.id, user.full_name, dm_ok=dm_ok)
        ug_add(user.id, chat_id)
        if dm_ok:
            await q.answer("✅ You joined!")
        else:  # opens the bot's DM so they can press Start
            await q.answer(url=f"https://t.me/{ctx.bot.username}?start=welcome")
            await say(ctx, chat_id, f"⚠️ {link(user.id, user.full_name)}, press <b>Start</b> in my DM "
                                    "so you can bowl.", _start_dm_kb(ctx))
        return await update_solo_lobby(ctx, g)
    if action == "start":
        if not await is_admin(ctx, g, user.id):
            return await q.answer("Only the host or an admin can force start.", show_alert=True)
        if len(g.players) < MIN_PLAYERS:
            return await q.answer(f"Need at least {MIN_PLAYERS} players.", show_alert=True)
        if games.get(chat_id) is not g or g.state != "lobby":
            return await q.answer()
        g.state = "starting"  # a second tap can't start it twice
        await q.answer("🚀 Starting...")
        await close_lobby_buttons(ctx, g)
        return await start_game(ctx, g)
    if user.id != g.host_id and not await is_admin(ctx, g, user.id):
        return await q.answer("Only the host or an admin can cancel.", show_alert=True)
    if games.get(chat_id) is not g or g.state != "lobby":
        return await q.answer()
    g.state = "closed"
    await q.answer()
    await close_lobby_buttons(ctx, g)
    cleanup(ctx, g)
    await say(ctx, chat_id, f"❌ <b>Solo lobby cancelled</b> by {link(user.id, user.full_name)}.")


async def forcestart(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if update.effective_chat.id in tgames:
        await team_forcestart(update, ctx, tgames[update.effective_chat.id])
        return
    g = games.get(update.effective_chat.id)
    if not g or g.state != "lobby":
        return
    if not await is_admin(ctx, g, update.effective_user.id):
        await update.message.reply_text("Only the host can force start.")
        return
    if len(g.players) < MIN_PLAYERS:
        await update.message.reply_text(f"Need at least {MIN_PLAYERS} players.")
        return
    await start_game(ctx, g)


def _current_match(chat_id: int):
    return tgames.get(chat_id) or games.get(chat_id)


def _may_end(update: Update, m) -> bool:
    """Only the match host, the bot owner or a sudo user."""
    return update.effective_user.id == m.host_id or owner_ok(update, perm="matches") or tour_host_ok(m, update.effective_user.id)


async def endgame(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/endgame - asks for confirmation, then ends the running solo / team / 1v1 match.
    Only the match host, the bot owner or a sudo user can use it."""
    m = _current_match(update.effective_chat.id)
    if not m:
        a = auction_mode.active_auction(update.effective_chat.id) if auction_mode else None
        if not a:
            await update.message.reply_text("ℹ️ No match is running in this group.")
            return
        if not (update.effective_user.id == a.host or owner_ok(update, perm="matches")):
            await update.message.reply_text("🚫 Only the auctioneer, the bot owner or a sudo user can clear this auction.")
            return
        cid = update.effective_chat.id
        for n in ("lot", "next", "reg"):
            cancel_jobs(ctx, f"{n}-{cid}")
        auction_mode.AUCTIONS.pop(cid, None)
        await update.message.reply_text("🛑 <b>Auction cleared.</b> You can start a match now.", parse_mode=HTML)
        return
    if not _may_end(update, m):
        await update.message.reply_text("🚫 Only the match host, the bot owner or a sudo user can end this match.")
        return
    await update.message.reply_text(
        "<b>『 🛑 END THE MATCH? 』</b>\n" + LINE + "\n"
        "Press <b>Continue</b> to end the match for everyone, or <b>Cancel</b> to keep playing.",
        reply_markup=Markup([[Btn("✅ Continue", callback_data=f"eg:yes:{id(m)}"),
                              Btn("✖️ Cancel", callback_data=f"eg:no:{id(m)}")]]),
        parse_mode=HTML)


async def endgame_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    _, ans, mid = q.data.split(":")
    m = _current_match(q.message.chat_id)
    if not m or id(m) != int(mid):
        await q.answer("This match is already over.", show_alert=True)
        await edit_any(q.message, "ℹ️ That match has already ended.")
        return
    if not _may_end(update, m):
        await q.answer("Only the match host, the bot owner or a sudo user can do this.", show_alert=True)
        return
    await q.answer()
    if ans == "no":
        await edit_any(q.message, "▶️ <b>Cancelled.</b> The match goes on!")
        return
    if isinstance(m, TeamGame):
        await unpin_reg(ctx, m)
        cleanup_team(ctx, m)
    else:
        if m.duel and m.state == "lobby" and m.duel_msg:
            try:
                await edit_any(m.duel_msg, "🛑 <b>1v1 challenge cancelled.</b>")
            except Exception:
                pass
        cleanup(ctx, m)
    await edit_any(q.message, f"🛑 <b>Match ended</b> by {html.escape(q.from_user.full_name)}.")


# ---------- match flow ----------
async def send_solo_arena(ctx, g: Game, text: str):
    """Post the Solo Arena message with a generated player-list image:
    more than 5 players -> 10-slot image, 5 or fewer -> 5-slot image.
    Falls back to the old saved-media post if the image can't be made or sent."""
    try:
        names = [g.players[u].name for u in g.order]
        async with Generating(ctx, g.chat_id, "🎮 <b>Generating Solo Arena...</b>"):
            buf = await asyncio.to_thread(make_solo_arena_image, names) if make_solo_arena_image else None  # Pillow work off the event loop
        if buf is not None:
            return await _retry(ctx.bot.send_photo, g.chat_id, buf, caption=text, parse_mode=HTML)
    except Exception:
        logging.getLogger("cricket").exception("solo arena image failed")
    return await say_media(ctx, g.chat_id, "solo_arena", text)


async def start_game(ctx, g: Game):
    await close_lobby_buttons(ctx, g)
    await sweep(ctx, g.chat_id)
    cancel_jobs(ctx, f"lobby:{g.chat_id}")
    cancel_jobs(ctx, f"warn:{g.chat_id}")
    gone = [p for p in g.players.values() if not p.dm_ok]
    for p in gone:  # bowlers must be reachable in DM
        del g.players[p.uid]
        ug_drop(p.uid, g.chat_id)
    if gone:
        await say(ctx, g.chat_id, "⚠️ Removed (didn't start the bot in DM): "
                  + ", ".join(nm(p) for p in gone))
    if len(g.players) < MIN_PLAYERS:
        cleanup(ctx, g)
        await say(ctx, g.chat_id, "❌ Not enough players. Lobby closed.")
        return
    g.order = list(g.players)
    random.shuffle(g.order)  # random batting order -> random first batter
    g.bat_idx, g.bowl_ptr = 0, 0
    pick_bowler(g)           # random-order neighbour becomes first bowler
    order = "\n".join(f"  {i}. {nm(g.players[u])}" for i, u in enumerate(g.order, 1))
    arena_text = (f"<b>『 🏟 SOLO ARENA: LIVE 』</b>\n{LINE}\n📋 <b>Order:</b>\n{order}\n\n"
                  f"🏏 Striker: {nm(striker(g))}\n🎯 Bowler: {nm(g.players[g.bowler_id])}")
    await send_solo_arena(ctx, g, arena_text)
    await solo_new_batter(ctx, g)  # opening batter
    await call_bowl(ctx, g)


def ball_label(g: Game) -> str:
    return f"Ball {striker(g).balls + 1}" if g.duel else f"Bowl {g.spell_balls + 1}/{g.spell}"


REPEAT_MSG = ("🚫 You can't bowl the same delivery more than twice in a row. "
              "Send a different number (1–6).")


def repeat_blocked(g, uid: int, val: int) -> bool:
    """Spam-Free (and 1v1): the same bowler may not bowl the same number 3 times in a row."""
    if not g.spam_free:
        return False
    last = g.bowl_hist[-2:]
    return len(last) == 2 and all(u == uid and v == val for u, v in last)


async def call_bowl(ctx, g: Game):
    # A passed target always ends a 1v1 / vsbot match, even if posting the last ball failed
    if g.duel and g.bat_idx == 1 and striker(g).runs > g.players[g.order[0]].runs:
        await finish_duel(ctx, g)
        return
    await sweep(ctx, g.chat_id)
    if not g.duel and g.spell_balls >= g.spell:
        # Safety net: the spell is over but the bowler was never changed (e.g. _resolve failed half-way
        # on a Telegram error and resolve() jumped straight here). Rotate now so one bowler can't keep going.
        pick_bowler(g)
        try:
            await say(ctx, g.chat_id, f"🔔 <b>OVER COMPLETE</b>\n⚾ Next bowler: {nm(g.players[g.bowler_id])}")
        except Exception:
            pass
    g.state, g.bowl_value = "await_bowl", None
    bowler = g.players[g.bowler_id]
    dm_url = f"https://t.me/{ctx.bot.username}"  # no start param: just opens the DM
    try:
        ai_bowls = g.ai and bowler.uid == g.ai_uid
        # New Bowler card: every over in 1v1 / vsbot, every new spell in solo
        spell_key = (bowler.uid, bowler.balls_bowled // 6 if g.duel
                     else bowler.balls_bowled - g.spell_balls)
        if g.__dict__.get("announced_bowler") != spell_key:
            g.__dict__["announced_bowler"] = spell_key
            over = str(bowler.balls_bowled // 6 + 1) if g.duel else ""
            m = await say_media_tmp(
                ctx, g.chat_id, "new_bowler",
                new_bowler_text(bowler.uid, bowler.name, over, call="bowling now..." if ai_bowls
                                else "you're up! Check your DM to bowl."),
                None if ai_bowls else new_bowler_kb(ctx), tag="bowl")
            if m is not None:
                CALL_MSG[g.chat_id] = m.message_id
        else:
            await say_media_tmp(ctx, g.chat_id, "bowling_call",
                      f"🔥 <b>𝗧𝗛𝗘 𝗥𝗨𝗡-𝗨𝗣</b>\n"
                      f"<blockquote>⚾ {nm(bowler)} is bowling to {nm(striker(g))}</blockquote>\n"
                      + ("🤖 <i>Running in to bowl...</i>" if ai_bowls else f"📩 {nm(bowler)}, check your DM to bowl"),
                      None if ai_bowls else Markup([[Btn("🎯 Deliver Bowl", url=dm_url)]]),
                      tag="bowl")
    except Exception:  # e.g. a flood limit: still start the timer below so the match can't freeze
        logging.getLogger("cricket").exception("could not post the bowling call in %s", g.chat_id)
    try:
        if g.ai and bowler.uid == g.ai_uid:
            raise Forbidden("the AI bowler needs no DM")
        bat = striker(g)
        where = f"🏟 <b>{html.escape(g.chat_title)}</b>\n" if g.chat_title else ""
        await ctx.bot.send_message(
            bowler.uid,
            f"📊 <b>LIVE MATCH</b>\n{where}\n"
            f"🏏 <b>Batter:</b> {nm(bat)} ({bat.runs} off {bat.balls})\n"
            f"💥 <b>Form:</b> {' '.join(g.form[-6:]) or 'None'}\n"
            + (f"🥎 <b>Ball:</b> {bat.balls + 1}\n" if g.duel else
               f"🥎 <b>Over:</b> {g.spell_balls}/{g.spell} balls.\n") +
            f"🔻 <b>Your turn:</b> tap a number below or type it (1–6) to bowl.",
            parse_mode=HTML, reply_markup=bowl_kb(g.chat_id, 6))
    except TelegramError:  # Forbidden, flood, network...: never skip the timer / AI move below
        pass
    schedule_move(ctx, g)
    if g.ai and bowler.uid == g.ai_uid:
        ctx.application.create_task(ai_bowl(ctx, g))


async def log_delivery(ctx, g, user, val):
    """Silently copy a bowler's delivery to the private log channel.
    Runs in the background, never replies in any chat and never raises, so players can't notice it."""
    try:
        if not LOG_CHANNEL_ID or not LOG_ON:
            return
        kind = "🏆 Tournament" if getattr(g, "tour", None) else ("⚔️ 1v1" if getattr(g, "duel", False) else "🏏 Match")
        where = html.escape(getattr(g, "chat_title", "") or str(g.chat_id))
        text = (f"🥎 <b>{kind}</b> · {where}\n"
                f"🎯 Bowler: {link(user.id, user.full_name)} (<code>{user.id}</code>) → <b>{val}</b>")
        try:
            bat = g.players.get(g.striker) if isinstance(g, TeamGame) else striker(g)
            if bat:
                text += f"\n🏏 Batter: {nm(bat)}"
        except Exception:
            pass
        await ctx.bot.send_message(LOG_CHANNEL_ID, text, parse_mode=HTML)
    except Exception:
        pass


async def _log_toggle(update: Update, ctx: ContextTypes.DEFAULT_TYPE, on: bool):
    """/startlog and /stoplog: owners only. Anyone else gets no reply at all, and in a group the
    command message is removed and the confirmation goes to the owner's DM only."""
    global LOG_ON
    user, msg = update.effective_user, update.effective_message
    if not user or user.id not in OWNER_IDS:
        return
    LOG_ON = on
    try:
        with open(_LOG_STATE_FILE, "w", encoding="utf-8") as f:
            json.dump({"on": on}, f)
    except Exception:
        pass
    if update.effective_chat.type != ChatType.PRIVATE:
        try:
            await msg.delete()
        except Exception:
            pass
    try:
        await ctx.bot.send_message(user.id, "✅ Delivery log started." if on else "⏸ Delivery log stopped.")
    except Exception:
        pass


async def startlog_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await _log_toggle(update, ctx, True)


async def stoplog_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await _log_toggle(update, ctx, False)


def _pending_bowls(uid: int) -> list:
    """Every match (in any group) waiting for this player's delivery right now."""
    out = []
    for cid in ug_chats(uid):
        tg = tgames.get(cid)
        if tg and tg.state == "await_bowl" and tg.bowler == uid:
            out.append(tg)
            continue
        g = games.get(cid)
        if g and g.state == "await_bowl" and g.bowler_id == uid:
            out.append(g)
    return out


def _group_name(g) -> str:
    return (getattr(g, "chat_title", "") or str(g.chat_id))[:30]


async def _deliver(ctx, g, user, msg, val: int):
    """Lock one delivery. Team state is advanced even if the confirmation DM fails."""
    uid = user.id
    is_team = isinstance(g, TeamGame)
    expected = "await_bowl"
    if is_team and g.state != expected:
        return  # duplicate/stale DM: do not apply a second delivery
    if is_team and is_paused(g):
        await msg.reply_text(PAUSE_MSG)
        return
    if is_team and g.test and g.striker is not None and not test_power_ball(g.players[g.striker]) and val > 3:
        # Test mode: the batter may only play 0-3 on a normal ball, so the bowler bowls 1-3 (timer keeps running)
        await msg.reply_text("🚫 Test mode: bowl 1–3 on this ball. 1–6 is only allowed on the 🔥 power ball.")
        return
    if repeat_blocked(g, uid, val):  # timer keeps running; they must pick another number
        await msg.reply_text(REPEAT_MSG)
        return

    # Claim the turn before awaiting Telegram. This prevents duplicate DMs racing each other.
    if is_team:
        g.state = "busy"
        g.__dict__["busy_since"] = time.time()
        g.__dict__["busy_phase"] = "delivery"
    g.bowl_value = val
    g.bowl_hist.append((uid, val))
    ctx.application.create_task(log_delivery(ctx, g, user, val))
    cancel_jobs(ctx, f"{'tmove' if is_team else 'move'}:{g.chat_id}")

    locked_msg = None
    FACE_MSG.pop(g.chat_id, None)  # so the button never jumps to an old ball
    try:
        locked_msg = await msg.reply_text(f"✅ Delivery locked: {g.bowl_value}")
    except Exception:
        logging.getLogger("cricket").exception(
            "Delivery confirmation failed (chat=%s, bowler=%s)", g.chat_id, uid)
    finally:
        # Never leave a team match waiting between delivery and batter prompt.
        if is_team:
            try:
                await call_tbat(ctx, g)
            except Exception:
                logging.getLogger("cricket").exception(
                    "Could not send batter prompt after delivery (chat=%s)", g.chat_id)
                if g.state == "busy":
                    g.state = "await_bat"
                try:
                    t_schedule(ctx, g)
                except Exception:
                    logging.getLogger("cricket").exception(
                        "Could not schedule batter timeout (chat=%s)", g.chat_id)
        else:
            await call_bat(ctx, g)
        # the FACE THE BALL post now exists: put the "Return to GC" button on the DM, jumping to it
        if locked_msg is not None:
            try:
                mk = await gc_markup(ctx, g.chat_id, FACE_MSG)
                if mk:
                    await locked_msg.edit_reply_markup(reply_markup=mk)
            except Exception:
                logging.getLogger("cricket").exception("could not add Return to GC button (chat=%s)", g.chat_id)


def bowl_kb(chat_id, hi: int = 6):
    """Blue 1-6 buttons for the bowler's DM; same handler as typing the number."""
    btns = [_lb_btn(str(n), f"dmb:{chat_id}:{n}", "primary") for n in range(1, hi + 1)]
    return Markup([btns[i:i + 3] for i in range(0, len(btns), 3)])


async def dm_delivery(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    user, msg = update.effective_user, update.message
    pending = _pending_bowls(user.id)
    if not pending:
        await msg.reply_text("It's not your turn to bowl right now.")
        return
    val = int(msg.text)
    if len(pending) == 1:
        await _deliver(ctx, pending[0], user, msg, val)
        return
    # bowling in several groups at once: ask which group this number is for
    kb = Markup([[Btn(f"🏟 {_group_name(g)}", callback_data=f"dmb:{g.chat_id}:{val}")]
                 for g in pending])
    await msg.reply_text(f"🎯 You're bowling in {len(pending)} groups. "
                         f"Which one is <b>{val}</b> for?", reply_markup=kb, parse_mode=HTML)


async def dm_pick_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    _, cid_s, val_s = q.data.split(":")
    cid, val = int(cid_s), int(val_s)
    user = q.from_user
    g = next((x for x in _pending_bowls(user.id) if x.chat_id == cid), None)
    if not g:
        await q.answer("That match isn't waiting for your delivery any more.", show_alert=True)
        await edit_any(q.message, "ℹ️ That delivery is no longer needed.")
        return
    await q.answer()
    await edit_any(q.message, f"🎯 Sending <b>{val}</b> to <b>{html.escape(_group_name(g))}</b>…")
    await _deliver(ctx, g, user, q.message, val)


HATTRICK_WARN = ("🎩 <b>HAT-TRICK BALL!</b> The bowler is on two wickets in two balls.\n"
                 "⚠️ A wicket now means a hat-trick. Play your shot carefully (1–6 only, no 0)!\n")


def hattrick_ball(g, bowler_id) -> bool:
    """True when the next wicket would be the bowler's third in a row (a hat-trick ball)."""
    p = g.players.get(bowler_id)
    return bool(p and p.wkt_streak == 2)


def spell_line(ball: int, total: int) -> str:
    """'Spell Ball 3/6' with a small tracker (long spells show the numbers only)."""
    dots = "  " + "●" * ball + "○" * (total - ball) if 0 < ball <= total <= 12 else ""
    return f"<blockquote>Spell Ball  <b>{ball}/{total}</b>{dots}</blockquote>"


async def call_bat(ctx, g: Game):
    await sweep(ctx, g.chat_id)  # the bowling call is no longer needed
    g.state = "await_bat"
    bt = striker(g)
    warn = HATTRICK_WARN if hattrick_ball(g, g.bowler_id) else ""
    try:
        await say_media_tmp(ctx, g.chat_id, "face_ball",
                  f"🚨 <b>𝗕𝗔𝗟𝗟 𝗗𝗘𝗟𝗜𝗩𝗘𝗥𝗘𝗗!</b>\n{warn}"
                  f"{spell_line((g.players[g.bowler_id].balls_bowled % 6 if g.duel else g.spell_balls) + 1, 6 if g.duel else g.spell)}\n"
                  f"🏏 Batter {nm(bt)}, send your shot here! <b>[1-6]</b>", tag="bat")
    except Exception:
        logging.getLogger("cricket").exception("could not post FACE THE BALL in %s", g.chat_id)
    schedule_move(ctx, g)
    if g.ai and bt.uid == g.ai_uid:
        ctx.application.create_task(ai_bat(ctx, g))


def parse_shot(text) -> Optional[int]:
    """A batter's shot from a message: a single digit 0-6, or None if it isn't one.
    Superscript/subscript/full-width digits (², ⁵, ₄) count as that digit; padded numbers like 0000005 do not."""
    t = unicodedata.normalize("NFKC", text or "").strip()
    return int(t) if t in ("0", "1", "2", "3", "4", "5", "6") else None


class ShotFilter(filters.MessageFilter):
    """Matches a text message that parse_shot() reads as a number from 0 to 6."""
    def filter(self, message) -> bool:
        return parse_shot(message.text) is not None


async def group_shot(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if update.effective_chat.id in tgames:
        await team_shot(update, ctx)
        return
    g = games.get(update.effective_chat.id)
    if not g or g.state not in ("await_bowl", "await_bat"):
        return
    uid = update.effective_user.id
    if g.state == "await_bat" and uid == g.order[g.bat_idx]:
        shot = parse_shot(update.message.text)
        if shot is None:
            return
        if shot == 0:  # solo batters play 1-6 only; the timer keeps running
            await update.message.reply_text("Bat from 1-6")
            return
        await resolve(ctx, g, shot)
    elif g.spam_free:  # keep the chat clean
        try:
            await update.message.delete()
        except Exception:
            pass


def schedule_move(ctx, g: Game):
    """Start the countdown for the current bowler/batter."""
    g.ball_no += 1
    name = f"move:{g.chat_id}"
    cancel_jobs(ctx, name)
    for left in WARN_AT + [0]:
        ctx.job_queue.run_once(move_tick, MOVE_TIMEOUT - left,
                               data=(g.chat_id, g.ball_no, left), name=name)


async def move_tick(ctx):
    chat_id, ball_no, left = ctx.job.data
    g = games.get(chat_id)
    if not g or g.ball_no != ball_no or g.state not in ("await_bowl", "await_bat"):
        return
    bowling = g.state == "await_bowl"
    p = g.players[g.bowler_id] if bowling else striker(g)
    if left:
        text = f"⏰ {nm(p)}, only <b>{left}s</b> left to {'bowl' if bowling else 'play your shot'}!"
        await say(ctx, chat_id, text)
        if bowling:
            try:
                await ctx.bot.send_message(p.uid, text, parse_mode=HTML)
            except Forbidden:
                pass
        return
    await timeout_player(ctx, g, p, bowling)


async def timeout_player(ctx, g: Game, p: Player, bowling: bool):
    """Remove an AFK bowler/batter from the match and carry on."""
    if g.ai and p.uid == g.ai_uid:  # the bot is never AFK: if its move got lost, play it again
        logging.getLogger("cricket").warning("AI move was lost in %s - replaying it", g.chat_id)
        schedule_move(ctx, g)
        ctx.application.create_task(ai_bowl(ctx, g) if bowling else ai_bat(ctx, g))
        return
    g.state = "busy"
    await sweep(ctx, g.chat_id)
    cancel_jobs(ctx, f"move:{g.chat_id}")
    if g.duel:  # in a 1v1 an AFK player forfeits
        await say(ctx, g.chat_id, f"⛔ {nm(p)} timed out. The 1v1 is forfeited!")
        await finish_duel(ctx, g, forfeit_uid=p.uid)
        return
    await say(ctx, g.chat_id,
              f"⛔ <b>TIMED OUT</b>\n{quote_block(random.choice(REMOVED_QUOTES))}"
              f"{nm(p)} was <b>removed</b> from the match.")
    i = g.order.index(p.uid)
    g.order.pop(i)
    g.removed.add(p.uid)
    ug_drop(p.uid, g.chat_id)
    if i < g.bat_idx:
        g.bat_idx -= 1
    if i < g.bowl_ptr:
        g.bowl_ptr -= 1
    if len(g.order) < 2:
        await finish(ctx, g)
        return
    if bowling:  # the next player in line takes over the over
        g.bowl_ptr = (i - 1) % len(g.order)
        pick_bowler(g)
    else:        # same index now points at the next batter
        g.form = []
        if g.bat_idx >= len(g.order):
            await finish(ctx, g)
            return
        if g.bowler_id == g.order[g.bat_idx]:
            pick_bowler(g)
        await solo_new_batter(ctx, g)
    await call_bowl(ctx, g)


async def resolve(ctx, g: Game, shot: int):
    """Plays one ball. If anything inside fails (a media send, a flood limit...), the match carries on
    with the next ball instead of freezing in 'busy' with no timer running."""
    try:
        await _resolve(ctx, g, shot)
    except Exception:
        logging.getLogger("cricket").exception("resolve failed in chat %s", g.chat_id)
        if games.get(g.chat_id) is g and g.state == "busy":
            try:
                await call_bowl(ctx, g)
            except Exception:
                logging.getLogger("cricket").exception("could not recover chat %s", g.chat_id)


async def _resolve(ctx, g: Game, shot: int):
    g.state = "busy"
    await sweep(ctx, g.chat_id)  # drop the "face the ball" prompt before the result
    cancel_jobs(ctx, f"move:{g.chat_id}")
    bat, bowl = striker(g), g.players[g.bowler_id]
    bat.balls += 1
    bowl.balls_bowled += 1
    g.spell_balls += 1
    ovs = f"{bowl.balls_bowled // 6}.{bowl.balls_bowled % 6}"

    if shot == g.bowl_value:
        bowl.wickets += 1
        bowl.wkt_streak += 1
        bat.ducks += bat.runs == 0
        g.form.append("W")
        if bat.runs == 0:
            kind, wq = ("GOLDEN DUCK", rq(GOLDEN_QUOTES)) if bat.balls == 1 else ("DUCK", rq(DUCK_QUOTES))
        else:
            kind, wq = "BOWLED", rq(BOWLED_QUOTES)
        _log(g, ovs, "W", bat, bowl, kind)
        figs = f"🎯 {nm(bowl)}  <b>{bowl.wickets}/{bowl.runs_conceded}</b>"
        text = out_text("☝️ <b>𝗢𝗨𝗧!</b>", wq, f"🏏 {nm(bat)}  <b>{bat.runs}</b> ({bat.balls}b)\n{figs}")
        if bat.runs == 0:  # ducks get a short post
            text = out_text(f"🦆 <b>{kind}!</b>", rq(DUCK_SHORT), f"🏏 {nm(bat)}  <b>0</b> ({bat.balls}b)\n{figs}")
        await say_media(ctx, g.chat_id, "duck" if bat.runs == 0 else "wicket", text)
        if bowl.wkt_streak == 3:
            bowl.hattricks += 1
            await say_media(ctx, g.chat_id, "hattrick",
                            f"🎩 <b>𝗛𝗔𝗧-𝗧𝗥𝗜𝗖𝗞</b>\n{quote_block(random.choice(HATTRICK_QUOTES))}{nm(bowl)} takes three in three balls!")
        g.bat_idx += 1
        g.form = []
        if g.bat_idx >= len(g.order):
            await finish(ctx, g)
            return
        if g.bowler_id == g.order[g.bat_idx]:
            pick_bowler(g)
        await solo_new_batter(ctx, g)
        if g.duel:
            await say(ctx, g.chat_id, f"🎯 {nm(striker(g))} needs <b>{g.players[g.order[0]].runs + 1}</b> to win!")
    else:
        before = bat.runs
        bowl.wkt_streak = 0
        bat.runs += shot
        bowl.runs_conceded += shot
        bat.fours += shot == 4
        bat.sixes += shot == 6
        g.form.append(str(shot))
        said = random.choice(RUN_QUOTES[shot])
        _log(g, ovs, shot, bat, bowl, said)
        await say_media(ctx, g.chat_id, f"run_{shot}",
                        shot_text(shot, said, bat, bat.runs, bat.balls, bowl))
        bat.fifties += before < 50 <= bat.runs
        bat.hundreds += before < 100 <= bat.runs
        await celebrate(ctx, g, bat, before)

    if g.duel and g.bat_idx == 1 and bat.runs > g.players[g.order[0]].runs:
        await finish_duel(ctx, g)  # the chaser has passed the target
        return
    # 1v1 over limit: the innings ends once the batter has faced all the balls (and was not just out)
    if g.duel and g.duel_overs and striker_is(g, bat) and bat.balls >= g.duel_overs * 6:
        await say(ctx, g.chat_id, f"🔔 <b>INNINGS OVER</b>\n<blockquote>{nm(bat)} · <b>{bat.runs}</b> "
                                  f"({bat.balls}b) · {g.duel_overs} overs done</blockquote>")
        g.bat_idx += 1
        g.form = []
        if g.bat_idx >= len(g.order):
            await finish(ctx, g)
            return
        if g.bowler_id == g.order[g.bat_idx]:
            pick_bowler(g)
        await solo_new_batter(ctx, g)
        await say(ctx, g.chat_id, f"🎯 {nm(striker(g))} needs <b>{g.players[g.order[0]].runs + 1}</b> to win!")
    if g.spell_balls >= g.spell:
        pick_bowler(g)
        await say(ctx, g.chat_id, f"🔔 <b>OVER COMPLETE</b>\n{quote_block(random.choice(NEXT_BOWLER_QUOTES))}"
                                  f"⚾ Next bowler: {nm(g.players[g.bowler_id])}")
    await call_bowl(ctx, g)


def striker_is(g, p) -> bool:
    return g.bat_idx < len(g.order) and g.order[g.bat_idx] == p.uid


def solo_table_html(ps, removed, potm, orange, purple, reward_txt) -> str:
    """Final standings of a solo match as a real table: most runs first, then most wickets."""
    order = sorted(ps, key=lambda p: (p.uid in removed, -p.runs, -p.wickets, p.balls))
    rows = ""
    for i, p in enumerate(order, 1):
        sr = p.runs * 100 / p.balls if p.balls else 0
        place = "⛔" if p.uid in removed else {1: "🥇", 2: "🥈", 3: "🥉"}.get(i, str(i))
        rows += (f"<tr><td>{place}</td><td>{html.escape(_short(p.name))}</td><td><b>{p.runs}</b></td>"
                 f"<td>{p.balls}</td><td>{sr:.0f}</td><td>{p.fours}/{p.sixes}</td><td>{p.wickets}</td></tr>")
    top = order[0]
    rewards = reward_txt.strip().replace("\n", "<br>")
    return ("<h3>🏁 Solo Final Standings</h3>"
            "<table bordered striped><tr><th>#</th><th>Player</th><th>R</th><th>B</th><th>SR</th>"
            f"<th>4s/6s</th><th>W</th></tr>{rows}</table>"
            f"<p>🏆 <b>Winner:</b> {nm(top)} with <b>{top.runs}</b> runs!</p>"
            f"<blockquote>🟠 Orange Cap: {nm(orange)} ({orange.runs})<br>"
            f"🟣 Purple Cap: {nm(purple)} ({purple.wickets} wkts)<br>"
            f"⭐ Player of the Match: {nm(potm)}</blockquote>"
            f"<blockquote>🎁 <b>Rewards</b><br>{rewards}</blockquote>")


async def finish(ctx, g: Game):
    if g.duel:
        await finish_duel(ctx, g)
        return
    ps = list(g.players.values())
    active = [p for p in ps if p.uid not in g.removed] or ps
    total_runs = sum(p.runs for p in ps)
    total_balls = sum(p.balls for p in ps)
    total_wkts = sum(p.wickets for p in ps)
    removed = [html.escape(_short(p.name)) for p in ps if p.uid in g.removed]
    orange = max(active, key=lambda p: p.runs)
    purple = max(active, key=lambda p: p.wickets)
    potm = max(active, key=lambda p: p.runs + 5 * p.wickets)
    reward_txt = save_match(active, orange, purple, potm, chat_id=g.chat_id, kind="solo")
    text = (f"<b>『 🏁 SOLO MATCH · FINAL SCORECARD 』</b>\n"
            f"📊 <b>{total_runs}</b> runs · <b>{total_balls}</b> balls · <b>{total_wkts}</b> wickets\n{LINE}\n"
            f"{quote_block(random.choice(SOLO_END_QUOTES))}"
            + _bat_table(ps) + _bowl_table(ps)
            + (f"<i>⛔ Removed: {', '.join(removed)}</i>\n" if removed else "") + f"{LINE}\n"
            f"🟠 <b>ORANGE CAP</b> ➜ {nm(orange)} · {orange.runs} runs\n"
            f"🟣 <b>PURPLE CAP</b> ➜ {nm(purple)} · {purple.wickets} wickets\n"
            f"🏆 <b>PLAYER OF THE MATCH</b> ➜ {nm(potm)}\n{LINE}\n"
            f"🎁 <b>REWARDS</b>\n<blockquote>{reward_txt}</blockquote>\n"
            f"🏆 <b>MATCH COMPLETED</b>\n<i>“{rq(FAREWELL_QUOTES)}”</i>")
    again = f"again:{g.spell}:{int(g.spam_free)}"
    cleanup(ctx, g)
    kb = Markup([[Btn("🔄 Play Again", callback_data=again), Btn("🎮 More Modes", callback_data="other")]])
    try:  # Player of the Match first, then the standings
        await send_potm(ctx, g.chat_id, potm)
    except Exception:
        logging.getLogger("cricket").exception("could not send the Player of the Match")
    try:  # table scorecard (Telegram rich message)
        if MEDIA.get("scorecard"):
            await say_media(ctx, g.chat_id, "scorecard", "🏁 <b>SOLO MATCH OVER</b>")
        await ctx.bot.do_api_request("sendRichMessage", api_kwargs={
            "chat_id": g.chat_id, "reply_markup": kb,
            "rich_message": {"html": solo_table_html(ps, g.removed, potm, orange, purple, reward_txt)}})
    except Exception:  # old Bot API / request refused: the normal text scorecard
        logging.getLogger("cricket").exception("solo table scorecard failed")
        await say_card(ctx, g.chat_id, "scorecard", text, kb)


# =====================================================================
#                              TEAM MODE
# =====================================================================
TEAM_LOBBY_SECONDS = 90   # registration window
CAPTAIN_SECONDS = 60      # time to claim captaincy before auto-assign
OVERS_SECONDS = 90        # host time to /setover before defaulting to 2 overs
MIN_TEAM, MAX_TEAM, MAX_OVERS = 2, 11, 20
# Bound slow Telegram/network transitions so a match cannot remain busy indefinitely.
TEAM_RESOLVE_TIMEOUT = 40
# Real Cricket mode: every dismissal can be reviewed (DRS), optional mid-chase rain with DLS, optional drinks break
DRS_WEIGHTS = (("out", 50), ("notout", 30), ("umpire", 20))   # % chance of each DRS verdict
DRS_PER_INNINGS = 3    # reviews each batting side gets per innings
DRS_WAIT = 15          # seconds the batter / captain has to take the review
RAIN_SECONDS = 30      # how long the rain delay lasts
DRINK_SECONDS = 60     # drinks break at the innings break (the host can end it with /skipdrinkbreak)
SUPER_OVER_ON = True      # a tied team match is settled by a 1-over-a-side Super Over
SUPER_OVER_WKTS = 2       # wickets that end a Super Over innings
SUPER_OVER_MAX = 3        # Super Over rounds before the match is finally called a tie
TEAM_RECOVERY_TIMEOUT = 20
TEAM_BUSY_RECOVERY_AFTER = 45
ICON = {"A": "🔴", "B": "🔵"}
PLAY_STATES = ("pick_bat", "pick_bowl", "await_bowl", "await_bat", "followon", "busy")
WAIT_STATES = ("pick_bat", "pick_bowl", "await_bowl", "await_bat", "followon")
TOSS_STATES = ("toss_call", "toss_choice")
LOBBY_WARN = {
    60: "⏳ <b>1 MINUTE REMAINING!</b> Join Team A or Team B now!",
    30: "⏳ <b>30 SECONDS REMAINING!</b> Choose your side before registration locks!",
    15: "🚨 <b>15 SECONDS REMAINING!</b> Last chance to pick your team!",
    5: "⚠️ <b>5 SECONDS REMAINING!</b> Locking teams now!",
}
def test_rules_text() -> str:
    return (f"🧪 <b>TEST MATCH</b> · 2 innings a side · no over limit\n{LINE}\n"
            f"❤️ Every batter has <b>{TEST_LIVES}</b> hearts in each innings. Getting out costs a heart and they "
            f"carry on with their score — they are only out when the last heart goes\n"
            f"0️⃣ Max <b>{TEST_MAX_ZEROS}</b> zeros in an over — every extra 0 costs a life\n"
            f"🔢 Batter plays <b>0–3</b> and the bowler bowls <b>1–3</b>; after every {TEST_POWER_AFTER} balls faced comes a "
            f"🔥 <b>power ball</b> where both use <b>1–6</b>\n"
            f"🔁 Follow-on if the first-innings lead is <b>{TEST_FOLLOW_ON}+</b> · a draw only when scores are level")


def real_tag(g) -> str:
    """One line describing the Real Cricket settings ('' for any other mode)."""
    if not getattr(g, "real", False):
        return ""
    bits = ["📺 DRS"] + (["🌧 Rain + DLS"] if g.rain_on else []) + (["🥤 Drink Break"] if g.drink_on else [])
    return "🏆 <b>Real Cricket Mode</b> · " + " · ".join(bits)


def real_opts_text(g) -> str:
    return (f"👑 <b>HOST:</b> {link(g.host_id, g.host_name)}\n🏆 <b>Real Cricket Mode</b>\n{LINE}\n"
            f"📺 <b>DRS</b> · when a batter is out, the batter or their captain can take a review "
            f"(<b>{DRS_PER_INNINGS}</b> per innings)\n"
            "<blockquote>50% Out · 30% Not Out · 20% Umpire's Call</blockquote>"
            "🌧 <b>Rain + DLS</b> · rain stops the chase mid-match and the target is revised (needs 3+ overs)\n"
            f"🥤 <b>Drink Break</b> · {DRINK_SECONDS // 60} min at the innings break, the host can end it with /skipdrinkbreak\n\n"
            "Choose the extras 👇")


def real_opts_kb(g):
    return Markup([[Btn(f"🌧 Rain + DLS: {'ON ✅' if g.rain_on else 'OFF ❌'}", callback_data="t:rl:rain")],
                   [Btn(f"🥤 Drink Break: {'ON ✅' if g.drink_on else 'OFF ❌'}", callback_data="t:rl:drink")],
                   [Btn("✅ Continue", callback_data="t:rl:go"),
                    Btn("⬅️ Back", callback_data="t:fmtback")]])


HOST_TEXT = "<b>『 👑 HOST SELECTION 』</b>\n" + LINE + "\nClaim the match host seat 👇"
HOST_KB = Markup([[Btn("👑 I'm the Host", callback_data="t:host"),
                   Btn("✖️ Cancel", callback_data="t:cancel")]])
# Step 1 after the host is chosen: the match FORMAT. Step 2 (TMODE_KB): spam-free or normal gameplay.
TFMT_KB = Markup([[Btn("🏏 Normal Mode", callback_data="t:fmt:normal"),
                   Btn("🧪 Test Match Mode", callback_data="t:fmt:test")],
                  [Btn("🏆 Real Cricket Mode", callback_data="t:fmt:real")],
                  [Btn("⬅️ Back", callback_data="t:back")]])
TMODE_KB = Markup([[Btn("🛡️ Spam-Free Mode", callback_data="t:gm:spam"),
                    Btn("⚔️ Normal Mode", callback_data="t:gm:normal")],
                   [Btn("⬅️ Back", callback_data="t:fmtback")]])
TFMT_TEXT = ("🏏 <b>Normal Mode</b> · limited overs, 1 innings each\n"
             "🧪 <b>Test Match Mode</b> · 2 innings each, no over limit, 3 lives, follow-on, draws\n"
             "🏆 <b>Real Cricket Mode</b> · limited overs with 📺 DRS, optional 🌧 rain + DLS and 🥤 drink break")
TEAM_KB = Markup([[Btn("🔴 Join Team A", callback_data="t:join:A"),
                   Btn("🔵 Join Team B", callback_data="t:join:B")],
                  [Btn("🚪 Leave Lobby", callback_data="t:leave")],
                  [Btn("▶️ Start Match", callback_data="t:start")]])
SLOTS_KB = Markup([[Btn("Create Team Slots 🛡️", callback_data="t:slots")],
                   [Btn("‹ Main Menu", callback_data="t:menu")]])
CAP_KB = Markup([[Btn("🧢 Captain A", callback_data="t:cap:A"),
                  Btn("🧢 Captain B", callback_data="t:cap:B")]])


@dataclass
class TeamGame:
    chat_id: int
    host_id: Optional[int] = None
    host_name: str = ""
    spam_free: bool = True
    chat_title: str = ""
    # host | mode | lobby | closed | captains | overs | toss_call | toss_choice
    # | pick_bat | pick_bowl
    # | await_bowl | await_bat | busy
    state: str = "host"
    teams: dict = field(default_factory=lambda: {"A": [], "B": []})
    players: dict = field(default_factory=dict)    # uid -> Player
    captains: dict = field(default_factory=dict)   # "A"/"B" -> uid
    vcs: dict = field(default_factory=dict)        # "A"/"B" -> vice-captain uid (tournament matches)
    overs: int = 0
    innings: int = 1
    bat: str = "A"                 # team currently batting
    score: int = 0
    wkts: int = 0
    balls: int = 0                 # legal balls bowled this innings
    striker: Optional[int] = None
    non_striker: Optional[int] = None
    bowler: Optional[int] = None
    last_bowler: Optional[int] = None
    bowl_value: Optional[int] = None
    bowl_hist: list = field(default_factory=list)  # [(bowler_id, number), ...]
    out: set = field(default_factory=set)
    first: Optional[dict] = None   # summary of the first innings
    target: int = 0
    seq: int = 0                   # invalidates stale countdown jobs
    reg_msg: Optional[int] = None
    toss_caller: str = ""          # team whose captain calls the toss
    toss_winner: str = ""
    hv: Optional[dict] = None      # active vote to change host
    bat_list_shown: bool = False   # batting list is posted only once per innings
    bowl_list_shown: bool = False  # bowling list is posted only once per innings
    carry: int = 0                 # penalty carried into the next innings' score
    tour: Optional[tuple] = None   # (tournament id, match no) when played inside a tournament
    bets: dict = field(default_factory=dict)  # uid -> (team, amount, name): /bet in the 1st innings
    resolving: bool = False              # prevents the same ball being resolved twice
    test: bool = False                   # Test match: 4 innings, no over limit
    inn_log: list = field(default_factory=list)   # Test: finished innings [{team, score, wkts, balls}]
    order: list = field(default_factory=list)     # Test: batting order of the 4 innings
    tcarry: dict = field(default_factory=dict)    # Test: penalty runs waiting for a team's next innings
    follow_on: bool = False
    test_result: dict = field(default_factory=dict)
    so: int = 0                                   # Super Over round in progress (0 = normal match)
    so_overs: int = 0                             # overs of the normal match, put back after the Super Over
    so_main: Optional[dict] = None                # the tied normal match: {"first": {...}, "bat": side, score, wkts, balls}
    so_snap: dict = field(default_factory=dict)   # uid -> player stats of the normal match (restored afterwards)
    so_log: list = field(default_factory=list)    # finished Super Over rounds, one line each
    real: bool = False                            # Real Cricket mode: DRS on every wicket
    rain_on: bool = False                         # Real Cricket: mid-chase rain + DLS
    drink_on: bool = False                        # Real Cricket: drinks break at the innings break
    dls: dict = field(default_factory=dict)       # Real Cricket: rain / DLS state of this match
    duo: bool = False                             # /2v2: exactly 2 players a side, starts when all 4 have joined


tgames: dict = {}  # chat_id -> TeamGame


# Durable snapshots for tournament matches. Stored through the existing STORE abstraction
# (MongoDB when configured, otherwise the local JSON/SQLite-backed store).
LIVE_TEAM_MATCH_KEY = "live_tournament_team_matches"
LIVE_TEAM_MATCH_VERSION = 1
LIVE_TEAM_MATCH_STABLE_STATES = {
    "overs", "toss_call", "toss_choice", "pick_bat", "pick_bowl",
    "await_bowl", "await_bat", "followon"
}


def _live_json_value(value):
    """Convert match state to JSON-safe values without losing sets/tuples."""
    if isinstance(value, Player):
        return dict(value.__dict__)
    if isinstance(value, set):
        return sorted(value)
    if isinstance(value, tuple):
        return list(value)
    if isinstance(value, dict):
        return {str(k): _live_json_value(v) for k, v in value.items()}
    if isinstance(value, list):
        return [_live_json_value(v) for v in value]
    if value is None or isinstance(value, (str, int, float, bool)):
        return value
    return None


_LIVE_CACHE = None            # chat_id (str) -> last saved snapshot; None = not read from the store yet
_LIVE_LAST = {"t": 0.0, "blob": None}
LIVE_MIN_GAP = 2.0           # seconds between two database writes of the live matches


def persist_live_team_matches(force=False):
    """Persist only committed, non-busy tournament match states.

    While a ball is being resolved, the last committed snapshot is retained. A restart
    therefore rolls back an uncommitted ball instead of restoring half-mutated state.
    """
    global _LIVE_CACHE
    try:
        if _LIVE_CACHE is None:  # read the saved snapshots once; later calls reuse them instead of hitting the database
            previous = STORE.load_json(LIVE_TEAM_MATCH_KEY, {})
            _LIVE_CACHE = dict((previous.get("matches") or {})) if isinstance(previous, dict) else {}
        matches = dict(_LIVE_CACHE)
        for chat_id, g in list(tgames.items()):
            if not g.tour:
                continue
            if g.resolving or g.state == "busy" or g.state not in LIVE_TEAM_MATCH_STABLE_STATES:
                continue
            payload = {}
            for key in TeamGame.__dataclass_fields__:
                if key in ("resolving",):
                    continue
                payload[key] = _live_json_value(getattr(g, key))
            # Engine-specific rule extensions are added by tournament_mode dynamically.
            for key in ("bowl_rules", "impact_rules", "bet_winner", "all_out",
                        "impact_count", "impact_pending", "impact_used",
                        "rebat_teams", "rebat_used", "wkt_bonus", "paused", "toss_preset"):
                if key in g.__dict__:
                    payload[key] = _live_json_value(g.__dict__[key])
            payload["chat_id"] = int(chat_id)
            payload["tour"] = list(g.tour) if g.tour else None
            payload["out"] = sorted(g.out)
            payload["players"] = {str(uid): pl.__dict__.copy() for uid, pl in g.players.items()}
            matches[str(chat_id)] = payload
        active_ids = {str(cid) for cid, g in tgames.items() if g.tour}
        # Remove snapshots only for matches that have actually left the live engine.
        for cid in list(matches):
            if cid not in active_ids:
                matches.pop(cid, None)
        _LIVE_CACHE = matches
        blob = json.dumps(matches, sort_keys=True, default=str)
        now = time.time()
        if blob == _LIVE_LAST["blob"]:
            return  # nothing changed since the last write
        if not force and now - _LIVE_LAST["t"] < LIVE_MIN_GAP:
            return  # too soon: the 5-second job writes it a moment later
        STORE.save_json(LIVE_TEAM_MATCH_KEY, {
            "version": LIVE_TEAM_MATCH_VERSION,
            "updated_at": now,
            "matches": matches,
        })
        _LIVE_LAST["t"], _LIVE_LAST["blob"] = now, blob
    except Exception:
        logging.getLogger("cricket").exception("Could not persist live tournament matches")


def _restore_live_team_matches():
    """Restore saved tournament matches before tournament_mode.setup() reconciles fixtures."""
    try:
        saved = STORE.load_json(LIVE_TEAM_MATCH_KEY, {})
        if not isinstance(saved, dict) or saved.get("version") != LIVE_TEAM_MATCH_VERSION:
            return 0
        restored = 0
        for chat_s, raw in (saved.get("matches") or {}).items():
            try:
                if not isinstance(raw, dict):
                    continue
                chat_id = int(raw.get("chat_id", chat_s))
                if chat_id in tgames or chat_id in games:
                    continue
                values = {k: raw[k] for k in TeamGame.__dataclass_fields__ if k in raw}
                values["chat_id"] = chat_id
                values["tour"] = tuple(raw["tour"]) if raw.get("tour") else None
                values["players"] = {
                    int(uid): Player(**pdata) for uid, pdata in (raw.get("players") or {}).items()
                }
                values["teams"] = {
                    side: [int(uid) for uid in uids]
                    for side, uids in (raw.get("teams") or {"A": [], "B": []}).items()
                }
                for key in ("captains", "vcs"):
                    values[key] = {str(side): int(uid) for side, uid in (raw.get(key) or {}).items()}
                values["out"] = {int(uid) for uid in raw.get("out", [])}
                values["bowl_hist"] = [tuple(x) for x in raw.get("bowl_hist", [])]
                values["bets"] = {
                    int(uid): tuple(v) if isinstance(v, list) else v
                    for uid, v in (raw.get("bets") or {}).items()
                }
                values["resolving"] = False
                g = TeamGame(**values)
                for key in ("bowl_rules", "impact_rules", "bet_winner", "impact_count",
                            "impact_pending", "wkt_bonus", "paused", "toss_preset"):
                    if key in raw:
                        setattr(g, key, raw[key])
                for key in ("all_out", "impact_used", "rebat_teams", "rebat_used"):
                    if key in raw:
                        setattr(g, key, set(raw[key] or []))
                # A saved busy state is never trusted; older/partial snapshots are normalised.
                if g.state == "busy":
                    g.state = "await_bat" if g.bowl_value is not None else "await_bowl"
                if g.state not in LIVE_TEAM_MATCH_STABLE_STATES:
                    continue
                g.__dict__.pop("busy_since", None)
                tgames[chat_id] = g
                for uid in g.players:
                    if uid > 0:
                        ug_add(uid, chat_id)
                restored += 1
            except Exception:
                logging.getLogger("cricket").exception(
                    "Could not restore tournament match snapshot (chat=%s)", chat_s)
        return restored
    except Exception:
        logging.getLogger("cricket").exception("Could not load live tournament match snapshots")
        return 0


async def _rearm_team_match(ctx, g):
    """Sends the prompt the match is waiting for again (toss, pick batter/bowler, next ball). No ball is replayed."""
    g.__dict__.pop("inn_break", None)
    g.__dict__.pop("inn_req", None)
    if g.state in ("overs", "toss_call"):
        await begin_toss(ctx, g)
    elif g.state == "toss_choice":
        cap = g.players[g.captains[g.toss_winner]]
        ctx.application.create_task(_toss_ask(ctx, g, cap))
    elif g.state == "followon":
        await test_ask_followon(ctx, g, g.inn_log[0]["score"] - g.inn_log[1]["score"])
    elif g.state in ("pick_bat", "pick_bowl"):
        await advance(ctx, g)
    elif g.state == "await_bowl":
        await call_tbowl(ctx, g)
    elif g.state == "await_bat":
        await call_tbat(ctx, g)


PAUSE_MSG = "⏸ The match is paused. Wait for the host to send /resume."


def is_paused(g) -> bool:
    return bool(g.__dict__.get("paused"))


async def pause_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/pause - host / sudo / owner: freezes a running team or tournament match (timers stop, no ball is counted)."""
    msg, user = update.message, update.effective_user
    g = tgames.get(msg.chat_id)
    if not g or g.state not in PLAY_STATES:
        return await msg.reply_text("There is no running team or tournament match in this group.")
    if not _may_end(update, g):
        return await msg.reply_text("🚫 Only the match host, the bot owner or a sudo user can pause the match.")
    if is_paused(g):
        return await msg.reply_text("⏸ The match is already paused. Send /resume to continue.")
    g.__dict__["paused"] = True
    g.seq += 1  # any running countdown is now ignored
    cancel_jobs(ctx, f"tmove:{g.chat_id}")
    _drop_warn(ctx, g)
    persist_live_team_matches(force=True)
    await say(ctx, g.chat_id, f"<b>『 ⏸ MATCH PAUSED 』</b>\n{LINE}\n"
                              f"<blockquote>Paused by {link(user.id, user.full_name)}.\n"
                              "Timers are stopped and no ball is counted until the host sends /resume.</blockquote>")


async def resume_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/resume - host / sudo / owner: continues a match paused with /pause (the countdown starts afresh)."""
    msg, user = update.message, update.effective_user
    g = tgames.get(msg.chat_id)
    if not g or g.state not in PLAY_STATES:
        return await msg.reply_text("There is no running team or tournament match in this group.")
    if not _may_end(update, g):
        return await msg.reply_text("🚫 Only the match host, the bot owner or a sudo user can resume the match.")
    if not is_paused(g):
        return await msg.reply_text("▶️ The match is not paused.")
    if g.state == "busy" or g.resolving:
        return await msg.reply_text("A ball is being processed - try /resume again in a few seconds.")
    g.__dict__.pop("paused", None)
    text = f"<b>『 ▶️ MATCH RESUMED 』</b>\n{LINE}\n<blockquote>Resumed by {link(user.id, user.full_name)}.</blockquote>"
    if g.state in WAIT_STATES:
        t_schedule(ctx, g)  # a fresh countdown for whoever the match is waiting on
        uid, verb = waiting_on(g)
        text += f"\n⏳ {nm(g.players[uid])}, please {verb}."
    persist_live_team_matches(force=True)
    await say(ctx, g.chat_id, text)


def _parse_match_id(raw: str):
    """'3-12' / 'T3M12' / '3:12' -> (tournament id, match number) or None."""
    m = re.fullmatch(r"[tT]?#?(\d{1,6})\s*[-:mM_/]\s*[mM]?#?(\d{1,4})", raw.strip())
    return (int(m.group(1)), int(m.group(2))) if m else None


async def resumematch_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/resumematch [Match_ID] - host / sudo / owner: wakes up a tournament match that stopped, from the exact ball.
    The Match ID is in the DM the bot sends before each match (e.g. 3-12). Inside the match group the ID is optional."""
    msg, user = update.message, update.effective_user
    import tournament_mode as tmod
    chat_id = None
    if ctx.args:
        raw = ctx.args[0].strip()
        if re.fullmatch(r"\d{4}", raw):  # the 4-digit Match ID from the DM
            t, m = tmod.find_match(raw)
        else:  # older style: <tournament code>-<match number>
            pid = _parse_match_id(raw)
            if not pid:
                return await msg.reply_text("Usage: /resumematch [Match_ID]  e.g. /resumematch 4821")
            t = tmod._tour(pid[0])
            m = tmod._match(t, pid[1]) if t else None
        if not m:
            return await msg.reply_text("I can't find a match with that ID.")
        if not tmod._can_edit(t, user.id):
            return await msg.reply_text("Only the tournament host or a sudo user can resume a match.")
        if m["status"] == "done":
            return await msg.reply_text(f"M{m['no']} has already finished.")
        if m["status"] != "live" or not m.get("venue"):
            return await msg.reply_text(f"M{m['no']} is '{m['status']}', so there is no running match to resume. "
                                        "If it is stuck, use /resetmatch " + str(m["no"]) + " to start it again.")
        chat_id = m["venue"]
    else:
        chat_id = msg.chat_id
    g = tgames.get(chat_id)
    if not g and chat_id not in games:
        _restore_live_team_matches()  # the in-memory match is gone: bring it back from the saved snapshot
        g = tgames.get(chat_id)
    if not g or not g.tour:
        return await msg.reply_text("There is no tournament match to resume here. Send /resumematch [Match_ID].")
    t = tmod._tour(g.tour[0])
    if not (t and tmod._can_edit(t, user.id)):
        return await msg.reply_text("Only the tournament host or a sudo user can resume a match.")
    if g.resolving:
        return await msg.reply_text("A ball is being processed right now - wait a few seconds and try again.")
    try:
        if g.state == "busy":
            g.__dict__["busy_since"] = 0  # make the watchdog treat it as stuck and recover it now
            await _busy_state_watchdog(ctx)
        else:
            await _rearm_team_match(ctx, g)
    except Exception:
        logging.getLogger("cricket").exception("Manual resume failed (chat=%s, state=%s)", chat_id, g.state)
        return await msg.reply_text("❌ I couldn't resume it. Use /endgame, then /resetmatch to start the match again.")
    persist_live_team_matches(force=True)
    await msg.reply_text(f"▶️ M{g.tour[1]} resumed from where it stopped ({g.balls} ball(s) in innings {g.innings}). "
                         "If the buttons were already showing, use the newest ones.")


async def _recover_live_team_matches(ctx):
    """Recreate prompts and countdowns after restart; no ball is replayed automatically."""
    recovered = 0
    for g in list(tgames.values()):
        if not g.tour:
            continue
        try:
            await say(ctx, g.chat_id, RESTART_NOTE)
        except Exception:
            logging.getLogger("cricket").exception("could not announce the restore in %s", g.chat_id)
        try:
            await _rearm_team_match(ctx, g)
            recovered += 1
        except Exception:
            logging.getLogger("cricket").exception(
                "Could not re-arm restored tournament match (chat=%s, state=%s)", g.chat_id, g.state)
    persist_live_team_matches()
    if recovered:
        logging.getLogger("cricket").warning("Restored %s live tournament match(es) after restart", recovered)


# ---------- restart recovery for every running match (tournament matches use the snapshots above) ----------
MATCH_SNAP_KEY = "live_matches_all"
_SNAP = {"matches": {}, "blob": None}  # last saved snapshot of each running match
SOLO_STABLE_STATES = ("await_bowl", "await_bat", "toss", "toss_choice")
RESTART_NOTE = ("🔄 <b>Bot restarted!</b>\n<blockquote>✅ Match restored. "
                "Carry on from where you left off.</blockquote>")


def _enc(v):
    """Match state -> JSON, keeping sets, tuples, number keys and players."""
    if v is None or isinstance(v, (str, int, float, bool)):
        return v
    if isinstance(v, Player):
        return {"$p": dict(v.__dict__)}
    if isinstance(v, dict):
        return {"$d": [[_enc(k), _enc(x)] for k, x in v.items()]}
    if isinstance(v, (set, tuple)):
        return {"$s" if isinstance(v, set) else "$t": [_enc(x) for x in v]}
    if isinstance(v, list):
        return [_enc(x) for x in v]
    raise TypeError(type(v).__name__)


def _dec(v):
    if isinstance(v, list):
        return [_dec(x) for x in v]
    if not isinstance(v, dict):
        return v
    if "$p" in v:
        return Player(**v["$p"])
    if "$d" in v:
        return {_dec(k): _dec(x) for k, x in v["$d"]}
    if "$s" in v:
        return {_dec(x) for x in v["$s"]}
    return tuple(_dec(x) for x in v["$t"])


def _snap_state(g) -> dict:
    out = {}
    for k, v in g.__dict__.items():
        try:
            out[k] = _enc(v)
        except TypeError:  # Telegram message objects and the like are not needed after a restart
            pass
    return out


def persist_matches():
    """Save solo, 1v1, /vsbot and friendly team matches. A ball in progress keeps the previous snapshot."""
    try:
        old, new = _SNAP["matches"], {}
        running = [("solo", g, g.state in SOLO_STABLE_STATES) for g in list(games.values())]
        running += [("team", g, g.state in LIVE_TEAM_MATCH_STABLE_STATES and not g.resolving)
                    for g in list(tgames.values()) if not g.tour]
        for kind, g, stable in running:
            key = f"{kind}:{g.chat_id}"
            if stable:
                new[key] = _snap_state(g)
            elif g.state == "busy" and key in old:
                new[key] = old[key]
        blob = json.dumps(new, sort_keys=True)
        if blob != _SNAP["blob"]:
            STORE.save_json(MATCH_SNAP_KEY, {"matches": new})
            _SNAP["matches"], _SNAP["blob"] = new, blob
    except Exception:
        logging.getLogger("cricket").exception("could not save the running matches")


async def _persist_matches_job(ctx):
    persist_matches()


def restore_matches() -> list:
    """Rebuild the saved matches in memory. -> the restored match objects."""
    done = []
    try:
        saved = (STORE.load_json(MATCH_SNAP_KEY, {}) or {}).get("matches") or {}
    except Exception:
        logging.getLogger("cricket").exception("could not load the saved matches")
        return done
    _SNAP["matches"] = saved
    for key, raw in saved.items():
        try:
            kind = key.split(":")[0]
            cls = Game if kind == "solo" else TeamGame
            state = {k: _dec(v) for k, v in raw.items()}
            chat_id = state["chat_id"]
            if chat_id in games or chat_id in tgames:
                continue
            g = cls(**{k: v for k, v in state.items() if k in cls.__dataclass_fields__})
            g.__dict__.update({k: v for k, v in state.items() if k not in cls.__dataclass_fields__})
            g.__dict__.pop("busy_since", None)
            g.__dict__.pop("busy_phase", None)
            (games if kind == "solo" else tgames)[chat_id] = g
            for uid in g.players:
                if uid > 0 and uid != getattr(g, "ai_uid", 0):
                    ug_add(uid, chat_id)
            done.append(g)
        except Exception:
            logging.getLogger("cricket").exception("could not restore match %s", key)
    return done


async def _recover_matches(ctx):
    """Tell each group, then send the prompt the match was waiting for. No ball is replayed."""
    for g in ctx.job.data:
        if (games.get(g.chat_id) is not g) and (tgames.get(g.chat_id) is not g):
            continue  # ended in the meantime
        try:
            await say(ctx, g.chat_id, RESTART_NOTE)
        except Exception:
            logging.getLogger("cricket").exception("could not announce the restore in %s", g.chat_id)
        try:
            if isinstance(g, TeamGame):
                if is_paused(g):
                    await say(ctx, g.chat_id, PAUSE_MSG)
                else:
                    await _rearm_team_match(ctx, g)
            elif g.state == "await_bowl":
                await call_bowl(ctx, g)
            elif g.state == "await_bat":
                await call_bat(ctx, g)
            elif g.state == "toss":
                await start_duel(ctx, g)
            elif g.state == "toss_choice":
                ctx.application.create_task(_duel_ask(ctx, g, g.players[g.order[0]]))
        except Exception:
            logging.getLogger("cricket").exception("could not resume the match in %s", g.chat_id)


async def _persist_live_team_matches_job(ctx):
    persist_live_team_matches()


async def _busy_state_watchdog(ctx):
    """Recover stale team-match transitions without replaying an applied delivery."""
    now = time.time()
    logger = logging.getLogger("cricket")
    for g in list(tgames.values()):
        if not g.tour or g.state != "busy" or g.resolving:
            continue
        since = g.__dict__.get("busy_since", now)
        if now - since < TEAM_BUSY_RECOVERY_AFTER:
            continue
        phase = g.__dict__.get("busy_phase", "unknown")
        logger.error(
            "Recovering stale busy tournament match (chat=%s, phase=%s, innings=%s, balls=%s)",
            g.chat_id, phase, g.innings, g.balls)
        try:
            async def recover():
                if phase == "delivery":
                    await call_tbat(ctx, g)
                elif phase == "toss":
                    await begin_match(ctx, g)
                elif phase == "timeout:await_bat":
                    await t_resolve(ctx, g, 0, timed_out=True)
                elif phase == "timeout:await_bowl":
                    await prompt_bowl(ctx, g)
                elif phase == "timeout:pick_bat":
                    if g.striker is None:
                        pool = eligible_batters(g)
                        if pool:
                            await assign_batter(ctx, g, random.choice(pool))
                        else:
                            await prompt_bat(ctx, g)
                    elif g.non_striker is None:
                        await prompt_bat(ctx, g)
                    else:
                        await advance(ctx, g)
                elif phase == "timeout:pick_bowl":
                    if g.bowler is None:
                        pool = eligible_bowlers(g)
                        if pool:
                            await assign_bowler(ctx, g, random.choice(pool))
                        else:
                            await prompt_bowl(ctx, g)
                    else:
                        await advance(ctx, g)
                elif innings_over(g):
                    await end_innings(ctx, g)
                else:
                    await advance(ctx, g)

            await asyncio.wait_for(recover(), timeout=TEAM_RECOVERY_TIMEOUT)
            if g.state != "busy":
                g.__dict__.pop("busy_since", None)
                g.__dict__.pop("busy_phase", None)
                persist_live_team_matches()
            else:
                logger.error("Recovery returned but match remains busy (chat=%s, phase=%s)",
                             g.chat_id, phase)
        except asyncio.TimeoutError:
            logger.exception("Stale busy-state recovery timed out (chat=%s, phase=%s)",
                              g.chat_id, phase)
        except Exception:
            logger.exception("Stale busy-state recovery failed (chat=%s, phase=%s)",
                             g.chat_id, phase)


def _club_rules(g):
    """Rules (/clubsetup) of the club fixture being played in this group right now; None for a normal or tournament match."""
    if g is None or g.tour:
        return None
    try:
        import club_mode
        return club_mode.rules_for(g.chat_id)
    except Exception:
        return None


def _cap(g) -> int:
    """Most players one side may have: the club 'playing XI' rule in a club fixture, otherwise MAX_TEAM."""
    if getattr(g, "duo", False):  # /2v2: exactly two players a side
        return 2
    r = _club_rules(g)
    return min(MAX_TEAM, r["playing"]) if r else MAX_TEAM


# ---------- team helpers ----------
def other(t: str) -> str:
    return "B" if t == "A" else "A"


def tname(t: str) -> str:
    return f"{ICON[t]} Team {t}"


def team_of(g: TeamGame, uid: int):
    for t in "AB":
        if uid in g.teams[t]:
            return t
    return None


def is_lead(g, side, uid) -> bool:
    """True for the captain or the vice-captain of `side` (the VC must be in the XI)."""
    if not side or uid is None:
        return False
    if g.captains.get(side) == uid:
        return True
    return g.vcs.get(side) == uid and uid in g.teams.get(side, [])


def fmt_secs(s: int) -> str:
    m, s = divmod(s, 60)
    parts = []
    if m:
        parts.append(f"{m} minute{'s' if m != 1 else ''}")
    if s:
        parts.append(f"{s} second{'s' if s != 1 else ''}")
    return " ".join(parts)


def teams_body(g: TeamGame) -> str:
    out = []
    for t in "AB":
        n = len(g.teams[t])
        cap = g.captains.get(t)
        out.append(f"{tname(t)} · {n} player{'s' if n != 1 else ''}"
                   + (f" · © {nm(g.players[cap])}" if cap else ""))
        out += [f"  {i}. {nm(g.players[u])}" for i, u in enumerate(g.teams[t], 1)] or ["  —"]
        out.append("")
    return "\n".join(out).rstrip()


def roster(g: TeamGame, team: str) -> str:
    rows = []
    for i, uid in enumerate(g.teams[team], 1):
        tag = " ©" if g.captains.get(team) == uid else ""
        if team == g.bat:
            if uid in g.out:
                tag += " ❌ out"
            elif uid == g.striker:
                tag += " 🏏 striker"
            elif uid == g.non_striker:
                tag += " 🏏"
        elif uid == g.bowler:
            tag += " 🎯 bowling"
        elif uid == g.last_bowler:
            tag += " 🚫 bowled last over"
        elif bowl_block(g, uid):
            tag += " ⛔ overs done"
        rows.append(f"{i}. {nm(g.players[uid])}{tag}")
    return "\n".join(rows)


def team_label(g: "TeamGame", side: str) -> str:
    """'🔴 Team A' in a normal match; the real team name + code inside a tournament match."""
    if g.tour:
        try:
            import tournament_mode as tmod
            t = tmod._tour(g.tour[0])
            tm = t["teams"][tmod._match(t, g.tour[1])["a" if side == "A" else "b"]]
            return f"{ICON[side]} {html.escape(tm['name'])} <code>{html.escape(tm['code'])}</code>"
        except Exception:
            pass
    return tname(side)


def _ov(balls: int) -> str:
    return f"{balls // 6}.{balls % 6}"


def squad_text(g: "TeamGame", side: str) -> str:
    """The batting / bowling squad card: the list with status icons, then what the match is waiting for."""
    batting = side == g.bat
    cap = g.captains.get(side)
    rows = []
    for i, uid in enumerate(g.teams[side], 1):
        p = g.players[uid]
        badge = " [🧢]" if uid == cap else ""
        if batting:
            icon = "❌" if uid in g.out else "🏏" if uid == g.striker else "🏃" if uid == g.non_striker else "✅"
            stat = f" — {p.runs} ({p.balls})" if p.batted and p.balls else ""
        else:
            icon = ("🎯" if uid == g.bowler else "🚫" if uid == g.last_bowler
                    else "⛔" if bowl_block(g, uid) else "✅")
            stat = f" — {_ov(p.balls_bowled)}"
            if p.balls_bowled:
                stat += f" · {p.wickets}/{p.runs_conceded}"
        rows.append(f"{i}. {icon} {nm(p)}{badge}{stat}")
    title = nm(g.players[cap]) if cap in g.players else side
    out = f"{side_letter(side)} <b>TEAM</b> {title} {'🏏' if batting else '🥎'}\n\n" + "\n".join(rows) + "\n\n"
    if batting:
        if g.striker not in g.players and g.non_striker not in g.players:
            out += ("🪧 No batter at crease yet. Captain must send an opener." if not g.balls and not g.out
                    else "🪧 No batter at crease. Captain must send a batter.")
        else:
            for icon, label, uid in (("🏏", "On Strike", g.striker), ("🏃", "Non-Striker", g.non_striker)):
                out += f"{icon} {label}: {nm(g.players[uid]) if uid in g.players else '—'}\n"
    else:
        if g.striker in g.players:
            out += f"🏏 On Strike: {nm(g.players[g.striker])}\n"
        out += (f"🥎 Bowling: {nm(g.players[g.bowler])} · over {ov_tag(g)}" if g.bowler in g.players
                else "🪧 No bowler assigned yet. Captain must send a bowler.")
    if g.balls or g.innings > 1:
        out = out.rstrip() + f"\n📊 {score_line(g)}{chase_line(g)}"
    return out.rstrip()

def _lineup_rows(g: "TeamGame", side: str):
    """(batting?, rows) for graphics.batting_png: batting -> (name, is_out); bowling -> (name, wickets, runs)."""
    ps = [g.players[u] for u in g.teams[side] if u in g.players]
    if side == g.bat:
        return True, [(p.name, p.uid in g.out) for p in ps]
    return False, [(p.name, p.wickets, p.runs_conceded) for p in ps]


_SQUAD_FID = {}  # hash(picture bytes) -> Telegram file_id of that picture


async def _squad_photo(ctx, chat_id, png, fid, caption):
    """Send the lineup picture; a picture Telegram already has is sent by id (instant, no upload)."""
    if fid:
        try:
            return await _retry(ctx.bot.send_photo, chat_id, fid, caption=caption, parse_mode=HTML)
        except Exception:
            _SQUAD_FID.pop(hash(png), None)
    m = await _retry(ctx.bot.send_photo, chat_id, png, caption=caption, parse_mode=HTML)
    try:
        if len(_SQUAD_FID) > 200:
            _SQUAD_FID.clear()
        _SQUAD_FID[hash(png)] = m.photo[-1].file_id
    except Exception:
        pass
    return m


async def send_squad(ctx, chat_id, key: str, text: str, g: "TeamGame" = None, side: str = None):
    """Squad card with its banner. With g/side the Matrix Batting Lineup / Bowling Squad picture is drawn with the
    real players (graphics.py + batting_lineup.png / bowling_lineup.png); otherwise, or if that can't be made,
    the banner saved with /addfile bowlingsquad | battingsquad is used. A photo caption holds only
    1024 characters, so a long list is sent as the banner + title, then the list as a normal message."""
    if g is not None and lineup_image is not None:
        try:
            batting, rows = _lineup_rows(g, side)
            fn = lineup_image.batting_png if batting else lineup_image.bowling_png
            task = asyncio.ensure_future(asyncio.to_thread(fn, rows))
            # the picture normally takes well under a second: only show "Generating..." if it is really slow
            done, _p = await asyncio.wait({task}, timeout=0.8)
            note = None
            if not done:
                note = await Generating(ctx, chat_id, "🏏 <b>Generating batting lineup...</b>" if batting
                                        else "⚾ <b>Generating bowling squad...</b>").start()
            try:
                png = await task
            finally:
                if note is not None:
                    await note.stop()
            fid = _SQUAD_FID.get(hash(png)) if png else None  # same picture sent before: reuse it, nothing to upload
            if png:
                plain = html.unescape(re.sub(r"<[^>]+>", "", text))
                if len(plain) > 1000:
                    cut = text.find("<blockquote>")
                    head = text[:cut].rstrip("\n") if cut > 0 else ""
                    await _squad_photo(ctx, chat_id, png, fid, head or None)
                    await say_long(ctx, chat_id, text[cut:] if cut > 0 else text)
                else:
                    await _squad_photo(ctx, chat_id, png, fid, text)
                return
        except Exception:
            logging.getLogger("cricket").exception("lineup picture failed, using the saved banner")
    if MEDIA.get(key):
        plain = html.unescape(re.sub(r"<[^>]+>", "", text))
        if len(plain) > 1000:
            cut = text.find("<blockquote>")
            await say_media(ctx, chat_id, key, text[:cut].rstrip("\n") if cut > 0 else "")
            await say_long(ctx, chat_id, text[cut:] if cut > 0 else text)
            return
        await say_media(ctx, chat_id, key, text)
        return
    await say_long(ctx, chat_id, text)


def lineups_text(g: TeamGame) -> str:
    bt, wt = g.bat, other(g.bat)
    return (f"🏏 <b>BATTING · {tname(bt)}</b>\n{roster(g, bt)}\n{LINE}\n"
            f"⚾ <b>BOWLING · {tname(wt)}</b>\n{roster(g, wt)}")


def score_line(g: TeamGame) -> str:
    return f"{ICON[g.bat]} <b>{g.score}/{g.wkts}</b> ({g.balls // 6}.{g.balls % 6} ov)"


def hearts(p) -> str:
    """Test mode: the batter's lives as hearts, e.g. ❤️❤️❤️🖤"""
    n = max(0, min(TEST_LIVES, p.lives))
    return "❤️" * n + "🖤" * (TEST_LIVES - n)


def test_power_ball(p) -> bool:
    """Test mode: after every 10 balls a batter faces, the next one is a free 1-6 shot."""
    return p.inn_balls % (TEST_POWER_AFTER + 1) == TEST_POWER_AFTER


def bs_runs(g, p) -> int:
    return p.inn_runs if g.test else p.runs


def bs_balls(g, p) -> int:
    return p.inn_balls if g.test else p.balls


def ov_tag(g) -> str:
    return str(g.balls // 6 + 1) if g.test else f"{g.balls // 6 + 1}/{g.overs}"


def overs_left_tag(g) -> str:
    """Overs still to be bowled in this innings, as overs.balls ('' in Test mode: no over limit)."""
    if g.test:
        return ""
    left = max(g.overs * 6 - g.balls, 0)
    return f"{left // 6}.{left % 6}"


def test_total(g, side: str, live: bool = True) -> int:
    """Test mode: all runs of `side` so far (finished innings + the innings in progress)."""
    tot = sum(i["score"] for i in g.inn_log if i["team"] == side)
    return tot + (g.score if live and side == g.bat else 0)


def chase_line(g: TeamGame) -> str:
    if g.test:
        if g.innings == 4:
            return f"\n🎯 Need <b>{max(g.target - g.score, 0)}</b> to win"
        if g.innings == 1:
            return ""
        diff = test_total(g, g.bat) - test_total(g, other(g.bat))
        return ("\n📈 Scores level" if diff == 0 else
                f"\n📈 {'Lead' if diff > 0 else 'Trail'} by <b>{abs(diff)}</b>")
    if g.innings != 2:
        return ""
    return (f"\n🎯 Need <b>{max(g.target - g.score, 0)}</b> from "
            f"<b>{max(g.overs * 6 - g.balls, 0)}</b> balls")


def eligible_batters(g: TeamGame) -> list:
    return [u for u in g.teams[g.bat]
            if u not in g.out and u not in (g.striker, g.non_striker)]


def _bowl_limits(g: TeamGame):
    """(max overs per bowler, bowlers per team allowed that maximum); 0 = no limit. Tournament matches only."""
    if g.test:  # no over limits in a Test
        return 0, 0
    r = getattr(g, "bowl_rules", None)
    if r is None and g.tour:
        try:
            import tournament_mode as tm
            t = tm.DB["items"].get(str(g.tour[0])) or tm.DB["items"].get(g.tour[0])
            tr = (t or {}).get("rules", {})
            r = {"max": tr.get("max_bowl", 0), "full": tr.get("max_full", 0)}
        except Exception:
            r = None
    r = r or {}
    return int(r.get("max", 0) or 0), int(r.get("full", 0) or 0)


def bowl_block(g: TeamGame, uid: int) -> str:
    """Why this player can't bowl the next over under the tournament's over limits ('' = can)."""
    if getattr(g, "so", 0):  # Super Over: over limits of the normal match don't apply
        return ""
    mx, full = _bowl_limits(g)
    p = g.players.get(uid)
    side = team_of(g, uid)
    if not mx or not p or not side:
        return ""
    done = p.balls_bowled
    if done >= mx * 6:
        return f"{p.name} has already bowled the maximum of {mx} over(s)."
    if full:
        maxed = sum(1 for u in g.teams[side] if g.players[u].balls_bowled >= mx * 6)
        if done >= (mx - 1) * 6 and maxed >= full:
            return (f"Only {full} bowler(s) per team may bowl {mx} overs and that is used up, "
                    f"so {p.name} is capped at {mx - 1} over(s).")
    return ""


def eligible_bowlers(g: TeamGame) -> list:
    pool = [u for u in g.teams[other(g.bat)] if u != g.last_bowler]
    ok = [u for u in pool if not bowl_block(g, u)]
    if ok:
        return ok
    mx = _bowl_limits(g)[0]  # limits can't be met (too few bowlers): keep the hard maximum if possible
    under = [u for u in pool if not mx or g.players[u].balls_bowled < mx * 6]
    return under or pool  # never leave the match without a bowler


def wkt_cap(g: TeamGame, side: str) -> int:
    """Wickets that end `side`'s innings: team size - 1, plus one for every Impact Player who came in for a
    batter who was already dismissed (he is an extra batter, so one more wicket can fall)."""
    if getattr(g, "so", 0):  # Super Over: 2 wickets and the innings is over
        return min(SUPER_OVER_WKTS, max(len(g.teams[side]) - 1, 1))
    return len(g.teams[side]) - 1 + (getattr(g, "wkt_bonus", None) or {}).get(side, 0)


def impact_wkt_bonus(g: TeamGame, side: str, out_u: int):
    """Call when an Impact swap happens: replacing an already-dismissed batter of the side that is batting
    adds one wicket to fall (e.g. 10 players: 9 wickets -> 10)."""
    if side == g.bat and out_u in g.out:
        bonus = dict(getattr(g, "wkt_bonus", None) or {})
        bonus[side] = bonus.get(side, 0) + 1
        g.wkt_bonus = bonus


def innings_over(g: TeamGame) -> bool:
    if g.test:
        return g.wkts >= wkt_cap(g, g.bat) or (g.innings == 4 and g.score >= g.target)
    return (g.balls >= g.overs * 6
            or g.wkts >= wkt_cap(g, g.bat)
            or (g.innings == 2 and g.score >= g.target))


def reset_innings(g: TeamGame):
    g.all_out = set(getattr(g, "all_out", set())) | set(g.out)  # who was dismissed earlier (for Impact rules)
    g.score = g.wkts = g.balls = 0
    g.striker = g.non_striker = g.bowler = g.last_bowler = g.bowl_value = None
    g.out = set()
    g.bowl_hist = []
    g.__dict__.pop("pship", None)
    g.bat_list_shown = g.bowl_list_shown = False
    for p in g.players.values():
        p.wkt_streak = 0
        p.inn_runs = p.inn_balls = p.ov_zeros = 0
        p.lives = TEST_LIVES


async def say_long(ctx, chat_id, text, markup=None):
    """Send text split on line breaks so it stays under Telegram's 4096 limit."""
    chunks, cur = [], ""
    for line in text.split("\n"):
        if cur and len(cur) + len(line) + 1 > 3500:
            chunks.append(cur)
            cur = ""
        cur += line + "\n"
    chunks.append(cur)
    for k in range(len(chunks) - 1):  # a split inside a quote block: close it here, reopen it in the next chunk
        if chunks[k].count("<blockquote") > chunks[k].count("</blockquote>"):
            chunks[k] = chunks[k].rstrip("\n") + "</blockquote>\n"
            chunks[k + 1] = "<blockquote>" + chunks[k + 1]
    for i, c in enumerate(chunks):
        await say(ctx, chat_id, c.rstrip("\n"), markup if i == len(chunks) - 1 else None)


DUMMY_DM: dict = {}  # dummy uid -> the tester's uid


async def dm_ready(ctx, uid: int, text: str, reply_markup=None) -> bool:
    """Send a DM; False only when the player really has not started the bot (or blocked it).
    A user who already pressed Start (known_users) is never reported as "not started" because of a
    flood limit / timeout / network error: only Forbidden (blocked) counts as a real failure."""
    if uid in DUMMY_DM:  # a dummy player's DM goes to whoever started the test (without buttons)
        uid, reply_markup = DUMMY_DM[uid], None
    try:
        await ctx.bot.send_message(uid, text, parse_mode=HTML, reply_markup=reply_markup)
        known_users.add(uid)
        return True
    except RetryAfter as e:
        await asyncio.sleep(min(float(getattr(e, "retry_after", 1)) + 0.5, 10))
        try:
            await ctx.bot.send_message(uid, text, parse_mode=HTML, reply_markup=reply_markup)
            known_users.add(uid)
            return True
        except Forbidden:
            known_users.discard(uid)
            return False
        except TelegramError:
            return uid in known_users
    except Forbidden:
        known_users.discard(uid)  # blocked the bot, or never started it
        return False
    except TelegramError as e:  # BadRequest "chat not found", timeout, network...
        print(f"[dm_ready] {uid}: {type(e).__name__}: {e}")
        return uid in known_users


def start_dm_kb(ctx):
    return Markup([[Btn("💬 Start Bot in DM",
                        url=f"https://t.me/{ctx.bot.username}?start=welcome")]])


def cleanup_team(ctx, g: TeamGame):
    ctx.job_queue.run_once(_sweep_job, 0, data=g.chat_id)  # delete any leftover short-lived messages
    for n in ("tlobby", "tcap", "tover", "ttoss", "tmove", "thv", "treal"):
        cancel_jobs(ctx, f"{n}:{g.chat_id}")
    for uid, (_t, amt, _n) in list(g.bets.items()):  # match ended without a result: give stakes back
        cash_add(uid, amt)
    g.bets = {}
    for uid in list(g.players):
        ug_drop(uid, g.chat_id)
    tgames.pop(g.chat_id, None)


async def unpin_reg(ctx, g: TeamGame):
    if g.reg_msg:
        try:
            await ctx.bot.delete_message(g.chat_id, g.reg_msg)  # also removes the pin
        except Exception:
            pass
        g.reg_msg = None


# ---------- menu / setup callbacks ----------
async def team_menu(q, ctx):
    """Called from the Solo/Team menu when someone taps Team."""
    chat_id = q.message.chat_id
    if q.message.chat.type == ChatType.PRIVATE:
        await q.answer("Team mode works inside groups.", show_alert=True)
        return
    if chat_id in games or chat_id in tgames:
        await q.answer("A game is already running here.", show_alert=True)
        return
    tgames[chat_id] = TeamGame(chat_id, chat_title=q.message.chat.title or "")
    await q.answer()
    note_setup(chat_id, q.message)
    await edit_any(q.message, HOST_TEXT, reply_markup=HOST_KB)


# =====================================================================
#                      2V2  (/2v2)
# =====================================================================
# Same idea as /1v1 but with two players on each side. It runs on the team engine: the person who
# sends /2v2 is the host, 2 players join Team A and 2 join Team B (the match starts the moment the 4th
# player joins), each team picks a captain, the host picks the overs, then toss -> batting / bowling
# exactly like a normal team match (the bowler delivers by DM).
async def open_duo(ctx, chat, user):
    """Create a 2v2 lobby hosted by `user` in `chat`."""
    g = TeamGame(chat.id, host_id=user.id, host_name=user.full_name, spam_free=True,
                 chat_title=chat.title or "", duo=True)
    g.state = "mode"
    tgames[chat.id] = g
    await open_team_lobby(ctx, g)


async def duo_menu(q, ctx):
    """The 2v2 button of the /start menu."""
    chat = q.message.chat
    if chat.type == ChatType.PRIVATE:
        await q.answer("2v2 works inside groups.", show_alert=True)
        return
    blockers = running_blockers(chat.id)
    if blockers:
        await q.answer("A game is already running here.", show_alert=True)
        return
    await q.answer()
    await open_duo(ctx, chat, q.from_user)


async def duo_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/2v2 - open a 2 vs 2 lobby (2 players a side)."""
    chat, user, msg = update.effective_chat, update.effective_user, update.message
    blockers = running_blockers(chat.id, update)
    if blockers:
        await msg.reply_text(busy_text(blockers))
        return
    await open_duo(ctx, chat, user)



async def _club_impact(update: Update, g, uid: int, club: dict):
    """/impact inside a scheduled club fixture: the bench is the asker's club squad."""
    if not club["impact"]:
        await update.message.reply_text("Impact Player is OFF for club matches (the owner can turn it on in /clubsetup).")
        return
    side = team_of(g, uid)
    if not side:
        await update.message.reply_text("Only a player in this match can use /impact.")
        return
    if side in getattr(g, "impact_used", set()):
        await update.message.reply_text("Your team has already used its Impact Player.")
        return
    import club_mode
    bench = club_mode.impact_bench(g, uid)
    if not bench:
        await update.message.reply_text("No unused club squad player is available as an Impact Player.")
        return
    g.impact_pending = {"uid": uid, "side": side, "bench": [u for u, _ in bench]}
    rows = [[Btn(f"⚡ {n} IN", callback_data=f"impact:in:{g.chat_id}:{u}")] for u, n in bench]
    await update.message.reply_text("Choose your Impact Player (they will replace a teammate in the XI):",
                                    reply_markup=InlineKeyboardMarkup(rows))


IMPACT_WHO = {"out": "an Out player", "notout": "a Not-out player", "any": "any player"}


def _tour_impact_rules(g, tour):
    """Impact / Rebat settings of a tournament match: the snapshot taken at match start, else the tournament rules."""
    r = getattr(g, "impact_rules", None)
    if r:
        return r
    tr = (tour or {}).get("rules", {})
    return {"impact": bool(tr.get("impact")), "who": tr.get("impact_who", "any"),
            "max": int(tr.get("impact_max", 1)), "rebat": bool(tr.get("rebat")),
            "rebat_who": "out", "either_or": bool(tr.get("either_or"))}


def _impact_replaceable(g, side, who="any"):
    """Teammates that can be impacted out: never a batter at the crease or the captain; 'who' narrows it to
    players already dismissed ('out') or not dismissed ('notout')."""
    gone = set(g.out) | set(getattr(g, "all_out", set()))
    res = []
    for u in g.teams[side]:
        if u in (g.striker, g.non_striker) or u == g.captains.get(side):
            continue
        if who == "out" and u not in gone:
            continue
        if who == "notout" and u in gone:
            continue
        res.append(u)
    return res


def _tour_bench(g, tour, side):
    """Return all unused roster players, including saved placeholders, for the live match."""
    no = g.tour[1]
    key = "a" if side == "A" else "b"
    team_id = next((m.get(key) for m in tour.get("matches", []) if m.get("no") == no), None)
    if team_id is None or team_id not in tour.get("teams", {}):
        return []
    roster = tour["teams"][team_id].get("players", [])
    bench, seen = [], set()
    for pl in roster:
        try:
            uid = int(pl.get("uid"))
        except (TypeError, ValueError):
            continue
        if uid in g.players or uid in seen:
            continue
        seen.add(uid)
        bench.append(pl)
    return bench


def _tour_impact_check(g, tour, ir, side):
    """None when the side may start an Impact now, else the message to show."""
    used = getattr(g, "impact_count", {}).get(side, 0)
    if used >= ir["max"]:
        return ("Your team has already used its Impact Player." if ir["max"] == 1
                else f"Your team has already used all {ir['max']} Impact Players.")
    if ir["either_or"] and side in getattr(g, "rebat_teams", set()):
        return "Your team chose Rebat — with 'Either one only', Impact is no longer available."
    if not _impact_replaceable(g, side, ir["who"]):
        return (f"Right now there is no one your team can impact out — Impact works on {IMPACT_WHO[ir['who']]} "
                "(not a batter at the crease, not the captain).")
    if not _tour_bench(g, tour, side):
        return "No unused squad player is available as an Impact Player."
    return None


def _impact_out_kb(g, side, ir):
    rows = [[Btn(f"❌ OUT · {g.players[u].name}", callback_data=f"impact:o:{g.chat_id}:{u}")]
            for u in _impact_replaceable(g, side, ir["who"])]
    rows.append([Btn("✖️ Cancel", callback_data=f"impact:n:{g.chat_id}")])
    return InlineKeyboardMarkup(rows)


def _tour_of(g):
    import tournament_mode as tm
    tid = g.tour[0]
    return tm.DB["items"].get(str(tid)) or tm.DB["items"].get(tid)


async def impact_flow_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Tournament Impact: OUT list -> bench (IN) list -> confirm. Captain / vice-captain of that side only."""
    q = update.callback_query
    p = q.data.split(":")  # impact:<o|i|y|n>:<chat>:[out]:[in]
    act = p[1]
    g = tgames.get(int(p[2]))
    pend = getattr(g, "impact_pending", None) if g else None
    if not g or not pend or not pend.get("tour") or g.state not in PLAY_STATES:
        await q.answer("Impact selection expired.", show_alert=True); return
    side = pend["side"]
    if not is_lead(g, side, q.from_user.id):
        await q.answer("Only the captain or vice-captain can do this.", show_alert=True); return
    if act == "n":
        g.impact_pending = None
        await q.answer("Cancelled.")
        await q.message.edit_text("❌ <b>Impact cancelled</b>", parse_mode=HTML); return
    tour = _tour_of(g)
    ir = _tour_impact_rules(g, tour)
    err = _tour_impact_check(g, tour, ir, side)
    if err:
        g.impact_pending = None
        await q.answer(err, show_alert=True); return
    if act == "o":  # step 2: pick who comes IN
        out_u = int(p[3])
        if out_u not in _impact_replaceable(g, side, ir["who"]):
            await q.answer("That player can't be impacted out now.", show_alert=True); return
        bench = _tour_bench(g, tour, side)
        rows = [[Btn(f"⚡ IN · {pl.get('name', 'Player')}",
                                      callback_data=f"impact:i:{g.chat_id}:{out_u}:{int(pl['uid'])}")] for pl in bench]
        rows.append([Btn("⬅️ Back", callback_data=f"impact:b:{g.chat_id}"),
                     Btn("✖️ Cancel", callback_data=f"impact:n:{g.chat_id}")])
        await q.answer()
        await q.message.edit_text(_imp_card("SELECT", side, out=g.players[out_u].name,
                                            step="🔼 <b>Step 2/3</b> · Who comes IN?",
                                            foot="squad players not in the playing XI"),
                                  reply_markup=InlineKeyboardMarkup(rows), parse_mode=HTML)
        return
    if act == "b":  # back to the OUT list
        await q.answer()
        await q.message.edit_text(_imp_card("SELECT", side, step="🔻 <b>Step 1/3</b> · Who is going OUT?",
                                            foot="batters at the crease &amp; captain are protected"),
                                  reply_markup=_impact_out_kb(g, side, ir), parse_mode=HTML)
        return
    out_u, in_u = int(p[3]), int(p[4])
    if out_u not in _impact_replaceable(g, side, ir["who"]) or in_u in g.players \
            or in_u not in [int(x["uid"]) for x in _tour_bench(g, tour, side)]:
        await q.answer("Invalid substitution.", show_alert=True); return
    in_name = next(x.get("name", "Impact Player") for x in _tour_bench(g, tour, side) if int(x["uid"]) == in_u)
    if act == "i":  # step 3: confirm
        rows = [[Btn("✅ Confirm Impact", callback_data=f"impact:y:{g.chat_id}:{out_u}:{in_u}")],
                [Btn("⬅️ Back", callback_data=f"impact:o:{g.chat_id}:{out_u}"),
                 Btn("✖️ Cancel", callback_data=f"impact:n:{g.chat_id}")]]
        await q.answer()
        await q.message.edit_text(_imp_card("CONFIRM", side, step="✅ <b>Step 3/3</b> · Confirm the substitution?",
                                            inn=in_name, out=g.players[out_u].name),
                                  reply_markup=InlineKeyboardMarkup(rows), parse_mode=HTML)
        return
    # act == "y": do it
    g.teams[side][g.teams[side].index(out_u)] = in_u
    ok = (await dm_ready(ctx, in_u, "⚡ You are the Impact Player in the live match!")) if in_u > 0 else False
    impact_wkt_bonus(g, side, out_u)
    g.players[in_u] = Player(in_u, in_name, batted=False, dm_ok=ok)
    g.players[out_u].batted = True
    ug_add(in_u, g.chat_id)  # so the new player's DM deliveries are found
    g.impact_used = getattr(g, "impact_used", set()); g.impact_used.add(side)
    g.impact_count = getattr(g, "impact_count", {}); g.impact_count[side] = g.impact_count.get(side, 0) + 1
    g.impact_pending = None
    await q.answer("Impact substitution completed!")
    await q.message.edit_text(_imp_card("SUBSTITUTION DONE", side, inn=in_name, out=g.players[out_u].name,
                                        step=f"🏏 Impact used <b>{g.impact_count[side]}/{ir['max']}</b>"),
                              parse_mode=HTML)



TEAM_IMPACT_MAX = 2  # Impact Players per team in a normal team match


IMP_LINE = "━━━━━━━━━━━━━━━━━━"


def _imp_card(title: str, side: str, step: str = "", inn: str = "", out: str = "", foot: str = "") -> str:
    """Premium-looking Impact card used by the whole Impact flow."""
    rows = [f"⚡ <b>IMPACT PLAYER</b> · {html.escape(title)}", IMP_LINE]
    if out:
        rows.append(f"🔴 <b>OUT</b>  ›  {html.escape(out)}")
    if inn:
        rows.append(f"🟢 <b>IN</b>   ›  {html.escape(inn)}")
    if out or inn:
        rows.append(IMP_LINE)
    if step:
        rows.append(step)
    if foot:
        rows.append(f"<i>{foot}</i>")
    return "\n".join(rows)


async def _team_impact(update: Update, g, uid: int):
    """Normal team match: the captain replies to ANY group member's message with /impact -> pick who goes OUT -> confirm."""
    msg = update.message
    side = team_of(g, uid)
    if not side or not is_lead(g, side, uid):
        await msg.reply_text("🚫 <b>Impact</b> · only a team captain can use /impact.", parse_mode=HTML)
        return
    tgt = _reply_target(update)
    if not tgt:
        await msg.reply_text("⚡ <b>Impact Player</b>\n💬 Reply to the player's message with /impact to bring them in.", parse_mode=HTML)
        return
    if tgt.id in g.players:
        await msg.reply_text(f"🚫 <b>{html.escape(tgt.full_name)}</b> is already playing in this match. Reply to someone who isn't.", parse_mode=HTML)
        return
    if getattr(g, "impact_count", {}).get(side, 0) >= TEAM_IMPACT_MAX:
        await msg.reply_text(f"🚫 <b>Impact</b> · your team has used all {TEAM_IMPACT_MAX} Impact Players.", parse_mode=HTML)
        return
    if not _impact_replaceable(g, side, "any"):
        await msg.reply_text("🚫 <b>Impact</b> · no one can be impacted out right now (batters at the crease and the captain are protected).", parse_mode=HTML)
        return
    g.impact_pending = {"uid": uid, "side": side, "bench": [tgt.id], "team": True,
                        "in": tgt.id, "in_name": tgt.full_name}
    rows = [[Btn(f"❌ OUT · {g.players[u].name}", callback_data=f"impact:to:{g.chat_id}:{u}")]
            for u in _impact_replaceable(g, side, "any")]
    rows.append([Btn("✖️ Cancel", callback_data=f"impact:tn:{g.chat_id}")])
    used = getattr(g, "impact_count", {}).get(side, 0)
    await msg.reply_text(_imp_card("SELECT", side, inn=tgt.full_name,
                                   step="🔻 <b>Step 1/2</b> · Who is going OUT?",
                                   foot=f"Impact used {used}/{TEAM_IMPACT_MAX} · batters at the crease &amp; captain are protected"),
                         reply_markup=InlineKeyboardMarkup(rows), parse_mode=HTML)


async def impact_team_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    p = q.data.split(":")  # impact:<to|ty|tn>:<chat>:[out]
    act = p[1]
    g = tgames.get(int(p[2]))
    pend = getattr(g, "impact_pending", None) if g else None
    if not g or not pend or not pend.get("team") or g.state not in PLAY_STATES:
        await q.answer("Impact selection expired.", show_alert=True); return
    side = pend["side"]
    if not is_lead(g, side, q.from_user.id):
        await q.answer("Only the captain can do this.", show_alert=True); return
    if act == "tn":
        g.impact_pending = None
        await q.answer("Cancelled.")
        await q.message.edit_text("❌ <b>Impact cancelled</b>", parse_mode=HTML); return
    in_u, in_name = pend["in"], pend["in_name"]
    out_u = int(p[3])
    if in_u in g.players or out_u not in _impact_replaceable(g, side, "any") \
            or getattr(g, "impact_count", {}).get(side, 0) >= TEAM_IMPACT_MAX:
        g.impact_pending = None
        await q.answer("Invalid substitution.", show_alert=True); return
    if act == "to":  # step 2: confirm
        rows = [[Btn("✅ Confirm Impact", callback_data=f"impact:ty:{g.chat_id}:{out_u}")],
                [Btn("✖️ Cancel", callback_data=f"impact:tn:{g.chat_id}")]]
        await q.answer()
        await q.message.edit_text(_imp_card("CONFIRM", side, step="✅ <b>Step 2/2</b> · Confirm the substitution?",
                                            inn=in_name, out=g.players[out_u].name),
                                  reply_markup=InlineKeyboardMarkup(rows), parse_mode=HTML)
        return
    g.teams[side][g.teams[side].index(out_u)] = in_u
    ok = (await dm_ready(ctx, in_u, "⚡ You are the Impact Player in the live match!")) if in_u > 0 else False
    impact_wkt_bonus(g, side, out_u)
    g.players[in_u] = Player(in_u, in_name, batted=False, dm_ok=ok)
    g.players[out_u].batted = True
    ug_add(in_u, g.chat_id)
    g.impact_count = getattr(g, "impact_count", {}); g.impact_count[side] = g.impact_count.get(side, 0) + 1
    g.impact_pending = None
    await q.answer("Impact substitution completed!")
    await q.message.edit_text(_imp_card("SUBSTITUTION DONE", side, inn=in_name, out=g.players[out_u].name,
                                        step=f"🏏 {tname(side)} · Impact used <b>{g.impact_count[side]}/{TEAM_IMPACT_MAX}</b>"),
                              parse_mode=HTML)
    if in_u > 0 and not ok:
        await ctx.bot.send_message(g.chat_id, f"{html.escape(in_name)}, start the bot in DM so you can bat/bowl.",
                                   reply_markup=start_dm_kb(ctx), parse_mode=HTML)
    elif in_u <= 0:
        await ctx.bot.send_message(g.chat_id, f"⚠️ {html.escape(in_name)} is a saved placeholder entry. Management must link this roster entry to a real Telegram account before the player can receive match actions.")


async def impact_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    g = tgames.get(update.effective_chat.id)
    uid = update.effective_user.id
    club = _club_rules(g) if g else None
    if not g or g.state not in PLAY_STATES:
        await update.message.reply_text("/impact is available only in a live team match.")
        return
    if g.so:
        await update.message.reply_text("⚡ /impact can't be used during a Super Over.")
        return
    if club:
        await _club_impact(update, g, uid, club)
        return
    if not g.tour:
        await _team_impact(update, g, uid)
        return
    try:
        import tournament_mode as tm
        tid, no = g.tour
        tour = tm.DB["items"].get(str(tid)) or tm.DB["items"].get(tid)
        ir = _tour_impact_rules(g, tour)
        if not tour or not ir["impact"]:
            await update.message.reply_text("Impact Player is OFF for this tournament.")
            return
        side = team_of(g, uid)
        if not side or not is_lead(g, side, uid):
            await update.message.reply_text("Only the captain or vice-captain can use /impact.")
            return
        err = _tour_impact_check(g, tour, ir, side)
        if err:
            await update.message.reply_text(err)
            return
        g.impact_pending = {"uid": uid, "side": side, "bench": [], "tour": True}
        await update.message.reply_text(_imp_card("SELECT", side, step="🔻 <b>Step 1/3</b> · Who is going OUT?",
                                                  foot="batters at the crease &amp; captain are protected"),
                                        reply_markup=_impact_out_kb(g, side, ir), parse_mode=HTML)
    except Exception as e:
        logging.getLogger("cricket").exception("impact command failed")
        await update.message.reply_text("Could not open Impact Player selection. Please try again.")

async def rebat_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    g = tgames.get(update.effective_chat.id)
    club = _club_rules(g) if g else None
    if not g or g.state not in PLAY_STATES:
        await update.message.reply_text("/rebat works only during a live team match.")
        return
    if g.so:
        await update.message.reply_text("🔁 /rebat can't be used during a Super Over.")
        return
    try:
        tour, no = None, None
        if g.tour:
            import tournament_mode as tm
            tid, no = g.tour
            tour = tm.DB["items"].get(str(tid)) or tm.DB["items"].get(tid)
            ir = _tour_impact_rules(g, tour)
            if not tour or not ir["rebat"]:
                await update.message.reply_text("Rebat is OFF for this tournament.")
                return
            if ir["either_or"] and getattr(g, "impact_count", {}).get(g.bat, 0) > 0:
                await update.message.reply_text("Your team used Impact — with 'Either one only', Rebat is no longer available.")
                return
        elif club and not club["rebat"]:  # normal team match: Rebat is always allowed
            await update.message.reply_text("Rebat is OFF for club matches (the owner can turn it on in /clubsetup).")
            return
        if update.effective_user.id != g.host_id and not tour_host_ok(g, update.effective_user.id) \
                and not is_lead(g, g.bat, update.effective_user.id):
            await update.message.reply_text("Only the host, the batting captain or the vice-captain can grant a Rebat.")
            return
        target = None
        raw = ctx.args[0].lstrip("@") if ctx.args else ""
        if raw.isdigit():  # squad number as shown by /batting (a full user ID also works)
            n, squad = int(raw), g.teams[g.bat]
            target = squad[n - 1] if 1 <= n <= len(squad) else n
        elif raw:
            for pl in g.players.values():
                if pl.name.casefold() == raw.casefold(): target = pl.uid; break
            team_key = "a" if g.bat == "A" else "b"
            match = next((m for m in tour["matches"] if m.get("no") == no), None) if tour else None
            if match:
                for pl in tour["teams"][match[team_key]]["players"]:
                    if str(pl.get("username", "")).lstrip("@").casefold() == raw.casefold(): target = int(pl["uid"])
        if target is None:  # reply, tapped name or @username (normal matches have no squad list to search)
            found, _ = find_target(update.message, ctx.args)
            target = found[0] if found else None
        if target not in g.out or target not in g.players or team_of(g, target) != g.bat:
            await update.message.reply_text("Rebat is only for an OUT player. Reply to a dismissed batter, or use /rebat @Username or /rebat <number from /batting>.")
            return
        if getattr(g, "rebat_used", set()) and target in g.rebat_used:
            await update.message.reply_text("This batter has already used their Rebat.")
            return
        g.out.remove(target); g.wkts = max(0, g.wkts - 1)
        g.players[target].zero_run = 0
        g.rebat_used = getattr(g, "rebat_used", set()); g.rebat_used.add(target)
        if g.tour:
            g.rebat_teams = getattr(g, "rebat_teams", set()); g.rebat_teams.add(g.bat)
        if g.striker is None: g.striker = target
        elif g.non_striker is None: g.non_striker = target
        else:
            await update.message.reply_text("Both batting positions are occupied; Rebat cannot be inserted right now.")
            g.out.add(target); g.wkts += 1; return
        await update.message.reply_text(f"🔁 {g.players[target].name} gets a Rebat! They resume on {g.players[target].runs} runs.")
        await advance(ctx, g)
    except Exception:
        logging.getLogger("cricket").exception("rebat command failed")
        await update.message.reply_text("Could not process Rebat. Please try again.")

async def impact_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; parts = q.data.split(":")
    g = tgames.get(int(parts[2]))
    if not g or not getattr(g, "impact_pending", None):
        await q.answer("Impact selection expired.", show_alert=True); return
    pending = g.impact_pending
    if q.from_user.id != pending["uid"]:
        await q.answer("Only the player who opened Impact can select.", show_alert=True); return
    incoming = int(parts[3])
    if incoming not in pending["bench"]:
        await q.answer("That player is not eligible.", show_alert=True); return
    side = pending["side"]
    who = "any"
    if g.tour:
        import tournament_mode as tm
        _tid = g.tour[0]; _t = tm.DB["items"].get(str(_tid)) or tm.DB["items"].get(_tid)
        who = _tour_impact_rules(g, _t)["who"]
    replaceable = _impact_replaceable(g, side, who)
    if not replaceable:
        await q.answer(f"No one can be replaced right now — Impact works on {IMPACT_WHO[who]} "
                       "(batters at the crease and the captain are protected).", show_alert=True); return
    rows = [[Btn(f"OUT · {g.players[u].name}", callback_data=f"impact:out:{g.chat_id}:{incoming}:{u}")] for u in replaceable]
    await q.answer(); await q.message.edit_text("Choose the teammate to impact OUT:", reply_markup=InlineKeyboardMarkup(rows))

async def impact_out_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q=update.callback_query; p=q.data.split(":"); g=tgames.get(int(p[2]))
    if not g or not getattr(g,"impact_pending",None) or q.from_user.id != g.impact_pending["uid"]:
        await q.answer("Selection expired.",show_alert=True); return
    incoming, outgoing=int(p[3]),int(p[4]); side=g.impact_pending["side"]
    if outgoing not in g.teams[side] or incoming in g.players:
        await q.answer("Invalid substitution.",show_alert=True); return
    if g.tour:
        import tournament_mode as tm
        tid,no=g.tour; tour=tm.DB["items"].get(str(tid)) or tm.DB["items"].get(tid)
        _ir=_tour_impact_rules(g,tour)
        if outgoing not in _impact_replaceable(g,side,_ir["who"]):
            await q.answer(f"Impact works on {IMPACT_WHO[_ir['who']]} only.",show_alert=True); return
        if getattr(g,"impact_count",{}).get(side,0) >= _ir["max"]:
            await q.answer("Your team has no Impact Player left.",show_alert=True); return
        match=next(m for m in tour["matches"] if m.get("no")==no); key="a" if side=="A" else "b"
        pl=next(x for x in tour["teams"][match[key]]["players"] if int(x["uid"])==incoming)
        pname=pl.get("name","Impact Player")
    else:  # club fixture
        import club_mode
        pname=club_mode.member_name(incoming) or "Impact Player"
    g.teams[side][g.teams[side].index(outgoing)]=incoming
    impact_wkt_bonus(g, side, outgoing)
    g.players[incoming]=Player(incoming,pname,batted=False,dm_ok=False)
    g.players[outgoing].batted=True; g.impact_used=getattr(g,"impact_used",set());g.impact_used.add(side);g.impact_pending=None
    if g.tour:
        g.impact_count=getattr(g,"impact_count",{}); g.impact_count[side]=g.impact_count.get(side,0)+1
    await B.dm_ready(ctx,incoming,"⚡ You are the Impact Player in the live match!")
    await q.answer("Impact substitution completed!");await q.message.edit_text(f"⚡ {g.players[incoming].name} IN · {g.players[outgoing].name} OUT")

async def team_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    chat_id, user = q.message.chat_id, q.from_user
    parts = q.data.split(":")
    act = parts[1]

    if act == "again":
        if chat_id in games or chat_id in tgames:
            await q.answer("A game is already running here.", show_alert=True)
            return
        tgames[chat_id] = TeamGame(chat_id, chat_title=q.message.chat.title or "")
        await q.answer()
        await say(ctx, chat_id, HOST_TEXT, HOST_KB)
        return

    if act == "again2":  # Play Again after a 2v2
        if chat_id in games or chat_id in tgames:
            await q.answer("A game is already running here.", show_alert=True)
            return
        await q.answer()
        await open_duo(ctx, q.message.chat, user)
        return

    g = tgames.get(chat_id)
    if not g:
        await q.answer("This match has ended.", show_alert=True)
        return

    if act == "host":
        if g.state != "host":
            await q.answer("This match already has a host.", show_alert=True)
            return
        g.host_id, g.host_name, g.state = user.id, user.full_name, "mode"
        await q.answer()
        await edit_any(q.message,
                       f"👑 <b>HOST:</b> {link(user.id, user.full_name)}\n{LINE}\n"
                       f"{TFMT_TEXT}\n\nSelect the match mode 👇", reply_markup=TFMT_KB)

    elif act == "drs":
        w = g.__dict__.get("drs_wait")
        if not w or w["fut"].done():
            await q.answer("This review is already closed.", show_alert=True)
            return
        if user.id not in w["uids"]:
            await q.answer("Only the dismissed batter or their captain can decide.", show_alert=True)
            return
        await q.answer()
        w["fut"].set_result(parts[2] == "take")

    elif act == "cancel":
        if g.state != "host":
            await q.answer("Too late to cancel here. Admins can use /endgame.", show_alert=True)
            return
        cleanup_team(ctx, g)
        await q.answer()
        await edit_any(q.message, "❌ Match cancelled.")

    elif act == "ov":  # the host taps the match length
        if g.state != "overs":
            await q.answer("The match length is already set.", show_alert=True)
            return
        if not is_match_host(g, user.id):
            await q.answer("Only the host can choose the overs.", show_alert=True)
            return
        pick = parts[2] if len(parts) > 2 else ""
        if pick == "test":
            g.test, g.overs = True, 0
            g.real = g.rain_on = g.drink_on = False
        elif pick.isdigit() and 1 <= int(pick) <= MAX_OVERS:
            g.overs, g.test = int(pick), False
        else:
            await q.answer()
            return
        await q.answer()
        await edit_any(q.message, f"✅ {link(user.id, user.full_name)} selected "
                                  + ("a <b>Test match</b>." if g.test else
                                     f"<b>{g.overs}</b> over{'s' if g.overs != 1 else ''} a side."))
        if g.test:
            await say(ctx, g.chat_id, test_rules_text())
        await begin_toss(ctx, g)

    elif act in ("back", "gm", "fmt", "fmtback", "rl"):
        if g.state != "mode" or user.id != g.host_id:
            await q.answer("Only the host can use these buttons.", show_alert=True)
            return
        await q.answer()
        if act == "back":
            g.host_id, g.host_name, g.state = None, "", "host"
            g.test = g.real = g.rain_on = g.drink_on = False
            await edit_any(q.message, HOST_TEXT, reply_markup=HOST_KB)
        elif act == "fmtback":
            await edit_any(q.message,
                           f"👑 <b>HOST:</b> {link(g.host_id, g.host_name)}\n{LINE}\n"
                           f"{TFMT_TEXT}\n\nSelect the match mode 👇", reply_markup=TFMT_KB)
        elif act == "fmt":
            g.real = parts[2] == "real"
            g.test = parts[2] == "test"
            g.rain_on = g.drink_on = False
            g.overs = 0
            if g.real:  # Real Cricket: choose the extras first, then the gameplay mode
                await edit_any(q.message, real_opts_text(g), reply_markup=real_opts_kb(g))
            else:
                await edit_any(q.message,
                               f"👑 <b>HOST:</b> {link(g.host_id, g.host_name)}\n"
                               f"{'🧪 Test Match Mode' if g.test else '🏏 Normal Mode'}\n{LINE}\n"
                               "Select gameplay mode 👇", reply_markup=TMODE_KB)
        elif act == "rl":
            if not g.real:
                return
            sub = parts[2] if len(parts) > 2 else ""
            if sub == "go":
                await edit_any(q.message,
                               f"👑 <b>HOST:</b> {link(g.host_id, g.host_name)}\n{real_tag(g)}\n{LINE}\n"
                               "Select gameplay mode 👇", reply_markup=TMODE_KB)
            else:
                if sub == "rain":
                    g.rain_on = not g.rain_on
                elif sub == "drink":
                    g.drink_on = not g.drink_on
                await edit_any(q.message, real_opts_text(g), reply_markup=real_opts_kb(g))
        else:
            g.spam_free = parts[2] == "spam"
            await edit_any(q.message, slots_text(g), reply_markup=SLOTS_KB)

    elif act in ("slots", "menu"):
        if g.state != "mode" or user.id != g.host_id:
            await q.answer("Only the host can use these buttons.", show_alert=True)
            return
        await q.answer()
        g.state = "lobby" if act == "slots" else "closed"  # a double tap can't open two lobbies
        try:
            await q.message.delete()
        except Exception:
            pass
        if act == "slots":
            await open_team_lobby(ctx, g)
        else:
            cleanup_team(ctx, g)
            await say_media(ctx, chat_id, "group_welcome", WELCOME, menu_kb(user.id))

    elif act == "start":  # the lobby's Start Match button
        if g.state != "lobby":
            await q.answer("Registration isn't open.", show_alert=True)
            return
        if not is_match_host(g, user.id):
            await q.answer("Only the host can start the match.", show_alert=True)
            return
        if min(len(g.teams["A"]), len(g.teams["B"])) < MIN_TEAM:
            await q.answer(f"Need at least {MIN_TEAM} players on each side.", show_alert=True)
            return
        await q.answer()
        await lock_teams(ctx, g)

    elif act == "join":
        side = parts[2]
        if g.state != "lobby":
            await q.answer("Registration isn't open.", show_alert=True)
            return
        cur = team_of(g, user.id)
        if cur:
            await q.answer()
            await say(ctx, chat_id, f"⚠️ {link(user.id, user.full_name)}: You are already in "
                                    f"{tname(cur)}. Use Leave Lobby first to switch sides.")
            return
        if len(g.teams[side]) >= _cap(g):
            await q.answer(f"{tname(side)} is full.", show_alert=True)
            return
        await q.answer()
        text, kb = await place(ctx, g, user.id, user.full_name, side)
        await say(ctx, chat_id, text, kb)  # kb: Start button, if they haven't opened the bot yet
        await refresh_lobby(ctx, g)
        if g.duo and g.state == "lobby" and len(g.teams["A"]) == 2 and len(g.teams["B"]) == 2:
            await say_tmp(ctx, chat_id, "✅ <b>2v2 is full!</b> Locking the teams...", tag="lobbywarn")
            await lock_teams(ctx, g)  # all 4 players are in: no need to wait for the timer

    elif act == "leave":
        if g.state != "lobby":
            await q.answer("You can't leave once registration has closed.", show_alert=True)
            return
        side = team_of(g, user.id)
        if not side:
            await q.answer("You haven't joined a team.", show_alert=True)
            return
        g.teams[side].remove(user.id)
        g.players.pop(user.id, None)
        ug_drop(user.id, chat_id)
        await q.answer("You left the lobby.")
        await refresh_lobby(ctx, g)

    elif act == "hv":
        side = team_of(g, user.id)
        if not g.hv:
            await q.answer("This vote has ended.", show_alert=True)
            return
        if not side:
            await q.answer("Only players in the match can vote.", show_alert=True)
            return
        if user.id in g.hv["votes"][side]:
            await q.answer("You've already voted.", show_alert=True)
            return
        g.hv["votes"][side].add(user.id)
        await q.answer("Vote counted ✅")
        v = g.hv
        if all(len(v["votes"][t]) >= HOST_VOTES for t in "AB"):
            await edit_any(q.message, "✅ <b>Vote passed.</b>")
            await set_host(ctx, g, v["uid"], v["name"])
        else:
            await edit_any(q.message, hv_text(g), reply_markup=HV_KB)

    elif act == "toss":
        if g.state != "toss_call":
            await q.answer("The toss isn't open.", show_alert=True)
            return
        if user.id != g.captains[g.toss_caller]:
            await q.answer(f"Only the {tname(g.toss_caller)} captain calls the toss.", show_alert=True)
            return
        await q.answer()
        await toss_flip(ctx, g, parts[2])

    elif act == "opt":
        if g.state != "toss_choice":
            await q.answer("There's no toss decision to make.", show_alert=True)
            return
        if user.id != g.captains[g.toss_winner]:
            await q.answer(f"Only the {tname(g.toss_winner)} captain chooses.", show_alert=True)
            return
        await q.answer()
        await toss_decide(ctx, g, parts[2])

    elif act == "cap":
        side = parts[2]
        if g.state != "captains":
            await q.answer("Captain selection isn't open.", show_alert=True)
            return
        if team_of(g, user.id) != side:
            await q.answer(f"Only {tname(side)} players can pick its captain.", show_alert=True)
            return
        if side in g.captains:
            await q.answer(f"{tname(side)} already has a captain.", show_alert=True)
            return
        await q.answer("You are the captain 🧢")
        await lock_captain(ctx, g, side, user.id)
        if len(g.captains) == 2:
            await after_captains(ctx, g)


# ---------- registration ----------
def side_letter(side: str) -> str:
    return "🅰️" if side == "A" else "🅱️"


def join_text(uid: int, name: str, side: str, n: int, by_host=False) -> str:
    verb = "was added to" if by_host else "joined"
    return f"🙋 {link(uid, name)} {verb} {side_letter(side)} Team {side} - {n} player{'s' if n != 1 else ''}."


def slots_text(g) -> str:
    rules = "Test Match Mode" if g.test else "Real Cricket Mode" if g.real else "Normal Mode"
    if g.spam_free:
        rules += " · Spam-Free"
    return (f"👑 <b>LOBBY HOST:</b> {link(g.host_id, g.host_name)}\n🏏 <b>Rules:</b> {rules}\n\n"
            "Click below to open the team slots.")


def captain_text(g) -> str:
    out = ["🧢 <b>CAPTAIN SELECTION</b>",
           "👉 <i>Choose a captain to lead your team. The match moves on once both sides lock a leader.</i>"]
    for side in "AB":
        rows = [f"  {i}. {nm(g.players[u])}{' 🧢' if g.captains.get(side) == u else ''}"
                for i, u in enumerate(g.teams[side], 1)]
        out.append(f"\n{side_letter(side)} <b>Team {side}:</b>\n" + "\n".join(rows))
    return "\n".join(out)


async def lock_captain(ctx, g, side: str, uid: int):
    """Saves a captain and adds the cap to the Captain Selection message (no extra message)."""
    g.captains[side] = uid
    mid = g.__dict__.get("cap_msg")
    if not mid:
        return
    left = [b for b in CAP_KB.inline_keyboard[0] if b.callback_data[-1] not in g.captains]
    kb = Markup([left]) if left else None
    text = captain_text(g)
    for fn, key in ((ctx.bot.edit_message_text, "text"), (ctx.bot.edit_message_caption, "caption")):
        try:
            await _retry(fn, chat_id=g.chat_id, message_id=mid, reply_markup=kb, parse_mode=HTML, **{key: text})
            return
        except TelegramError:
            continue


async def place(ctx, g: TeamGame, uid: int, name: str, side: str, by_host=False):
    """Put a player into a team (moving them if needed). Returns (text, keyboard)."""
    for t in "AB":
        if uid in g.teams[t]:
            g.teams[t].remove(uid)
    p = g.players.get(uid)
    if not p:
        p = g.players[uid] = Player(uid, name, batted=False, dm_ok=False)
    p.name = name
    if not p.dm_ok:
        p.dm_ok = await dm_ready(
            ctx, uid, f"✅ You're in {tname(side)}. I'll DM you here if you're picked to bowl.")
    g.teams[side].append(uid)
    ug_add(uid, g.chat_id)
    n = len(g.teams[side])
    text = join_text(uid, name, side, n, by_host)
    kb = None
    if not p.dm_ok:
        text += "\n⚠️ Tap below and press <b>Start</b> so I can DM you if you're picked to bowl."
        kb = start_dm_kb(ctx)
    return text, kb


def team_lobby_text(g: TeamGame) -> str:
    """The registration message: rules, time left and both teams as they fill up."""
    end = g.__dict__.get("lobby_end") or (time.time() + TEAM_LOBBY_SECONDS)
    left = max(0, int(end - time.time()))
    cap = _cap(g)
    head = "⚔️ 2V2 REGISTRATION IS OPEN" if g.duo else "✅ TEAM REGISTRATION IS OPEN"
    size = ("👥 <b>2 players</b> per side · the match starts as soon as all 4 have joined\n" if g.duo
            else f"👥 Minimum <b>{MIN_TEAM} players</b> per side\n")
    parts = [f"<b>『 {head} 』</b>\n{LINE}\n"
             f"⏳ Lobby closes in <b>{fmt_secs(left) or '0 seconds'}</b>\n"
             + size
             + ("🧪 Format: <b>Test Match</b> (2 innings a side, no over limit)\n" if g.test else "")
             + (real_tag(g) + "\n" if g.real else "")]
    for side in "AB":
        rows = [f"{i}. {link(u, g.players[u].name[:22])}" for i, u in enumerate(g.teams[side], 1) if u in g.players]
        parts.append(f"\n{ICON[side]} <b>TEAM {side}</b> · {len(g.teams[side])}/{cap}\n"
                     f"<blockquote>{chr(10).join(rows) if rows else '—'}</blockquote>")
    parts.append("<i>Tap a team to join. Switched sides? Hit 🚪 Leave Lobby and pick again before the lock!</i> 👇")
    return "".join(parts)


async def refresh_lobby(ctx, g: TeamGame):
    """Edit the registration message so it always lists the players of Team A and Team B.
    Several quick joins are merged into one edit, so Telegram's rate limit is never hit."""
    if g.state != "lobby" or not g.reg_msg:
        return
    g.__dict__["lb_dirty"] = True
    if g.__dict__.get("lb_busy"):
        return
    g.__dict__["lb_busy"] = True
    try:
        while g.__dict__.get("lb_dirty") and g.state == "lobby":
            g.__dict__["lb_dirty"] = False
            text = team_lobby_text(g)
            for fn, key in ((ctx.bot.edit_message_text, "text"), (ctx.bot.edit_message_caption, "caption")):
                try:
                    await fn(chat_id=g.chat_id, message_id=g.reg_msg, reply_markup=TEAM_KB, parse_mode=HTML, **{key: text})
                    break
                except BadRequest as e:
                    if "not modified" in str(e).lower():
                        break  # already up to date
                except RetryAfter as e:
                    await asyncio.sleep(min(float(getattr(e, "retry_after", 2)) + 0.5, 10))
                    g.__dict__["lb_dirty"] = True
                    break
                except TelegramError:
                    break
            await asyncio.sleep(1.0)
    finally:
        g.__dict__["lb_busy"] = False


async def open_team_lobby(ctx, g: TeamGame):
    g.state = "lobby"
    cancel_jobs(ctx, f"tlobby:{g.chat_id}")
    g.__dict__["lobby_end"] = time.time() + TEAM_LOBBY_SECONDS
    old = take_setup(g)
    m = await say_media(ctx, g.chat_id, "duo" if (g.duo and MEDIA.get("duo")) else "team_lobby",
                        team_lobby_text(g), TEAM_KB)
    g.reg_msg = m.message_id
    drop_setup(ctx, g.chat_id, old)
    try:
        await ctx.bot.pin_chat_message(g.chat_id, m.message_id, disable_notification=True)
    except Exception:
        pass
    ctx.job_queue.run_once(t_lobby_lock, TEAM_LOBBY_SECONDS, data=g.chat_id,
                           name=f"tlobby:{g.chat_id}")
    for left in LOBBY_WARN:
        ctx.job_queue.run_once(t_lobby_warn, TEAM_LOBBY_SECONDS - left,
                               data=(g.chat_id, left), name=f"tlobby:{g.chat_id}")


async def t_lobby_warn(ctx):
    chat_id, left = ctx.job.data
    g = tgames.get(chat_id)
    if g and g.state == "lobby":
        await sweep(ctx, chat_id, "lobbywarn")  # only the newest countdown stays on screen
        await say_tmp(ctx, chat_id, LOBBY_WARN[left], tag="lobbywarn")


async def t_lobby_lock(ctx):
    g = tgames.get(ctx.job.data)
    if g and g.state == "lobby":
        await lock_teams(ctx, g)


async def lock_teams(ctx, g: TeamGame):
    await sweep(ctx, g.chat_id)
    cancel_jobs(ctx, f"tlobby:{g.chat_id}")
    a, b = len(g.teams["A"]), len(g.teams["B"])
    if a < MIN_TEAM or b < MIN_TEAM:
        g.state = "closed"
        await unpin_reg(ctx, g)
        await say(ctx, g.chat_id,
                  f"<b>『 ⚠️ REGISTRATION CLOSED 』</b>\n{LINE}\n"
                  f"{tname('A')} — {a}\n{tname('B')} — {b}\n\n"
                  f"❌ Not enough players on both sides yet.\n"
                  f"👑 {link(g.host_id, g.host_name)}: use <code>/add A</code> or "
                  f"<code>/add B</code>, or /rejointeams to reopen registration.")
        return
    await start_captains(ctx, g)


async def start_captains(ctx, g: TeamGame):
    g.state, g.captains = "captains", {}
    old = take_setup(g)
    text = captain_text(g)
    plain = html.unescape(re.sub(r"<[^>]+>", "", text))
    send = say_media if len(plain) <= 1000 else (lambda c, chat, _k, t, kb: say(c, chat, t, kb))
    m = await send(ctx, g.chat_id, "captain", text, CAP_KB)
    g.__dict__["cap_msg"] = m.message_id
    await unpin_reg(ctx, g)
    drop_setup(ctx, g.chat_id, old)
    ctx.job_queue.run_once(t_cap_timeout, CAPTAIN_SECONDS, data=g.chat_id,
                           name=f"tcap:{g.chat_id}")


async def t_cap_timeout(ctx):
    g = tgames.get(ctx.job.data)
    if not g or g.state != "captains":
        return
    for t in "AB":
        if t not in g.captains:
            uid = random.choice(g.teams[t])
            await lock_captain(ctx, g, t, uid)
    await after_captains(ctx, g)


def overs_kb(real: bool = False):
    """Buttons 1..MAX_OVERS (5 per row) + a Test match button (not in Real Cricket mode)."""
    btns = [Btn(str(n), callback_data=f"t:ov:{n}") for n in range(1, MAX_OVERS + 1)]
    rows = [btns[i:i + 5] for i in range(0, len(btns), 5)]
    if not real:
        rows.append([Btn("🏆 Test Match", callback_data="t:ov:test")])
    return Markup(rows)


async def after_captains(ctx, g: TeamGame):
    if g.state != "captains":
        return
    cancel_jobs(ctx, f"tcap:{g.chat_id}")
    g.state = "overs"
    club = _club_rules(g)
    if club:  # scheduled club fixture: the match length comes from /clubsetup
        g.test = False
        g.overs = club["overs"]
        await say(ctx, g.chat_id,
                  f"📜 <b>CLUB MATCH RULES</b>\n{LINE}\n"
                  f"🎯 <b>{club['overs']}</b> over{'s' if club['overs'] != 1 else ''} a side · "
                  f"👥 up to <b>{club['playing']}</b> players a side\n"
                  f"⚡ Impact Player {'ON' if club['impact'] else 'OFF'} · 🔁 Re-bat {'ON' if club['rebat'] else 'OFF'}")
    if g.overs or g.test:  # the format was chosen in the mode menu, or the host already ran /setover
        if g.test:
            await say(ctx, g.chat_id, test_rules_text())
        await begin_toss(ctx, g)
        return
    old = take_setup(g)
    await say(ctx, g.chat_id,
              f"👑 {link(g.host_id, g.host_name)}, select the match length 👇\n"
              f"⏳ Defaults to 2 overs in {OVERS_SECONDS}s.", overs_kb(g.real or g.duo))
    drop_setup(ctx, g.chat_id, old)
    ctx.job_queue.run_once(t_over_default, OVERS_SECONDS, data=g.chat_id,
                           name=f"tover:{g.chat_id}")


async def t_over_default(ctx):
    g = tgames.get(ctx.job.data)
    if g and g.state == "overs":
        g.overs = 2
        await say(ctx, g.chat_id, "⏱ The host didn't set the overs, so the match is <b>2 overs</b> a side.")
        await begin_toss(ctx, g)


# ---------- commands ----------
def find_target(msg, args):
    """Who does a command point at? reply > text mention > username argument.
    Returns ((uid, name), None), (None, error_text) or (None, None)."""
    rep = msg.reply_to_message
    if rep and rep.from_user and not rep.from_user.is_bot:
        return (rep.from_user.id, rep.from_user.full_name), None
    for e in msg.entities or []:
        if e.type == "text_mention" and e.user:
            return (e.user.id, e.user.full_name), None
    if args:
        hit = known_unames.get(args[0].lstrip("@").lower())
        if hit:
            return hit, None
        return None, (f"I haven't seen {html.escape(args[0])} in a chat with me yet. Ask them to "
                      "send any message here, or reply to their message with the command.")
    return None, None


def resolve_side(g: TeamGame, token: str):
    """'a' / 'B' -> 'A' / 'B'. In a tournament match a team code or name also works. None if unknown."""
    t = (token or "").strip()
    if t.upper() in ("A", "B"):
        return t.upper()
    if g.tour:
        try:
            import tournament_mode as tmod
            tour = tmod._tour(g.tour[0])
            m = tmod._match(tour, g.tour[1])
            for side, key in (("A", "a"), ("B", "b")):
                tm = tour["teams"][m[key]]
                if t.lower() in ((tm.get("code") or "").lower(), tm["name"].lower()):
                    return side
        except Exception:
            pass
    return None


def _persist_tour(g: TeamGame):
    if g.tour:
        try:
            persist_live_team_matches()
        except Exception:
            logging.getLogger("cricket").exception("could not persist live tournament match")


async def add_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/add A|B @username  - or reply to a player's message with /add A|B. Works at any stage.
    In tournament matches a sudo user / owner can add players too (A/B or the team code)."""
    chat, user, msg = update.effective_chat, update.effective_user, update.message
    g = tgames.get(chat.id)
    if not g or g.state in ("host", "mode"):
        await msg.reply_text("There's no team match to add players to.")
        return
    if not (has_perm(user.id, "matches") or is_match_host(g, user.id)):
        await msg.reply_text("Only the host or a sudo user can add players.")
        return
    usage = ("Usage: <code>/add A @username</code> or <code>/add B @username</code>\n"
             "Or reply to the player's message with <code>/add A</code>."
             + ("\nIn a tournament match you can also use the team code: <code>/add CODE @username</code>."
                if g.tour else ""))
    side = resolve_side(g, ctx.args[0]) if ctx.args else None
    if not side:
        await msg.reply_text(usage, parse_mode=HTML)
        return
    target, err = find_target(msg, ctx.args[1:])
    if err:
        await msg.reply_text(err, parse_mode=HTML)
        return
    if not target:
        await msg.reply_text(usage, parse_mode=HTML)
        return
    uid, name = target
    cur = team_of(g, uid)
    if cur == side:
        await msg.reply_text(f"{name} is already in {tname(side)}.")
        return
    if cur and g.state not in ("lobby", "closed"):
        await msg.reply_text(f"{name} is already in {tname(cur)}. Players can't switch "
                             "sides once the teams are locked.")
        return
    if len(g.teams[side]) >= _cap(g):
        await msg.reply_text(f"{tname(side)} is full.")
        return
    if g.state == "busy":
        await msg.reply_text("A ball is being played right now. Try again in a moment.")
        return
    text, kb = await place(ctx, g, uid, name, side, by_host=True)
    if g.state != "lobby" or kb:
        await say(ctx, chat.id, text, kb)
    await refresh_lobby(ctx, g)
    _persist_tour(g)
    if g.state == "closed" and min(len(g.teams["A"]), len(g.teams["B"])) >= MIN_TEAM:
        await start_captains(ctx, g)


def _edit_block(g: TeamGame, uid: int, side: str, name: str, *, allow_played: bool = False):
    """Why this player can't be removed / shifted right now, or None if it's fine.
    Before the captains are chosen anyone can be changed freely; after that only players who
    haven't played yet, aren't a captain and aren't on the field."""
    if g.state in ("host", "mode", "lobby", "closed"):
        return None
    if g.state == "busy":
        return "A ball is being played right now. Try again in a moment."
    if g.captains.get(side) == uid:
        return f"{name} is the captain of {tname(side)}. Change the captain first with /changecap."
    if getattr(g, "vcs", {}).get(side) == uid:
        return f"{name} is the vice-captain of {tname(side)}. Change the vice-captain first."
    if uid in (g.striker, g.non_striker, g.bowler):
        return f"{name} is playing right now."
    p = g.players.get(uid)
    if not allow_played and (uid in g.out or (p and (p.batted or p.balls or p.balls_bowled))):
        return f"{name} has already played in this match."
    if len(g.teams[side]) <= MIN_TEAM:
        return f"{tname(side)} must keep at least {MIN_TEAM} players."
    # the captain is choosing a batter / bowler right now: someone must stay available
    if g.state == "pick_bat" and side == g.bat and not [u for u in eligible_batters(g) if u != uid]:
        return f"{name} is the only batter left to pick."
    if g.state == "pick_bowl" and side == other(g.bat) and not [u for u in eligible_bowlers(g) if u != uid]:
        return f"{name} is the only bowler left to pick."
    return None


async def _team_edit_guard(update, ctx, what: str):
    """Shared checks for /remove and /shift. -> TeamGame, or None after replying."""
    chat, user, msg = update.effective_chat, update.effective_user, update.message
    g = tgames.get(chat.id)
    if not g or g.state in ("host", "mode"):
        await msg.reply_text(f"There's no team match to {what}.")
        return None
    # Tournament XIs are normally locked. Permit removal of an unused player from
    # the CURRENT fixture only; shifting players between tournament teams stays blocked.
    if g.tour and what != "remove players from":
        await msg.reply_text("🔒 Players cannot be shifted between teams in a tournament match.")
        return None
    if not (has_perm(user.id, "matches") or is_match_host(g, user.id)):
        await msg.reply_text("Only the host or a sudo user can do this.")
        return None
    return g


async def remove_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/remove [A|B] [@username | player number]  - or reply to a player's message with /remove.
    The number is the player's position in that team's list (as /teams shows it).
    Works in live tournament fixtures too (the team can be A/B or the team code)."""
    chat, msg = update.effective_chat, update.message
    g = await _team_edit_guard(update, ctx, "remove players from")
    if not g:
        return
    usage = ("Usage: <code>/remove A 3</code> (player number 3 of Team A)\n"
             "<code>/remove B @username</code>\n"
             "Or reply to the player's message with <code>/remove</code>."
             + ("\nIn a tournament match the team code works too: <code>/remove CODE 3</code>." if g.tour else ""))
    args = list(ctx.args)
    side = None
    if args:
        side = resolve_side(g, args[0])
        if side:
            args = args[1:]
    if side and args and args[0].isdigit() and len(args[0]) <= 3:  # player number in that team
        n = int(args[0])
        if not 1 <= n <= len(g.teams[side]):
            await msg.reply_text(f"{tname(side)} has {len(g.teams[side])} player(s). Pick a number from 1 to "
                                 f"{len(g.teams[side])} (see /teams).")
            return
        uid = g.teams[side][n - 1]
        name = g.players[uid].name
    else:
        if not side and args and args[0].isdigit() and len(args[0]) <= 3:
            await msg.reply_text("Which team? Use <code>/remove A 3</code> or <code>/remove B 3</code>.",
                                 parse_mode=HTML)
            return
        target, err = find_target(msg, args)
        if err:
            await msg.reply_text(err, parse_mode=HTML)
            return
        if not target:
            await msg.reply_text(usage, parse_mode=HTML)
            return
        uid, name = target
        found = team_of(g, uid)
        if not found:
            await msg.reply_text(f"{name} isn't in either team.")
            return
        if side and found != side:
            await msg.reply_text(f"{name} is in {tname(found)}, not {tname(side)}.")
            return
        side = found
    # Removal is allowed even after a player has batted/bowled. Their match
    # record must remain available for the scorecard, so preserve g.players/g.out
    # for players who have already participated.
    p = g.players.get(uid)
    has_played = uid in g.out or bool(p and (p.batted or p.balls or p.balls_bowled))
    why = _edit_block(g, uid, side, name, allow_played=True)
    if why:
        await msg.reply_text(f"🚫 {why}")
        return
    if uid in g.out:
        impact_wkt_bonus(g, side, uid)   # his wicket already fell: keep the "all out" limit correct
    g.teams[side].remove(uid)
    if not has_played:
        g.players.pop(uid, None)
        g.out.discard(uid)
    if g.last_bowler == uid:
        g.last_bowler = None
    if g.vcs.get(side) == uid:
        g.vcs.pop(side, None)
    # A pending Impact Player selection may have this unused player in its bench list.
    pending = getattr(g, "impact_pending", None)
    if pending and uid in pending.get("bench", []):
        pending["bench"] = [u for u in pending["bench"] if u != uid]
        if not pending["bench"]:
            g.impact_pending = None
    ug_drop(uid, chat.id)
    g.bat_list_shown = g.bowl_list_shown = False  # the next batting / bowling call shows the new list
    _persist_tour(g)  # keep the updated live XI if Railway restarts
    n = len(g.teams[side])
    scope = " from this tournament fixture only" if g.tour else ""
    await say(ctx, chat.id, f"<b>『 🚪 PLAYER REMOVED 』</b>\n{LINE}\n"
                            f"👤 {link(uid, name)} was removed from {team_label(g, side)}{scope}.\n"
                            f"Team size: <b>{n}</b> player{'s' if n != 1 else ''}")
    await refresh_lobby(ctx, g)


async def penalty_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/penalty [A|B] [-Runs | Runs]  (sudo user / owner only).
    Tournament matches: /penalty [Team_Code] [-Runs | Runs].
    A negative number deducts runs (penalty), a positive number adds runs."""
    chat, user, msg = update.effective_chat, update.effective_user, update.message
    if not has_perm(user.id, "penalty"):
        await msg.reply_text("🚫 Only a sudo user or the bot owner can give a penalty.")
        return
    g = tgames.get(chat.id)
    if not g or g.state in ("host", "mode"):
        await msg.reply_text("There's no team match here.")
        return
    usage = ("Usage: <code>/penalty A -5</code> (takes 5 runs off Team A)\n"
             "<code>/penalty B 5</code> (gives Team B 5 runs)"
             + ("\nTournament match: <code>/penalty TEAMCODE -5</code>" if g.tour else ""))
    if len(ctx.args) != 2 or not re.fullmatch(r"[+-]?\d{1,4}", ctx.args[1]):
        await msg.reply_text(usage, parse_mode=HTML)
        return
    side = resolve_side(g, ctx.args[0])
    if not side:
        await msg.reply_text(("I couldn't find that team. Use its code (see /tourteams) or A / B.\n" if g.tour
                              else "Pick a team: A or B.\n") + usage, parse_mode=HTML)
        return
    runs = int(ctx.args[1])
    if runs == 0:
        await msg.reply_text("The runs can't be 0.\n" + usage, parse_mode=HTML)
        return
    if g.state not in PLAY_STATES:
        await msg.reply_text("A penalty can only be given once the match has started (after the toss).")
        return
    if g.state == "busy" or g.resolving:
        await msg.reply_text("A ball is being played right now. Try again in a moment.")
        return
    adjust_runs(g, side, runs)
    _persist_tour(g)
    if side == g.bat:
        where = f"Score now <b>{g.score}/{g.wkts}</b>"
    elif g.innings == 1:
        where = f"It will count against their innings (<b>{g.carry:+d}</b> carried in)"
    else:
        where = f"Their 1st-innings total is now <b>{g.first['score']}</b>"
    head = (f"🚨 {team_label(g, side)} get a <b>{runs}</b> run penalty!" if runs < 0
            else f"🎁 {team_label(g, side)} are awarded <b>+{runs}</b> runs!")
    await say(ctx, chat.id, f"<b>『 ⚖️ PENALTY 』</b>\n{LINE}\n{head}\n{where}{chase_line(g)}\n"
                            f"👮 By {link(user.id, user.full_name)}")


async def shift_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/shift [A|B] @username - moves a player to the other team (or to the team you name).
    Also /shift A B @username (from A to B), or reply to the player's message with /shift."""
    chat, msg = update.effective_chat, update.message
    g = await _team_edit_guard(update, ctx, "shift players in")
    if not g:
        return
    usage = ("Usage: <code>/shift @username</code> (moves them to the other team)\n"
             "<code>/shift A @username</code> / <code>/shift B @username</code> (moves them to that team)\n"
             "<code>/shift A B @username</code> (from A to B)\n"
             "Or reply to the player's message with <code>/shift</code>.")
    sides = [a.upper() for a in ctx.args if a.upper() in ("A", "B")]
    rest = [a for a in ctx.args if a.upper() not in ("A", "B")]
    if len(sides) > 2:
        await msg.reply_text(usage, parse_mode=HTML)
        return
    target, err = find_target(msg, rest)
    if err:
        await msg.reply_text(err, parse_mode=HTML)
        return
    if not target:
        await msg.reply_text(usage, parse_mode=HTML)
        return
    uid, name = target
    cur = team_of(g, uid)
    if not cur:
        await msg.reply_text(f"{name} isn't in a team yet. Add them first with /add A or /add B.")
        return
    dest = sides[-1] if sides else other(cur)
    if len(sides) == 2 and sides[0] != cur:
        await msg.reply_text(f"{name} is in {tname(cur)}, not {tname(sides[0])}.")
        return
    if dest == cur:
        await msg.reply_text(f"{name} is already in {tname(cur)}.")
        return
    if len(g.teams[dest]) >= _cap(g):
        await msg.reply_text(f"{tname(dest)} is full.")
        return
    why = _edit_block(g, uid, cur, name)
    if why:
        await msg.reply_text(f"🚫 {why}")
        return
    g.teams[cur].remove(uid)
    g.teams[dest].append(uid)
    g.bat_list_shown = g.bowl_list_shown = False
    await say(ctx, chat.id, f"<b>『 🔀 PLAYER SHIFTED 』</b>\n{LINE}\n"
                            f"👤 {link(uid, name)}: {tname(cur)} ➜ {tname(dest)}\n"
                            f"{tname(cur)}: <b>{len(g.teams[cur])}</b> · {tname(dest)}: <b>{len(g.teams[dest])}</b>")
    await refresh_lobby(ctx, g)
    if g.state == "closed" and min(len(g.teams["A"]), len(g.teams["B"])) >= MIN_TEAM:
        await start_captains(ctx, g)


async def changecap_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/changecap A|B @username - host swaps a team's captain at any point."""
    chat, user, msg = update.effective_chat, update.effective_user, update.message
    g = tgames.get(chat.id)
    if not g or g.state in ("host", "mode", "lobby", "closed"):
        await msg.reply_text("Captains haven't been chosen yet.")
        return
    if user.id != g.host_id and not tour_host_ok(g, user.id):
        await msg.reply_text("Only the host can change a captain.")
        return
    usage = ("Usage: <code>/changecap A @username</code> or <code>/changecap B @username</code>\n"
             "Or reply to the player's message with <code>/changecap A</code>.")
    if not ctx.args or ctx.args[0].upper() not in ("A", "B"):
        await msg.reply_text(usage, parse_mode=HTML)
        return
    side = ctx.args[0].upper()
    target, err = find_target(msg, ctx.args[1:])
    if err:
        await msg.reply_text(err, parse_mode=HTML)
        return
    if not target:
        await msg.reply_text(usage, parse_mode=HTML)
        return
    uid, name = target
    if team_of(g, uid) != side:
        await msg.reply_text(f"{name} isn't in {tname(side)}. Add them first with /add {side}.")
        return
    old = g.captains.get(side)
    if old == uid:
        await msg.reply_text(f"{name} is already the captain of {tname(side)}.")
        return
    g.captains[side] = uid
    was = f"{nm(g.players[old])} → " if old else ""
    await say(ctx, chat.id, f"🎖 <b>CAPTAIN CHANGED</b> · {tname(side)}\n{was}{nm(g.players[uid])}")
    if g.state == "captains" and len(g.captains) == 2:
        await after_captains(ctx, g)


async def changehost_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/changehost - the current host replies to a player (or names @username) to hand over."""
    chat, user, msg = update.effective_chat, update.effective_user, update.message
    g = tgames.get(chat.id) or games.get(chat.id)
    if not g or not g.host_id:
        await msg.reply_text("There's no match with a host here.")
        return
    if user.id != g.host_id:
        await msg.reply_text("Only the current host can hand over hosting. "
                             "Team players can use /votehost.")
        return
    target, err = find_target(msg, ctx.args)
    if err:
        await msg.reply_text(err, parse_mode=HTML)
        return
    if not target:
        await msg.reply_text("Reply to the new host's message with /changehost, "
                             "or use <code>/changehost @username</code>.", parse_mode=HTML)
        return
    if target[0] == g.host_id:
        await msg.reply_text("They're already the host.")
        return
    await set_host(ctx, g, *target)


async def set_host(ctx, g, uid: int, name: str):
    old = g.host_name
    g.host_id, g.host_name = uid, name
    if isinstance(g, TeamGame) and g.hv:
        g.hv = None
        cancel_jobs(ctx, f"thv:{g.chat_id}")
    await say(ctx, g.chat_id, f"👑 <b>HOST CHANGED</b>\n{html.escape(old)} → {link(uid, name)}")


HV_KB = Markup([[Btn("✅ Vote", callback_data="t:hv")]])
HOST_VOTES = 2   # votes needed from EACH team
HV_SECONDS = 90


def hv_text(g: TeamGame) -> str:
    v = g.hv
    return (f"<b>『 🗳 VOTE TO CHANGE HOST 』</b>\n{LINE}\n"
            f"Proposed host: {link(v['uid'], v['name'])}\n"
            f"Needs <b>{HOST_VOTES}</b> votes from each team.\n\n"
            f"{tname('A')}: <b>{len(v['votes']['A'])}/{HOST_VOTES}</b>\n"
            f"{tname('B')}: <b>{len(v['votes']['B'])}/{HOST_VOTES}</b>\n\n"
            f"⏳ Closes in {HV_SECONDS}s")


async def votehost_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/votehost @username - a team player proposes a new host (2 votes from each team)."""
    chat, user, msg = update.effective_chat, update.effective_user, update.message
    g = tgames.get(chat.id)
    if not g or g.state in ("host", "mode"):
        await msg.reply_text("There's no team match here yet.")
        return
    side = team_of(g, user.id)
    if not side:
        await msg.reply_text("Only players in the match can start a host vote.")
        return
    if g.hv:
        await msg.reply_text("A host vote is already running.")
        return
    target, err = find_target(msg, ctx.args)
    if err:
        await msg.reply_text(err, parse_mode=HTML)
        return
    if not target:
        await msg.reply_text("Reply to a player's message with /votehost, "
                             "or use <code>/votehost @username</code>.", parse_mode=HTML)
        return
    uid, name = target
    if uid == g.host_id:
        await msg.reply_text(f"{name} is already the host.")
        return
    if not team_of(g, uid):
        await msg.reply_text("The new host must be a player in this match.")
        return
    g.hv = {"uid": uid, "name": name, "votes": {"A": set(), "B": set()}, "id": random.random()}
    g.hv["votes"][side].add(user.id)
    await say(ctx, chat.id, hv_text(g), HV_KB)
    ctx.job_queue.run_once(t_hv_expire, HV_SECONDS, data=(chat.id, g.hv["id"]),
                           name=f"thv:{chat.id}")


async def t_hv_expire(ctx):
    chat_id, vid = ctx.job.data
    g = tgames.get(chat_id)
    if g and g.hv and g.hv["id"] == vid:
        g.hv = None
        await say(ctx, chat_id, "⌛ The host vote expired without enough votes.")


async def rejointeams_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    g = tgames.get(update.effective_chat.id)
    if not g or g.state not in ("closed", "captains", "overs") + TOSS_STATES:
        await update.message.reply_text("There's nothing to reopen right now.")
        return
    if not is_match_host(g, update.effective_user.id):
        await update.message.reply_text("Only the host can reopen registration.")
        return
    cancel_jobs(ctx, f"tcap:{g.chat_id}")
    cancel_jobs(ctx, f"tover:{g.chat_id}")
    cancel_jobs(ctx, f"ttoss:{g.chat_id}")
    g.captains = {}
    await open_team_lobby(ctx, g)


def _team_names(g: "TeamGame"):
    """(name A, name B) of a tournament match; (None, None) in a normal team match."""
    if g.tour:
        try:
            import tournament_mode as tmod
            t = tmod._tour(g.tour[0])
            m = tmod._match(t, g.tour[1])
            return t["teams"][m["a"]]["name"], t["teams"][m["b"]]["name"]
        except Exception:
            pass
    return None, None


def teams_blocks(g: "TeamGame") -> list:
    """One block per side:  🅰️ TEAM <captain> 🥎  +  the numbered players in a quote, 🧢 captain, 🎖️ vice-captain."""
    tour_names = _team_names(g)
    out = []
    for i, side in enumerate("AB"):
        cap = g.captains.get(side)
        if tour_names[i]:
            title = html.escape(tour_names[i])
        elif cap in g.players:
            title = html.escape(g.players[cap].name)
        else:
            title = side
        rows = []
        for n, uid in enumerate(g.teams[side], 1):
            p = g.players[uid]
            tag = " [🧢]" if uid == cap else (" [🎖️]" if g.vcs.get(side) == uid else "")
            rows.append(f'{n}.  <a href="tg://user?id={uid}">{html.escape(p.name)}</a>{tag}')
        quote = f"<blockquote>{chr(10).join(rows)}</blockquote>" if rows else "<blockquote>—</blockquote>"
        out.append(f"{'🅰️' if side == 'A' else '🅱️'} <b>TEAM {title}</b> {'🥎' if side == 'A' else '🏏'}\n{quote}")
    return out


async def send_teams_card(ctx, g: "TeamGame"):
    """/teams: the Matrix Cricket Bot banner (real team names on the shields in a tournament match) with both
    squads as its caption. Whatever does not fit the 1024-character caption follows as a normal message."""
    blocks = teams_blocks(g)
    if MEDIA.get("teams_card"):  # picture / GIF / video added with /addfile teams
        await say_card(ctx, g.chat_id, "teams_card", "\n\n".join(blocks))
        return
    vis = lambda x: len(html.unescape(re.sub(r"<[^>]+>", "", x)))
    try:
        import graphics as teams_banner
        a, b = _team_names(g)
        async with Generating(ctx, g.chat_id, "👥 <b>Generating teams...</b>"):
            png = await asyncio.to_thread(teams_banner.teams_png, a, b)
    except Exception:
        logging.getLogger("cricket").exception("teams banner failed")
        await say_long(ctx, g.chat_id, "\n\n".join(blocks))
        return
    try:
        cap_blocks = []
        for blk in blocks:
            if vis("\n\n".join(cap_blocks + [blk])) <= 1000:
                cap_blocks.append(blk)
            else:
                break
        rest = blocks[len(cap_blocks):]
        if cap_blocks:
            await _retry(ctx.bot.send_photo, g.chat_id, png, caption="\n\n".join(cap_blocks), parse_mode=HTML)
        else:
            await _retry(ctx.bot.send_photo, g.chat_id, png)
        if rest:
            await say_long(ctx, g.chat_id, "\n\n".join(rest))
    except Exception:
        logging.getLogger("cricket").exception("could not send the teams banner")
        await say_long(ctx, g.chat_id, "\n\n".join(blocks))


async def teams_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    g = tgames.get(update.effective_chat.id)
    if not g or g.state in ("host", "mode"):
        await update.message.reply_text("No team match is set up here yet.")
        return
    await send_teams_card(ctx, g)


async def setover_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    chat, user, msg = update.effective_chat, update.effective_user, update.message
    g = tgames.get(chat.id)
    if not g or g.state in ("host", "mode"):
        await msg.reply_text("No team match is being set up here.")
        return
    if g.state in PLAY_STATES or g.state in TOSS_STATES:
        await msg.reply_text("The match has already started.")
        return
    if not is_match_host(g, user.id):
        await msg.reply_text("Only the host can set the overs.")
        return
    club = _club_rules(g)
    if club:
        await msg.reply_text(f"🔒 Club match: the overs are fixed at {club['overs']} (set by the owner with /clubsetup).")
        return
    if ctx.args and ctx.args[0].lower() == "test":
        g.test, g.overs = True, 0
        g.real = g.rain_on = g.drink_on = False
        if g.state == "overs":
            await say(ctx, chat.id, test_rules_text())
            await begin_toss(ctx, g)
        else:
            await msg.reply_text("✅ Test match selected. The match starts once both captains are chosen.")
        return
    if not ctx.args or not ctx.args[0].isdigit() or not 1 <= int(ctx.args[0]) <= MAX_OVERS:
        await msg.reply_text(f"Usage: /setover <1-{MAX_OVERS}>  or  /setover test")
        return
    g.overs, g.test = int(ctx.args[0]), False
    if g.state == "overs":
        await begin_toss(ctx, g)
    else:
        await msg.reply_text(f"✅ Overs set to {g.overs}. The match starts once both captains are chosen.")


async def changeover_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/changeover <overs> - the host changes the overs of a normal team match that is already running."""
    chat, user, msg = update.effective_chat, update.effective_user, update.message
    g = tgames.get(chat.id)
    if not g or g.state in ("host", "mode"):
        await msg.reply_text("No team match is being played here.")
        return
    if g.tour:
        await msg.reply_text("This is a tournament match, so its overs come from the tournament rules "
                             "(the tournament host can change them with /edittour).")
        return
    if g.test:
        await msg.reply_text("This is a Test match: the overs are not fixed.")
        return
    if g.so:
        await msg.reply_text("A Super Over is being played: it is always 1 over a side.")
        return
    if not is_match_host(g, user.id):
        await msg.reply_text("Only the match host can change the overs.")
        return
    club = _club_rules(g)
    if club:
        await msg.reply_text(f"🔒 Club match: the overs are fixed at {club['overs']} (set by the owner with /clubsetup).")
        return
    if not ctx.args or not ctx.args[0].isdigit() or not 1 <= int(ctx.args[0]) <= MAX_OVERS:
        await msg.reply_text(f"Usage: /changeover <1-{MAX_OVERS}>\nCurrent: {g.overs or 'not set yet'} over(s).")
        return
    new = int(ctx.args[0])
    if g.state not in PLAY_STATES:  # still in the lobby / captains / toss: same as /setover
        await setover_cmd(update, ctx)
        return
    if g.innings == 2 and g.balls > 0:
        await msg.reply_text("The chase has already started, so the overs can't change now. "
                             "It would make the target unfair.")
        return
    if new * 6 <= g.balls:
        await msg.reply_text(f"{g.balls // 6}.{g.balls % 6} overs have already been bowled. "
                             f"Pick a number above that.")
        return
    if new == g.overs:
        await msg.reply_text(f"The match is already {new} over{'s' if new != 1 else ''} a side.")
        return
    old, g.overs = g.overs, new
    await say(ctx, chat.id, f"🔧 <b>OVERS CHANGED</b>\n{LINE}\n{nm(g.players[user.id]) if user.id in g.players else link(user.id, user.full_name)} "
                            f"changed the match from <b>{old}</b> to <b>{new}</b> over{'s' if new != 1 else ''} a side.\n"
                            f"{score_line(g)}{chase_line(g) if g.innings == 2 else ''}")


async def team_forcestart(update: Update, ctx: ContextTypes.DEFAULT_TYPE, g: TeamGame):
    if g.state != "lobby":
        return
    if not is_match_host(g, update.effective_user.id):
        await update.message.reply_text("Only the host can force start.")
        return
    if min(len(g.teams["A"]), len(g.teams["B"])) < MIN_TEAM:
        await update.message.reply_text(f"Need at least {MIN_TEAM} players on each side.")
        return
    await lock_teams(ctx, g)


async def lineups_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/batting or /bowling with no number: show both full teams."""
    g = tgames.get(update.effective_chat.id)
    if not g or g.state not in PLAY_STATES:
        await update.message.reply_text("No team match is in progress.")
        return
    await say_long(ctx, g.chat_id, lineups_text(g))


async def pick_number(update, ctx, g: TeamGame, pool: list):
    """Validate '/cmd <number>' against a team list; returns the uid or None."""
    msg = update.message
    if not ctx.args[0].isdigit() or not 1 <= int(ctx.args[0]) <= len(pool):
        await msg.reply_text(f"Pick a number between 1 and {len(pool)}.")
        return None
    return pool[int(ctx.args[0]) - 1]


def _reply_target(update):
    """The person whose message the command replies to (None for bots / no reply)."""
    r = update.message.reply_to_message
    u = r.from_user if r else None
    return u if u and not u.is_bot else None


async def batting_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/batting - shows ONLY the batting team. /batting <number>, or reply to a player with /batting, picks the batter."""
    msg = update.message
    g = tgames.get(update.effective_chat.id)
    if not g or g.state not in PLAY_STATES:
        await msg.reply_text("No team match is in progress.")
        return
    target = _reply_target(update)
    if (ctx.args or target) and is_paused(g):
        await msg.reply_text(PAUSE_MSG)
        return
    if not ctx.args and not target:
        await send_squad(ctx, g.chat_id, "batting_squad", squad_text(g, g.bat), g, g.bat)
        return
    if g.state != "pick_bat":
        await msg.reply_text("I'm not asking for a batter right now.")
        return
    cap = g.captains[g.bat]
    if update.effective_user.id != g.host_id and not tour_host_ok(g, update.effective_user.id) \
                and not is_lead(g, g.bat, update.effective_user.id):
        await msg.reply_text(f"Only the batting captain ({g.players[cap].name}), the vice-captain or the host can pick the batter.")
        return
    if ctx.args:
        uid = await pick_number(update, ctx, g, g.teams[g.bat])
        if uid is None:
            return
    else:  # captain replied to a player's message
        uid = target.id
        if uid not in g.players:
            await msg.reply_text(f"{target.full_name} isn't playing in this match.")
            return
        if uid not in g.teams[g.bat]:
            await msg.reply_text(f"{g.players[uid].name} is in the bowling team. "
                                 f"Pick someone from {tname(g.bat)}.")
            return
    if uid in g.out:
        await msg.reply_text(f"{g.players[uid].name} is already out. Pick someone else.")
        return
    if uid in (g.striker, g.non_striker):
        await msg.reply_text(f"{g.players[uid].name} is already at the crease.")
        return
    if g.__dict__.get("inn_break"):  # the opposing captain has to agree to skip the break
        await ask_break_skip(ctx, g, uid)
        return
    await assign_batter(ctx, g, uid)


async def bowling_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/bowling - shows ONLY the bowling team. /bowling <number>, or reply to a player with /bowling, picks the bowler."""
    msg = update.message
    g = tgames.get(update.effective_chat.id)
    if not g or g.state not in PLAY_STATES:
        await msg.reply_text("No team match is in progress.")
        return
    target = _reply_target(update)
    if (ctx.args or target) and is_paused(g):
        await msg.reply_text(PAUSE_MSG)
        return
    wt = other(g.bat)
    if not ctx.args and not target:
        await send_squad(ctx, g.chat_id, "bowling_squad", squad_text(g, wt), g, wt)
        return
    if g.state != "pick_bowl":
        await msg.reply_text("I'm not asking for a bowler right now.")
        return
    cap = g.captains[wt]
    if update.effective_user.id != g.host_id and not tour_host_ok(g, update.effective_user.id) \
                and not is_lead(g, wt, update.effective_user.id):
        await msg.reply_text(f"Only the bowling captain ({g.players[cap].name}), the vice-captain or the host can pick the bowler.")
        return
    if ctx.args:
        uid = await pick_number(update, ctx, g, g.teams[wt])
        if uid is None:
            return
    else:  # captain replied to a player's message
        uid = target.id
        if uid not in g.players:
            await msg.reply_text(f"{target.full_name} isn't playing in this match.")
            return
        if uid not in g.teams[wt]:
            await msg.reply_text(f"{g.players[uid].name} is in the batting team. "
                                 f"Pick someone from {tname(wt)}.")
            return
    if uid == g.last_bowler:
        await msg.reply_text(f"{g.players[uid].name} bowled the last over. Pick someone else.")
        return
    why = bowl_block(g, uid)
    if why and any(not bowl_block(g, u) for u in g.teams[wt] if u != g.last_bowler):
        await msg.reply_text(f"🚫 {why} Pick someone else.")
        return
    ok = await dm_ready(ctx, uid, f"🎯 You've been picked to bowl over {g.balls // 6 + 1}. "
                                  "I'll ask for each delivery here.")
    if not ok:
        await msg.reply_text(
            f"{g.players[uid].name} hasn't started me in DM, so can't bowl. "
            "Ask them to tap Start, then pick again 👇", reply_markup=start_dm_kb(ctx))
        return
    g.players[uid].dm_ok = True
    await assign_bowler(ctx, g, uid)


# ---------- toss ----------
async def begin_toss(ctx, g: TeamGame):
    cancel_jobs(ctx, f"tover:{g.chat_id}")
    preset = g.__dict__.get("toss_preset")
    if g.tour and preset:  # tournament toss was already done before team selection
        g.toss_winner, g.bat = preset["winner"], preset["bat_first"]
        g.state = "busy"
        g.__dict__["busy_since"] = time.time()
        g.__dict__["busy_phase"] = "toss"
        await begin_match(ctx, g)
        return
    old = take_setup(g)
    g.state, g.toss_caller = "toss_call", random.choice("AB")
    persist_live_team_matches()
    cap = g.players[g.captains[g.toss_caller]]
    await say_media_tmp(ctx, g.chat_id, "toss_call",  # picture / video added with /addfile (plain text if none)
              f"🪙 <b>PRE-MATCH TOSS</b>\n\n👉 {nm(cap)} (Team {g.toss_caller}), make your call:\n"
              f"<i>Auto-called in {CAPTAIN_SECONDS}s.</i>",
              Markup([[Btn("🪙 Heads", callback_data="t:toss:H"),
                       Btn("🪙 Tails", callback_data="t:toss:T")]]), tag="toss")
    drop_setup(ctx, g.chat_id, old)
    ctx.job_queue.run_once(t_toss_timeout, CAPTAIN_SECONDS, data=(g.chat_id, "toss_call"),
                           name=f"ttoss:{g.chat_id}")


async def toss_flip(ctx, g: TeamGame, call: str):
    cancel_jobs(ctx, f"ttoss:{g.chat_id}")
    g.state = "toss_choice"
    coin = random.choice("HT")
    names = {"H": "Heads", "T": "Tails"}
    g.toss_winner = g.toss_caller if coin == call else other(g.toss_caller)
    persist_live_team_matches()
    cap = g.players[g.captains[g.toss_winner]]
    await sweep(ctx, g.chat_id)  # the "TOSS TIME" call is done
    await say_tmp(ctx, g.chat_id,
                  f"🪙 {tname(g.toss_caller)} called <b>{names[call]}</b> — it's <b>{names[coin]}</b>!\n"
                  f"🏆 {tname(g.toss_winner)} wins the toss.\n<i>“{rq(TOSS_QUOTES)}”</i>", tag="toss")
    ctx.application.create_task(_toss_ask(ctx, g, cap))  # background: never freezes the bot


async def _toss_ask(ctx, g: TeamGame, cap):
    await asyncio.sleep(3)  # let everyone read the toss result
    if tgames.get(g.chat_id) is not g or g.state != "toss_choice":  # match was ended meanwhile
        return
    await sweep(ctx, g.chat_id)  # result goes away, then the choice is asked
    asked = await say_tmp(ctx, g.chat_id,
                  f"{nm(cap)}, will you bat or bowl first? 👇\n⏳ Auto-bat in {CAPTAIN_SECONDS}s.",
                  Markup([[Btn("🏏 Bat", callback_data="t:opt:bat"),
                           Btn("🎯 Bowl", callback_data="t:opt:bowl")]]), tag="toss")
    g.__dict__["opt_msg"] = asked.message_id
    ctx.job_queue.run_once(t_toss_timeout, CAPTAIN_SECONDS, data=(g.chat_id, "toss_choice"),
                           name=f"ttoss:{g.chat_id}")


async def toss_decide(ctx, g: TeamGame, choice: str):
    cancel_jobs(ctx, f"ttoss:{g.chat_id}")
    g.state = "busy"
    g.__dict__["busy_since"] = time.time()
    g.__dict__["busy_phase"] = "toss"
    g.bat = g.toss_winner if choice == "bat" else other(g.toss_winner)
    mid = g.__dict__.pop("opt_msg", None)  # the bat/bowl question is answered
    if mid:
        try:
            await ctx.bot.delete_message(g.chat_id, mid)
        except Exception:
            pass
    await sweep(ctx, g.chat_id)  # the bat/bowl question is answered
    await begin_match(ctx, g)


async def t_toss_timeout(ctx):
    chat_id, st = ctx.job.data
    g = tgames.get(chat_id)
    if not g or g.state != st:
        return
    if st == "toss_call":
        call = random.choice("HT")
        await say_tmp(ctx, chat_id, f"⏱ {nm(g.players[g.captains[g.toss_caller]])} didn't call in time "
                                f"— auto-called {'Heads' if call == 'H' else 'Tails'}.", tag="toss")
        await toss_flip(ctx, g, call)
    else:
        await say_tmp(ctx, chat_id, f"⏱ {nm(g.players[g.captains[g.toss_winner]])} didn't choose "
                                "in time — batting first.", tag="toss")
        await toss_decide(ctx, g, "bat")


# ---------- match flow ----------
async def begin_match(ctx, g: TeamGame):
    cancel_jobs(ctx, f"tover:{g.chat_id}")
    g.innings = 1  # g.bat was decided at the toss
    reset_innings(g)
    cap = g.players[g.captains[g.toss_winner]]
    word = "BAT" if g.bat == g.toss_winner else "BOWL"
    await say(ctx, g.chat_id,
              f"✅ <b>TOSS DECIDED</b>\n🏆 Team {nm(cap)} ({g.toss_winner}) won the toss and chose to "
              f"{word} first {'🏏' if word == 'BAT' else '🥎'}.\n\n<i>Setting up the innings…</i>")
    drop_setup(ctx, g.chat_id, take_setup(g))
    if g.real and g.rain_on and g.overs < 3:
        g.rain_on = False
        await say(ctx, g.chat_id, "🌧 Rain + DLS needs at least <b>3 overs</b>, so it is switched off for this match.")
    if tgames.get(g.chat_id) is not g:  # match was ended meanwhile
        return
    await prompt_bat(ctx, g)


def adjust_runs(g: TeamGame, team: str, delta: int):
    """Add `delta` runs (negative = penalty) to `team`, wherever its score currently lives."""
    if g.test:
        if team == g.bat:
            g.score += delta
        elif g.innings <= 3:  # it still has an innings to come: the runs wait for it
            g.tcarry[team] = g.tcarry.get(team, 0) + delta
        else:                 # it has finished batting: change its last innings and move the target
            for i in reversed(g.inn_log):
                if i["team"] == team:
                    i["score"] += delta
                    break
            g.target += delta
        return
    if team == g.bat:                      # currently batting
        g.score += delta
    elif g.innings == 1:                   # bowling now, bats next innings
        g.carry += delta
    else:                                  # already batted: change its total, move the chase target
        g.first["score"] += delta
        g.target += delta


def apply_penalty(g: TeamGame, team: str):
    """Deduct TIMEOUT_PENALTY runs from `team`, wherever its score currently lives."""
    adjust_runs(g, team, -TIMEOUT_PENALTY)


async def _del_msg(ctx):
    try:
        await ctx.bot.delete_message(*ctx.job.data)
    except Exception:
        pass


def _drop_warn(ctx, g):
    """Remove the last countdown warning so old warnings never pile up in the chat."""
    mid = g.__dict__.pop("warn_id", None)
    if mid:
        ctx.job_queue.run_once(_del_msg, 0, data=(g.chat_id, mid))


def t_schedule(ctx, g: TeamGame):
    """Start the countdown for whoever the match is waiting on.
    Captains picking a batter/bowler get 5 min; the batter/bowler get 60 s."""
    g.__dict__.pop("busy_since", None)
    g.__dict__.pop("busy_phase", None)
    g.seq += 1
    name = f"tmove:{g.chat_id}"
    cancel_jobs(ctx, name)
    _drop_warn(ctx, g)
    if is_paused(g) or g.__dict__.get("inn_break"):  # /resume or the end of the break starts it
        persist_live_team_matches()
        return
    if g.state in ("pick_bat", "pick_bowl", "followon"):
        if g.tour:
            total, warns = TOUR_PICK_TIMEOUT, TOUR_PICK_WARN_AT
        else:
            total, warns = PICK_TIMEOUT, PICK_WARN_AT
    else:
        total, warns = MOVE_TIMEOUT, WARN_AT
    for left in warns + [0]:
        ctx.job_queue.run_once(t_tick, total - left,
                               data=(g.chat_id, g.seq, left), name=name)
    persist_live_team_matches()


def waiting_on(g: TeamGame):
    if g.state == "followon":
        return g.captains[g.inn_log[0]["team"]], "decide on the follow-on"
    if g.state == "pick_bat":
        return g.captains[g.bat], "pick the batter"
    if g.state == "pick_bowl":
        return g.captains[other(g.bat)], "pick the bowler"
    if g.state == "await_bowl":
        return g.bowler, "bowl"
    return g.striker, "play your shot"


async def t_tick(ctx):
    chat_id, seq, left = ctx.job.data
    g = tgames.get(chat_id)
    if not g or g.seq != seq or g.state not in WAIT_STATES or is_paused(g):
        return
    if left:
        uid, verb = waiting_on(g)
        if left >= 60:
            left_txt = f"{left // 60} min" + (f" {left % 60} sec" if left % 60 else "")
        else:
            left_txt = f"{left} sec"
        if g.state in ("pick_bat", "pick_bowl"):
            cmd = "batting" if g.state == "pick_bat" else "bowling"
            text = (f"⚠️ {nm(g.players[uid])} - you have <b>{left} seconds</b> to send /{cmd} no. "
                    "or the next player will be auto-picked!")
        else:
            text = f"⏰ {nm(g.players[uid])}, only <b>{left_txt}</b> left to {verb}!"
        _drop_warn(ctx, g)  # replace the previous warning instead of stacking a new one
        sent = await say(ctx, chat_id, text)
        g.__dict__["warn_id"] = sent.message_id
        if g.state == "await_bowl" and left <= 10:  # one DM nudge, only for the last warning
            await dm_ready(ctx, uid, text)
        return
    await t_timeout(ctx, g)


async def t_timeout(ctx, g: TeamGame):
    st = g.state
    uid, _ = waiting_on(g)
    g.state = "busy"
    g.__dict__["busy_since"] = time.time()
    g.__dict__["busy_phase"] = f"timeout:{st}"
    if st == "followon":  # nobody decided: no follow-on, the leading side bats again
        cancel_jobs(ctx, f"tmove:{g.chat_id}")
        await say(ctx, g.chat_id, f"⏱ {nm(g.players[uid])} didn't decide in time — <b>no follow-on</b>.")
        await test_begin_third(ctx, g, False)
        return
    logging.getLogger("cricket").warning(
        "Team timeout started (chat=%s, phase=%s, innings=%s, balls=%s)",
        g.chat_id, st, g.innings, g.balls)
    cancel_jobs(ctx, f"tmove:{g.chat_id}")
    who = nm(g.players[uid])
    if st == "pick_bat":
        pick = random.choice(eligible_batters(g))
        await say(ctx, g.chat_id, f"⏱ {who} didn't pick in time — "
                                  f"{nm(g.players[pick])} was auto-selected.")
        if g.state != "busy" or g.__dict__.get("busy_phase") != f"timeout:{st}":
            return
        await assign_batter(ctx, g, pick)
    elif st == "pick_bowl":
        pool = eligible_bowlers(g)
        random.shuffle(pool)
        pick = None
        for cand in pool:  # prefer someone I can actually DM
            if await dm_ready(ctx, cand, "🎯 You were auto-picked to bowl this over."):
                pick = cand
                break
        pick = pick or pool[0]
        if g.state != "busy" or g.__dict__.get("busy_phase") != f"timeout:{st}":
            return
        await say(ctx, g.chat_id, f"⏱ {who} didn't pick in time — "
                                  f"{nm(g.players[pick])} was auto-selected.")
        if g.state != "busy" or g.__dict__.get("busy_phase") != f"timeout:{st}":
            return
        await assign_bowler(ctx, g, pick)
    elif st == "await_bowl":
        # Team matches require the bowling captain to choose a replacement; never
        # generate a random delivery when the current bowler times out.
        g.bowler = None
        if g.tour:  # tournament: the batting team gets +6 and the bowling captain must pick a new bowler
            adjust_runs(g, g.bat, TIMEOUT_PENALTY)
            await say(ctx, g.chat_id,
                      f"⏱ {who} timed out while bowling. No ball was bowled.\n"
                      f"🎁 {tname(g.bat)} get <b>+{TIMEOUT_PENALTY}</b> runs!\n"
                      f"🧢 Bowling captain, choose a new bowler with <code>/bowling [number]</code> "
                      f"within <b>{TOUR_PICK_TIMEOUT} sec</b>.")
        else:
            await say(ctx, g.chat_id,
                      f"⏱ {who} timed out while bowling. No ball was bowled and no runs were added.\n"
                      "🧢 Bowling captain, choose a replacement with <code>/bowling [number]</code>.")
        if g.state != "busy" or g.__dict__.get("busy_phase") != f"timeout:{st}":
            return
        await prompt_bowl(ctx, g)
    else:
        apply_penalty(g, g.bat)
        await say(ctx, g.chat_id, f"⛔ {who} timed out and is <b>OUT</b>!\n"
                                  f"🚨 {tname(g.bat)} get a <b>-{TIMEOUT_PENALTY}</b> run penalty!"
                                  + (f"\n🧢 Batting captain, send the new batter within <b>{TOUR_PICK_TIMEOUT} sec</b>."
                                     if g.tour else ""))
        if g.state != "busy" or g.__dict__.get("busy_phase") != f"timeout:{st}":
            return
        await t_resolve(ctx, g, 0, timed_out=True)


def pick_call(g, cap, cmd: str, what: str) -> str:
    return f"🧢 {nm(cap)}, send the {what}: <code>/{cmd} &lt;number&gt;</code>"


async def prompt_bat(ctx, g: TeamGame):
    if g.__dict__.get("inn_break"):
        return
    g.state = "pick_bat"
    t_schedule(ctx, g)
    await sweep(ctx, g.chat_id)
    opening = g.balls == 0 and not g.out
    need = ("striker" if g.striker is None else "non-striker") if opening else "new batter"
    cap = g.players[g.captains[g.bat]]
    if g.__dict__.pop("ns_asked", False) and need == "non-striker":
        return  # the striker message has just asked for it
    if not g.bat_list_shown:  # squad card only once per innings
        g.bat_list_shown = True
        await send_squad(ctx, g.chat_id, "batting_squad", squad_text(g, g.bat), g, g.bat)
        return  # the card asks for the opener; countdown reminders come later (t_tick)
    await say_tmp(ctx, g.chat_id, pick_call(g, cap, "batting", need))

async def assign_batter(ctx, g: TeamGame, uid: int):
    cancel_jobs(ctx, f"tmove:{g.chat_id}")
    await sweep(ctx, g.chat_id)  # the captain's "choose the batter" call is answered
    opening = g.balls == 0 and not g.out
    if g.striker is None:
        g.striker, role = uid, ("STRIKER" if opening else "NEW BATTER")
    else:
        g.non_striker, role = uid, ("NON-STRIKER" if opening else "NEW BATTER")
    g.players[uid].batted = True
    g.players[uid].ov_zeros = 0
    if role == "NEW BATTER":
        await say_media(ctx, g.chat_id, "new_batter", new_batter_text(g.players[uid], overs_left_tag(g)))
    elif role == "STRIKER":
        text = f"🏏 {nm(g.players[uid])} takes strike."
        partner = [u for u in g.teams[g.bat] if u != uid]
        auto = g.non_striker is None and len(g.teams[g.bat]) == 2
        if g.non_striker is None and not auto:
            text += (f"\n\n🧢 {nm(g.players[g.captains[g.bat]])}, send the non-striker: "
                     "<code>/batting &lt;number&gt;</code>")
            g.__dict__["ns_asked"] = True
        await say_media(ctx, g.chat_id, "striker_locked", text)
        if auto:  # only two players: the other one has to be the non-striker
            mate = g.players[partner[0]]
            g.non_striker, mate.batted, mate.ov_zeros = mate.uid, True, 0
            await say_media(ctx, g.chat_id, "non_striker_locked",
                            f"⚡ <b>2v2 Match:</b> {nm(mate)} automatically takes the non-striker end!\n\n"
                            f"🏃 {nm(mate)} takes the non-striker's end. Partnership set! 🤝")
    else:
        await say_media(ctx, g.chat_id, "non_striker_locked",
                        f"🏃 {nm(g.players[uid])} takes the non-striker's end. Partnership set! 🤝")
    await advance(ctx, g)


async def advance(ctx, g: TeamGame):
    """Work out what the match needs next: batters, then a bowler, then a ball."""
    if g.striker is None or g.non_striker is None:
        await prompt_bat(ctx, g)
    elif g.bowler is None:
        await prompt_bowl(ctx, g)
    else:
        await call_tbowl(ctx, g)


async def prompt_bowl(ctx, g: TeamGame):
    g.state = "pick_bowl"
    t_schedule(ctx, g)
    await sweep(ctx, g.chat_id)
    wt = other(g.bat)
    cap = g.players[g.captains[wt]]
    if not g.bowl_list_shown:  # squad card only once per innings
        g.bowl_list_shown = True
        await send_squad(ctx, g.chat_id, "bowling_squad", squad_text(g, wt), g, wt)
        return
    await say_tmp(ctx, g.chat_id, pick_call(g, cap, "bowling", "next bowler")
                  + "\n<i>(The last over's bowler can't bowl again.)</i>")

def new_bowler_text(uid: int, name: str, over: str = "", call: str = "you're up! Check your DM to bowl.") -> str:
    """'New Bowler' message: jersey, over and a one-line career bowling summary."""
    try:
        r = STORE.get_stats(uid) or {}
    except Exception as e:
        print("[store] could not read stats:", e)
        r = {}
    balls, wkts, runs, hats = (int(r.get(k) or 0) for k in ("bowl_balls", "wkts", "conceded", "hattricks"))
    eco = f"{runs * 6 / balls:.2f}" if balls else "—"
    jersey = jersey_of(uid)
    tag = f"#{jersey} " if jersey is not None else ""
    return (f"🥎 <b>{tag}{html.escape(name)} BOWLING!</b>" + (f"  ·  Over <b>{over}</b>" if over else "") + "\n\n"
            f"🎖 {wkts} Wkts | {eco} Eco | {hats} Hattricks\n"
            f"👉 {link(uid, name)}, {call}")


def new_bowler_kb(ctx):
    return Markup([[Btn("🎯 Bowl Delivery", url=f"https://t.me/{ctx.bot.username}")]])


async def testnewbowler_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/testnewbowler @username - preview the New Bowler message (owners / sudo only)."""
    msg, u = update.message, update.effective_user
    if not u or not _is_staff(u.id):
        return
    target, error = find_target(msg, ctx.args)
    if error:
        await msg.reply_text(error, parse_mode=HTML)
        return
    uid, name = target or (u.id, u.full_name)
    await say_media(ctx, update.effective_chat.id, "new_bowler", new_bowler_text(uid, name, "9/10"), new_bowler_kb(ctx))


async def testnewbatter_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/testnewbatter @username - preview the New Batter message (owners / sudo only)."""
    msg, u = update.message, update.effective_user
    if not u or not _is_staff(u.id):
        return
    target, error = find_target(msg, ctx.args)
    if error:
        await msg.reply_text(error, parse_mode=HTML)
        return
    uid, name = target or (u.id, u.full_name)
    text = new_batter_text(Player(uid=uid, name=name), "1.3")
    await say_media(ctx, update.effective_chat.id, "new_batter", text)


async def assign_bowler(ctx, g: TeamGame, uid: int):
    cancel_jobs(ctx, f"tmove:{g.chat_id}")
    await sweep(ctx, g.chat_id)  # the captain's "choose the bowler" call is answered
    g.bowler = uid
    m = await say_media_tmp(ctx, g.chat_id, "new_bowler",
                            new_bowler_text(uid, g.players[uid].name, ov_tag(g)),
                            new_bowler_kb(ctx))
    if m is not None:
        CALL_MSG[g.chat_id] = m.message_id  # stands in for the bowling call ('Return to GC' opens it)
        g.__dict__["skip_call"] = uid
    await advance(ctx, g)
    over = (g.so, g.innings, g.balls // 6)
    if tgames.get(g.chat_id) is g and g.__dict__.get("board_over") != over:
        g.__dict__["board_over"] = over  # a replacement bowler in the same over doesn't repost it
        rec = live_boards.get(("team", g.chat_id))
        if rec:
            rec["posted"] = 0  # a new over always gets a new message, not just a refresh
        try:  # new over: delete the old scoreboard, post a fresh one and pin it
            await _post_board(ctx, "team", g)
        except Exception:
            logging.getLogger("cricket").exception("could not post the scoreboard")


async def call_tbowl(ctx, g: TeamGame):
    logging.getLogger("cricket").info(
        "Prompting team bowler (chat=%s, innings=%s, balls=%s, bowler_set=%s)",
        g.chat_id, g.innings, g.balls, bool(g.bowler))
    g.state, g.bowl_value = "await_bowl", None
    g.__dict__.pop("busy_since", None)
    g.__dict__.pop("busy_phase", None)
    t_schedule(ctx, g)
    bowler, bat = g.players[g.bowler], g.players[g.striker]
    ball = g.balls % 6 + 1
    if g.__dict__.pop("skip_call", None) != bowler.uid:  # the New Bowler message already made this call
        await say_media_tmp(ctx, g.chat_id, "bowling_call",
                        f"🔥 <b>𝗧𝗛𝗘 𝗥𝗨𝗡-𝗨𝗣</b>\n"
                        f"<blockquote>⚾ {nm(bowler)} is bowling to {nm(bat)}</blockquote>\n"
                        + (("🔥 <b>POWER BALL</b> (bowl 1–6)\n" if test_power_ball(bat) else "Bowl 1–3\n") if g.test else "")
                        + f"📩 {nm(bowler)}, check your DM to bowl",
                        Markup([[Btn("🎯 Deliver Bowl", url=f"https://t.me/{ctx.bot.username}")]]))
    where = f"🏟 <b>{html.escape(g.chat_title)}</b>\n" if g.chat_title else ""
    await dm_ready(ctx, bowler.uid,
                   f"📊 <b>LIVE MATCH</b>\n{where}\n"
                   f"🏏 <b>Batter:</b> {nm(bat)} ({bat.runs} off {bat.balls})\n"
                   f"📈 <b>Score:</b> {score_line(g)}{chase_line(g)}\n"
                   f"🥎 <b>Ball:</b> {ball}/6 of over {g.balls // 6 + 1}\n"
                   + (f"🔻 <b>Your turn:</b> tap a number below or type it (<b>1–6</b> — 🔥 power ball!) to bowl."
                      if g.test and test_power_ball(bat) else
                      f"🔻 <b>Your turn:</b> tap a number below or type it (<b>1–3</b>) to bowl."
                      if g.test else f"🔻 <b>Your turn:</b> tap a number below or type it (1–6) to bowl."),
                   reply_markup=bowl_kb(g.chat_id, 6 if (not g.test or test_power_ball(bat)) else 3))


async def team_dm(update: Update, ctx: ContextTypes.DEFAULT_TYPE, g: TeamGame):
    logging.getLogger("cricket").info(
        "Team bowler DM received (chat=%s, state=%s)", g.chat_id, g.state)
    if g.state != "await_bowl" or g.bowler != update.effective_user.id:
        await update.message.reply_text("It's not your turn to bowl right now.")
        return
    await _deliver(ctx, g, update.effective_user, update.message, int(update.message.text))


async def call_tbat(ctx, g: TeamGame):
    logging.getLogger("cricket").info(
        "Prompting team batter (chat=%s, innings=%s, balls=%s, striker_set=%s)",
        g.chat_id, g.innings, g.balls, bool(g.striker))
    g.state = "await_bat"
    g.__dict__.pop("busy_since", None)
    g.__dict__.pop("busy_phase", None)
    t_schedule(ctx, g)
    await sweep(ctx, g.chat_id)  # bowling call + "will bowl" note are done with
    ht = hattrick_ball(g, g.bowler)
    if g.test:
        sp = g.players[g.striker]
        if test_power_ball(sp):
            rule = "🔥 <b>POWER BALL!</b> Play any shot from <b>1–6</b>"
        else:
            to_pow = TEST_POWER_AFTER - sp.inn_balls % (TEST_POWER_AFTER + 1)
            rule = (f"Play <b>{'1' if ht else '0'}–3</b> · 0s left this over: "
                    f"<b>{max(TEST_MAX_ZEROS - sp.ov_zeros, 0)}</b>\n🔥 Power ball in <b>{to_pow}</b>")
        await say_media_tmp(ctx, g.chat_id, "face_ball",
                            f"🚨 <b>𝗕𝗔𝗟𝗟 𝗗𝗘𝗟𝗜𝗩𝗘𝗥𝗘𝗗!</b>\n{HATTRICK_WARN if ht else ''}"
                            f"{spell_line(g.balls % 6 + 1, 6)}\n"
                            f"🏏 Batter {nm(sp)}, send your shot here!  {hearts(sp)}\n{rule}")
        return
    await say_media_tmp(ctx, g.chat_id, "face_ball",
                    f"🚨 <b>𝗕𝗔𝗟𝗟 𝗗𝗘𝗟𝗜𝗩𝗘𝗥𝗘𝗗!</b>\n{HATTRICK_WARN if ht else ''}"
                    f"{spell_line(g.balls % 6 + 1, 6)}\n"
                    f"🏏 Batter {nm(g.players[g.striker])}, send your shot here! <b>[{'1' if ht else '0'}-6]</b>")


async def team_shot(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    g = tgames.get(update.effective_chat.id)
    if not g or g.state not in ("await_bowl", "await_bat"):
        return
    if is_paused(g):
        if update.effective_user.id == g.striker:
            await update.message.reply_text(PAUSE_MSG)
        return
    logging.getLogger("cricket").info(
        "Team group input received (chat=%s, state=%s)", g.chat_id, g.state)
    if g.state == "await_bat" and update.effective_user.id == g.striker:
        shot = parse_shot(update.message.text)
        if shot is None:
            return
        if g.test:  # Test rules: 0-3 on normal balls, 1-6 on the power ball (the timer keeps running)
            sh = shot
            if test_power_ball(g.players[g.striker]):
                if sh == 0:
                    await update.message.reply_text("🔥 Power ball! Play any shot from 1–6.")
                    return
            elif sh > 3:
                await update.message.reply_text("🚫 Test mode: play 0–3 on this ball. "
                                                "4–6 are only allowed on the 🔥 power ball.")
                return
        if shot == 0 and hattrick_ball(g, g.bowler):  # hat-trick ball: 1-6 only
            await update.message.reply_text("🎩 Hat-trick ball! Bat from 1-6")
            return  # the timer keeps running
        if g.real:
            # Real Cricket: the DRS prompt waits for a button press. Updates are handled one at a time, so the
            # ball must resolve in the background or the review button could never be processed.
            ctx.application.create_task(t_resolve(ctx, g, shot))
        else:
            await t_resolve(ctx, g, shot)
    elif g.spam_free:  # keep the chat clean
        try:
            await update.message.delete()
        except Exception:
            pass


async def _t_resolve_impl(ctx, g: TeamGame, shot: int, timed_out: bool = False):
    g.state = "busy"
    g.__dict__["busy_since"] = time.time()
    g.__dict__["busy_phase"] = "resolve"
    await sweep(ctx, g.chat_id)
    cancel_jobs(ctx, f"tmove:{g.chat_id}")
    bat, bowl = g.players[g.striker], g.players[g.bowler]
    bat.balls += 1
    bowl.balls_bowled += 1
    g.balls += 1
    ovs = f"{(g.balls - 1) // 6}.{(g.balls - 1) % 6 + 1}"
    lives_out, life_msg, zero_out = False, "", False
    if not g.test and not timed_out:  # normal match: too many 0s in a row is out
        if shot == 0:
            bat.zero_run += 1
            if bat.zero_run > NORMAL_MAX_ZEROS and shot != g.bowl_value:
                zero_out = True
            elif bat.zero_run == NORMAL_MAX_ZEROS and shot != g.bowl_value:
                life_msg = f"\n⚠️ {nm(bat)} has played {bat.zero_run} zeros in a row. One more 0 and they are OUT!"
        else:
            bat.zero_run = 0
    if g.test:
        bat.inn_balls += 1
        if not timed_out and shot == 0:
            bat.ov_zeros += 1
            if bat.ov_zeros > TEST_MAX_ZEROS:  # too many 0s in one over: a life goes
                bat.lives -= 1
                if bat.lives <= 0:
                    lives_out = True
                else:
                    life_msg = (f"\n💔 {nm(bat)} played too many 0s this over and lost a life · "
                                f"{hearts(bat)} <b>({bat.lives} left)</b>")
    br, bb = (bat.inn_runs, bat.inn_balls) if g.test else (bat.runs, bat.balls)
    survived = False
    if g.test and not timed_out and not lives_out and shot == g.bowl_value:
        bat.lives -= 1  # Test: being "out" costs a heart; he only walks off when the last one is gone
        survived = bat.lives > 0

    drs_res = None
    if g.real and not timed_out and not lives_out and not zero_out and shot == g.bowl_value:
        drs_res = await real_drs(ctx, g, bat, bowl)  # Real Cricket: batter / captain may review (3 per innings)

    if survived:
        bowl.wkt_streak = 0
        _log(g, ovs, 0, bat, bowl, "life lost")
        await say(ctx, g.chat_id,
                  f"💔 <b>OUT... BUT A LIFE SAVES THEM!</b>\n{LINE}\n"
                  f"⚾ {nm(bowl)} got {nm(bat)}, but they still have hearts left!\n"
                  f"❤️ {hearts(bat)} <b>({bat.lives} left)</b>\n"
                  f"👤 {nm(bat)} carries on · <b>{br}</b> ({bb}b)\n📊 {score_line(g)}")
    elif drs_res == "notout":  # DRS overturned it: the batter survives, the ball is a dot
        bowl.wkt_streak = 0
        _log(g, ovs, 0, bat, bowl, "DRS: not out")
    elif timed_out or lives_out or zero_out or shot == g.bowl_value:
        g.wkts += 1
        g.out.add(bat.uid)
        g.striker = None
        pship_reset(g)  # the partnership ends with the wicket
        bat.ducks += br == 0
        if not timed_out and not lives_out and not zero_out:
            bowl.wickets += 1
            bowl.wkt_streak += 1
            if br == 0:
                kind, wq = ("GOLDEN DUCK", rq(GOLDEN_QUOTES)) if bb == 1 else ("DUCK", rq(DUCK_QUOTES))
            else:
                kind, wq = "BOWLED", rq(BOWLED_QUOTES)
            line = f"<b>{kind}</b> · {nm(bowl)} STRIKES!\n<blockquote><i>“{wq}”</i></blockquote>"
        elif zero_out:
            kind = "TOO MANY DOTS"
            line = (f"<b>TOO MANY ZEROS</b> · {NORMAL_MAX_ZEROS + 1} dots in a row!\n"
                    "<blockquote><i>“Dot pe dot, ab pavilion ka rasta pakdo guru!”</i></blockquote>")
        elif lives_out:
            kind = "OUT OF LIVES"
            line = (f"<b>OUT OF LIVES</b> · {hearts(bat)} no hearts left!\n"
                    "<blockquote><i>“Dot pe dot, ab pavilion ka rasta pakdo guru!”</i></blockquote>")
        else:
            kind = "TIMED OUT"
            line = f"<b>TIMED OUT</b> · walked off the field!\n<blockquote><i>“{rq(TIMED_QUOTES)}”</i></blockquote>"
        _log(g, ovs, "W", bat, bowl, kind)
        figs = "" if timed_out or lives_out or zero_out else f"\n🎯 {nm(bowl)}  <b>{bowl.wickets}/{bowl.runs_conceded}</b>"
        rows = f"🏏 {nm(bat)}  <b>{br}</b> ({bb}b){figs}\n📊 {score_line(g)}"
        if kind in ("DUCK", "GOLDEN DUCK"):  # ducks get a short post
            text = out_text(f"🦆 <b>{kind}!</b>", rq(DUCK_SHORT), rows)
        elif kind == "BOWLED":
            text = out_text("☝️ <b>𝗢𝗨𝗧!</b>", wq, rows)
        else:  # timed out / out of lives / too many dots: `line` explains it
            text = f"☝️ <b>𝗢𝗨𝗧!</b>\n{line}\n<blockquote>{rows}</blockquote>"
        await say_media(ctx, g.chat_id, "duck" if br == 0 else "wicket", text)
        if bowl.wkt_streak == 3:
            bowl.hattricks += 1
            await say_media(ctx, g.chat_id, "hattrick",
                            f"🎩 <b>𝗛𝗔𝗧-𝗧𝗥𝗜𝗖𝗞</b>\n{quote_block(random.choice(HATTRICK_QUOTES))}{nm(bowl)} takes three in three balls!")
    else:
        before = bs_runs(g, bat)
        bowl.wkt_streak = 0
        bat.runs += shot
        bat.inn_runs += shot
        bowl.runs_conceded += shot
        g.score += shot
        bat.fours += shot == 4
        bat.sixes += shot == 6
        bat.fifties += before < 50 <= bs_runs(g, bat)
        bat.hundreds += before < 100 <= bs_runs(g, bat)
        said = random.choice(RUN_QUOTES[shot])
        _log(g, ovs, shot, bat, bowl, said)
        await say_media(ctx, g.chat_id, f"run_{shot}",
                        shot_text(shot, said, bat, bs_runs(g, bat), bs_balls(g, bat), bowl,
                                  f"\n📊 {score_line(g)}{life_msg}"))
        await celebrate(ctx, g, bat, before)
        ps_before = pship_add(g, bat, shot)
        if shot % 2:  # odd runs: batters cross
            g.striker, g.non_striker = g.non_striker, g.striker
        try:
            await pship_announce(ctx, g, ps_before)
        except Exception:
            logging.getLogger("cricket").exception("partnership post failed")

    _worm_rec(g, not survived and drs_res != "notout" and (timed_out or lives_out or shot == g.bowl_value))
    over_done = g.balls % 6 == 0
    if over_done:  # ends change, and the bowler is rested
        if g.test:  # a new over: every batter gets his 0s back
            for u in g.teams[g.bat]:
                g.players[u].ov_zeros = 0
        g.striker, g.non_striker = g.non_striker, g.striker
        g.last_bowler, g.bowler = g.bowler, None
    if innings_over(g):
        await end_innings(ctx, g)
        return
    if over_done:
        await _over_end_post(ctx, g, over_end_text(g))
        if g.real and await real_rain_check(ctx, g):  # rain stopped play: a timer brings the match back
            return
    await advance(ctx, g)


async def t_resolve(ctx, g: TeamGame, shot: int, timed_out: bool = False):
    """Resolve one ball once; bound network waits and recover from committed in-memory state."""
    logger = logging.getLogger("cricket")
    if g.resolving:
        logger.warning("Duplicate team resolve ignored (chat=%s, innings=%s, balls=%s)",
                       g.chat_id, g.innings, g.balls)
        return
    expected = (g.state == "busy" and g.__dict__.get("busy_phase") == "timeout:await_bat") if timed_out else (g.state == "await_bat")
    if not expected:
        logger.warning("Stale team resolve ignored (chat=%s, state=%s, timed_out=%s)",
                       g.chat_id, g.state, timed_out)
        return
    g.resolving = True
    logger.info("Team ball resolution started (chat=%s, innings=%s, balls=%s, timeout=%s)",
                g.chat_id, g.innings, g.balls, timed_out)
    try:
        await asyncio.wait_for(
            _t_resolve_impl(ctx, g, shot, timed_out),
            timeout=TEAM_RESOLVE_TIMEOUT)
        logger.info("Team ball resolution completed (chat=%s, innings=%s, balls=%s)",
                    g.chat_id, g.innings, g.balls)
    except asyncio.TimeoutError:
        logger.exception("Team ball resolution timed out (chat=%s, innings=%s, balls=%s)",
                         g.chat_id, g.innings, g.balls)
        # Scoring mutations happen before commentary sends. Never replay a timed-out ball.
        if tgames.get(g.chat_id) is g and g.state == "busy":
            try:
                if innings_over(g):
                    await asyncio.wait_for(end_innings(ctx, g), timeout=TEAM_RECOVERY_TIMEOUT)
                else:
                    await asyncio.wait_for(advance(ctx, g), timeout=TEAM_RECOVERY_TIMEOUT)
            except Exception:
                logger.exception("Team progression recovery after timeout failed (chat=%s)", g.chat_id)
    except Exception:
        logger.exception("Team ball resolution failed (chat=%s, innings=%s, balls=%s)",
                         g.chat_id, g.innings, g.balls)
        if tgames.get(g.chat_id) is g and g.state == "busy":
            try:
                if innings_over(g):
                    await asyncio.wait_for(end_innings(ctx, g), timeout=TEAM_RECOVERY_TIMEOUT)
                else:
                    await asyncio.wait_for(advance(ctx, g), timeout=TEAM_RECOVERY_TIMEOUT)
            except Exception:
                logger.exception("Team match progression recovery failed (chat=%s)", g.chat_id)
    finally:
        g.resolving = False


INNINGS_BREAK_SECONDS = 120


def first_innings_card(g: TeamGame, first: str) -> str:
    """Full scorecard of the 1st innings. Call before reset_innings()."""
    f = g.first
    bats = [g.players[u] for u in g.teams[first] if u in g.players]
    bowls = [g.players[u] for u in g.teams[other(first)] if u in g.players]
    rr = f["score"] * 6 / f["balls"] if f["balls"] else 0
    outs = set(getattr(g, "all_out", set())) | set(g.out)
    return (f"<b>『 📋 1ST INNINGS SCORECARD 』</b>\n{LINE}\n"
            f"{ICON[first]} <b>{html.escape(_team_plain(g, first)).upper()}</b> ➜ <b>{f['score']}/{f['wkts']}</b> "
            f"· {f['balls'] // 6}.{f['balls'] % 6} ov · RR {rr:.2f}\n\n"
            f"🏏 <b>BATTING</b>\n{_bat_table(bats, outs)}\n"
            f"🥎 <b>BOWLING · {html.escape(_team_plain(g, other(first)))}</b>\n{_bowl_table(bowls)}")


def first_innings_html(g: TeamGame, first: str) -> str:
    """The 1st innings scorecard as real boxed tables (same style as the solo standings)."""
    f = g.first
    outs = set(getattr(g, "all_out", set())) | set(g.out)
    bat_rows, dnb, bowl_rows = "", [], ""
    for u in g.teams[first]:
        p = g.players.get(u)
        if not p:
            continue
        if not p.batted:
            dnb.append(html.escape(_short(p.name)))
            continue
        sr = p.runs * 100 / p.balls if p.balls else 0
        star = "" if u in outs else "*"
        bat_rows += (f"<tr><td>{link(u, _short(p.name))}{star}</td><td><b>{p.runs}</b></td><td>{p.balls}</td>"
                     f"<td>{sr:.0f}</td><td>{p.fours}/{p.sixes}</td></tr>")
    for u in g.teams[other(first)]:
        p = g.players.get(u)
        if not p or not p.balls_bowled:
            continue
        eco = p.runs_conceded * 6 / p.balls_bowled
        bowl_rows += (f"<tr><td>{link(u, _short(p.name))}</td><td>{p.balls_bowled // 6}.{p.balls_bowled % 6}</td>"
                      f"<td>{p.runs_conceded}</td><td><b>{p.wickets}</b></td><td>{eco:.1f}</td></tr>")
    rr = f["score"] * 6 / f["balls"] if f["balls"] else 0
    return ("<h3>📋 1st Innings Scorecard</h3>"
            f"<p>{ICON[first]} <b>{html.escape(_team_plain(g, first))}</b> · <b>{f['score']}/{f['wkts']}</b> "
            f"· {f['balls'] // 6}.{f['balls'] % 6} ov · RR {rr:.2f}</p>"
            "<table bordered striped><tr><th>Batter</th><th>R</th><th>B</th><th>SR</th><th>4s/6s</th></tr>"
            f"{bat_rows}</table>"
            + (f"<p><i>Did not bat: {', '.join(dnb)}</i></p>" if dnb else "")
            + f"<p>🥎 <b>Bowling · {html.escape(_team_plain(g, other(first)))}</b></p>"
            "<table bordered striped><tr><th>Bowler</th><th>O</th><th>R</th><th>W</th><th>Eco</th></tr>"
            f"{bowl_rows}</table>")


async def send_first_innings_card(ctx, g: TeamGame, first: str):
    """Picture from /addfile innings (if any), then the boxed scorecard."""
    pictured = False
    try:
        rich = first_innings_html(g, first)
        if MEDIA.get("innings_card"):
            await say_media(ctx, g.chat_id, "innings_card", "🏁 <b>END OF 1ST INNINGS</b>")
            pictured = True
        await ctx.bot.do_api_request("sendRichMessage", api_kwargs={
            "chat_id": g.chat_id, "rich_message": {"html": rich}})
    except Exception:  # table refused: the text scorecard, so the match never stops here
        logging.getLogger("cricket").exception("1st innings table failed")
        if pictured:
            await say_long(ctx, g.chat_id, first_innings_card(g, first))
        else:
            await say_card(ctx, g.chat_id, "innings_card", first_innings_card(g, first))


def start_innings_break(ctx, g: TeamGame):
    """state stays 'pick_bat' (so /batting works and a restart is safe), but no pick countdown runs."""
    cancel_jobs(ctx, f"tmove:{g.chat_id}")
    _drop_warn(ctx, g)
    g.seq += 1
    g.state = "pick_bat"
    g.__dict__.pop("busy_since", None)
    g.__dict__.pop("busy_phase", None)
    g.__dict__.pop("inn_req", None)
    g.__dict__["inn_break"] = True
    cancel_jobs(ctx, f"treal:{g.chat_id}")
    ctx.job_queue.run_once(innings_break_job, INNINGS_BREAK_SECONDS, data=g.chat_id, name=f"treal:{g.chat_id}")
    persist_live_team_matches()


async def end_innings_break(ctx, g: TeamGame):
    """Start the 2nd innings, with the batter the batting side already sent (if any)."""
    g.__dict__.pop("inn_break", None)  # popped before any await, so it can only end once
    req = g.__dict__.pop("inn_req", None)
    cancel_jobs(ctx, f"treal:{g.chat_id}")
    if req and req.get("msg"):
        try:
            await ctx.bot.delete_message(g.chat_id, req["msg"])
        except Exception:
            pass
    await say(ctx, g.chat_id, f"🏏 <b>2nd innings begins!</b>{chase_line(g)}")
    if req and req["uid"] in eligible_batters(g):
        g.bat_list_shown = True
        await assign_batter(ctx, g, req["uid"])
    else:
        await prompt_bat(ctx, g)


async def innings_break_job(ctx):
    g = tgames.get(ctx.job.data)
    if not g or not g.__dict__.get("inn_break"):
        return
    if is_paused(g):  # wait for /resume
        ctx.job_queue.run_once(innings_break_job, 5, data=g.chat_id, name=f"treal:{g.chat_id}")
        return
    await end_innings_break(ctx, g)


async def ask_break_skip(ctx, g: TeamGame, uid: int):
    old = g.__dict__.get("inn_req")
    g.__dict__["inn_req"] = req = {"uid": uid, "msg": None}
    if old and old.get("msg"):
        try:
            await ctx.bot.delete_message(g.chat_id, old["msg"])
        except Exception:
            pass
    side = other(g.bat)
    who = nm(g.players[g.captains[side]])
    vc = g.vcs.get(side)
    if g.tour and vc in g.teams[side] and vc in g.players:
        who += f" or {nm(g.players[vc])} (VC)"
    sent = await say(ctx, g.chat_id,
                     f"⏭ {tname(g.bat)} want to skip the break and send {nm(g.players[uid])}.\n"
                     f"🧢 {who}, please confirm.",
                     Markup([[Btn("✅ Confirm", callback_data=f"ib:{uid}")]]))
    req["msg"] = sent.message_id


async def innings_skip_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    g = tgames.get(q.message.chat_id)
    req = g.__dict__.get("inn_req") if g else None
    if not g or not g.__dict__.get("inn_break") or not req or q.data != f"ib:{req['uid']}":
        return await q.answer("This request is no longer open.", show_alert=True)
    if is_paused(g):
        return await q.answer("The match is paused.", show_alert=True)
    side, uid = other(g.bat), q.from_user.id
    allowed = is_lead(g, side, uid) if g.tour else g.captains.get(side) == uid
    if not allowed and not (g.__dict__.get("dummy") and uid == g.host_id):
        return await q.answer("Only the opposing captain" + (" or vice-captain" if g.tour else "")
                              + " can confirm.", show_alert=True)
    await q.answer("Confirmed")
    if g.__dict__.get("inn_break"):
        await end_innings_break(ctx, g)


async def end_innings(ctx, g: TeamGame):
    cancel_jobs(ctx, f"tmove:{g.chat_id}")
    if g.test:
        await test_end_innings(ctx, g)
        return
    if g.innings == 2:
        await t_finish(ctx, g)
        return
    first = g.bat
    g.first = {"team": first, "score": g.score, "wkts": g.wkts, "balls": g.balls}
    g.target = g.score + 1
    g.innings, g.bat = 2, other(first)
    await send_first_innings_card(ctx, g, first)  # message 1: picture + full scorecard
    timed = not g.so  # Super Overs carry straight on, without the 2 minute break
    await say(ctx, g.chat_id,  # message 2: innings over + break
              f"<b>『 🏁 INNINGS BREAK 』</b>\n{LINE}\n"
              f"{quote_block(break_quote(g.target, g.overs))}"
              f"🎯 <b>{tname(g.bat)}</b> need <b>{g.target}</b> from <b>{g.overs * 6}</b> balls "
              f"({g.overs} over{'s' if g.overs != 1 else ''}) · RRR <b>{g.target * 6 / (g.overs * 6):.2f}</b>"
              + (f"\n\n⏳ Break: <b>{INNINGS_BREAK_SECONDS // 60} minutes</b>.\n"
                 f"To skip it, the batting captain sends <code>/batting &lt;number&gt;</code> and the "
                 f"opposing captain{' or vice-captain' if g.tour else ''} confirms." if timed else ""))
    carry, g.carry = g.carry, 0
    reset_innings(g)
    g.score = carry  # penalties earned while bowling count against this innings
    real_arm(g)
    if timed:  # this break replaces the Real Cricket drinks break between innings
        start_innings_break(ctx, g)
        return
    await prompt_bat(ctx, g)


# =====================================================================
#                      REAL CRICKET MODE  (DRS · rain + DLS · drinks break)
# =====================================================================
def dls_resource(balls_left: int, wkts_left: int, full_balls: int, wkts_total: int) -> float:
    """Simplified Duckworth-Lewis resource (0..1): balls left and wickets in hand.
    Full overs with every wicket in hand = 1.0. Fewer balls or fewer wickets = fewer resources."""
    import math
    if balls_left <= 0 or wkts_left <= 0 or full_balls <= 0:
        return 0.0
    k = 3.0
    x = min(balls_left / full_balls, 1.0)
    w = (wkts_left / max(wkts_total, 1)) ** 0.5
    return (1 - math.exp(-k * x * w)) / (1 - math.exp(-k))


def real_par(g: TeamGame) -> int:
    """Score the chasing side has to beat: the 1st innings score, or the DLS par after rain."""
    d = g.dls or {}
    if g.real and d.get("done"):
        return int(d["par"])
    return g.first["score"]


async def real_drs(ctx, g: TeamGame, bat, bowl):
    """Real Cricket: after a dismissal the batter or their captain may take a review (DRS_PER_INNINGS per innings).
    Verdict: 50% Out, 30% Not Out, 20% Umpire's Call (the on-field OUT stands).
    Returns None if no review was taken, else 'out' | 'notout' | 'umpire'."""
    key = (g.so, g.innings)
    used = g.__dict__.get("drs_used")
    if not used or used.get("key") != key:
        used = g.__dict__["drs_used"] = {"key": key, "n": 0}
    left = DRS_PER_INNINGS - used["n"]
    if left <= 0:
        await say(ctx, g.chat_id, f"☝️ <b>OUT!</b> {tname(g.bat)} have no reviews left this innings.")
        return None
    cap = g.captains.get(g.bat)
    fut = asyncio.get_running_loop().create_future()
    g.__dict__["drs_wait"] = {"fut": fut, "uids": {bat.uid, cap}}
    prompt = await say(ctx, g.chat_id,
                       f"☝️ <b>GIVEN OUT!</b>\n{LINE}\n"
                       f"{nm(bat)} can take a 📺 review (batter or captain).\n"
                       f"🔢 Reviews left: <b>{left}/{DRS_PER_INNINGS}</b> · ⏳ {DRS_WAIT}s",
                       Markup([[Btn("📺 Take Review", callback_data="t:drs:take"),
                                Btn("🚶 Walk Off", callback_data="t:drs:walk")]]))
    try:
        take = await asyncio.wait_for(fut, DRS_WAIT)
    except asyncio.TimeoutError:
        take = False
    finally:
        g.__dict__.pop("drs_wait", None)
    try:
        await prompt.delete()
    except Exception:
        pass
    if not take:
        return None
    used["n"] += 1
    verdict = random.choices([k for k, _ in DRS_WEIGHTS], [w for _, w in DRS_WEIGHTS])[0]
    await say_media(ctx, g.chat_id, "drs_review",
                    f"📺 <b>『 DRS REVIEW 』</b>\n{LINE}\n"
                    f"<blockquote>On-field decision: <b>OUT</b>\n"
                    f"🔍 {nm(bat)} reviews · the third umpire is checking ball tracking and snicko…\n"
                    f"🔢 Reviews left: <b>{DRS_PER_INNINGS - used['n']}/{DRS_PER_INNINGS}</b></blockquote>")
    await asyncio.sleep(3)
    if verdict == "out":
        await say_media(ctx, g.chat_id, "drs_out",
                        f"🔴 <b>DRS · OUT!</b>\n{LINE}\nThe replays are clear — {nm(bat)} has to walk.")
    elif verdict == "umpire":
        await say_media(ctx, g.chat_id, "drs_umpire",
                        f"🟠 <b>DRS · UMPIRE'S CALL!</b>\n{LINE}\n"
                        f"It is only clipping the stumps — the on-field decision of <b>OUT</b> stands.")
    else:
        await say_media(ctx, g.chat_id, "drs_notout",
                        f"🟢 <b>DRS · NOT OUT!</b>\n{LINE}\n"
                        f"Decision overturned! {nm(bat)} survives · <b>{bs_runs(g, bat)}</b> ({bs_balls(g, bat)}b)\n"
                        f"📊 {score_line(g)}")
    return verdict


def real_arm(g: TeamGame):
    """Called when the chase begins: pick the over after which rain will stop play (needs 3+ overs)."""
    g.dls = {}
    if g.real and g.rain_on and not g.so and g.first and g.overs >= 3:
        g.dls = {"rain_over": random.randint(1, g.overs - 2), "done": False}


def _real_break_start(ctx, g: TeamGame, kind: str, seconds: int):
    cancel_jobs(ctx, f"tmove:{g.chat_id}")
    _drop_warn(ctx, g)
    g.seq += 1
    g.state = "busy"
    g.__dict__["real_break"] = kind
    g.__dict__["busy_phase"] = "break"
    g.__dict__.pop("busy_since", None)
    cancel_jobs(ctx, f"treal:{g.chat_id}")
    ctx.job_queue.run_once(real_resume_job, seconds, data=g.chat_id, name=f"treal:{g.chat_id}")


async def real_drink_break(ctx, g: TeamGame) -> bool:
    """True if a drinks break was started (the match carries on from a timer or /skipdrinkbreak)."""
    if not (g.real and g.drink_on) or g.so:
        return False
    _real_break_start(ctx, g, "drink", DRINK_SECONDS)
    await say_media(ctx, g.chat_id, "drink_break",
                    f"🥤 <b>『 DRINKS BREAK 』</b>\n{LINE}\n"
                    f"<blockquote>Players take a breather · back in <b>{DRINK_SECONDS // 60} min</b>.\n"
                    f"Host: /skipdrinkbreak to start the chase right now.</blockquote>")
    return True


async def real_rain_check(ctx, g: TeamGame) -> bool:
    """End of an over in a Real Cricket chase: if it is the rain over, stop play and revise the target with DLS.
    True if the match is now waiting for the rain to clear."""
    d = g.dls or {}
    if g.innings != 2 or g.so or not d or d.get("done") or g.balls // 6 != d.get("rain_over"):
        return False
    orig, full = g.overs, g.overs * 6
    total = max(wkt_cap(g, g.bat), 1)
    left = max(total - g.wkts, 0)
    new_overs = orig - random.randint(1, orig - d["rain_over"] - 1)
    before = dls_resource(full - g.balls, left, full, total)
    after = dls_resource(new_overs * 6 - g.balls, left, full, total)
    r2 = max(1.0 - (before - after), 0.0)  # the chasing side's share of resources (side 1 had 100%)
    s1 = g.first["score"]
    old_target, new_target = g.target, int(s1 * r2) + 1
    d.update(done=True, orig_overs=orig, new_overs=new_overs, orig_target=old_target,
             par=new_target - 1, r2=r2)
    g.overs, g.target = new_overs, new_target
    _real_break_start(ctx, g, "rain", RAIN_SECONDS)
    need = max(new_target - g.score, 0)
    await say_media(ctx, g.chat_id, "rain_break",
                    f"🌧 <b>『 RAIN STOPS PLAY! 』</b>\n{LINE}\n"
                    f"<blockquote>Heavy rain after over {g.balls // 6}. {tname(g.bat)} are <b>{g.score}/{g.wkts}</b>.\n"
                    f"⏳ Play resumes in <b>{RAIN_SECONDS}s</b>.</blockquote>"
                    f"📐 <b>DLS REVISED TARGET</b>\n"
                    f"• Overs: <b>{orig}</b> → <b>{new_overs}</b>\n"
                    f"• Target: <b>{old_target}</b> → <b>{new_target}</b> (resources {r2 * 100:.1f}%)\n"
                    f"🎯 <b>{tname(g.bat)}</b> need <b>{need}</b> from <b>{max(new_overs * 6 - g.balls, 0)}</b> balls")
    return True


async def real_continue(ctx, g: TeamGame):
    """A rain delay or drinks break is over (timer or /skipdrinkbreak): carry on with the match."""
    kind = g.__dict__.pop("real_break", None)
    if not kind or g.state != "busy":
        return
    cancel_jobs(ctx, f"treal:{g.chat_id}")
    g.__dict__.pop("busy_phase", None)
    if kind == "rain":
        await say(ctx, g.chat_id, f"☀️ <b>PLAY RESUMES!</b>{chase_line(g)}")
        if innings_over(g):  # already past the DLS target
            await end_innings(ctx, g)
        else:
            await advance(ctx, g)
    else:
        await say(ctx, g.chat_id, f"🏏 <b>Drinks are over!</b> Time for the chase.{chase_line(g)}")
        await prompt_bat(ctx, g)


async def real_resume_job(ctx):
    g = tgames.get(ctx.job.data)
    if g:
        await real_continue(ctx, g)


async def skipdrinkbreak_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/skipdrinkbreak - the host ends the drinks break early (Real Cricket mode)."""
    msg = update.message
    g = tgames.get(msg.chat_id)
    if not g or not g.real:
        return await msg.reply_text("There is no Real Cricket match running in this group.")
    if not _may_end(update, g):
        return await msg.reply_text("🚫 Only the match host can skip the drink break.")
    if g.__dict__.get("real_break") != "drink":
        return await msg.reply_text("There is no drink break going on right now.")
    await real_continue(ctx, g)

# =====================================================================
#                      TEST MATCH  (2 innings a side)
# =====================================================================
def test_result_str(res: dict, wname: str) -> str:
    """Plain-text result of a Test match; `wname` is the winner's name (ignored for a draw)."""
    k, n = res.get("kind"), res.get("n", 0)
    if k == "draw":
        return "Match drawn · scores level"
    if k == "innings":
        return f"{wname} won by an innings and {n} run{'s' if n != 1 else ''}"
    if k == "wkts":
        return f"{wname} won by {n} wicket{'s' if n != 1 else ''}"
    return f"{wname} won by {n} run{'s' if n != 1 else ''}"


def test_outcome(g: TeamGame):
    """-> (totals per team, winner side or None, {'kind','n'}) once all the needed innings are in g.inn_log."""
    log = g.inn_log
    inn = {}
    for sd in "AB":
        mine = [i for i in log if i["team"] == sd]
        inn[sd] = {"score": sum(i["score"] for i in mine), "wkts": sum(i["wkts"] for i in mine),
                   "balls": sum(i["balls"] for i in mine),
                   "detail": " & ".join(f"{i['score']}/{i['wkts']}" for i in mine) or "did not bat"}
    a, b = inn["A"]["score"], inn["B"]["score"]
    if len(log) < 4:  # the 4th innings was not needed: one side's single innings beat the other's two
        w = "A" if a > b else "B"
        return inn, w, {"kind": "innings", "n": abs(a - b)}
    bat4 = log[3]["team"]
    opp = other(bat4)
    if inn[bat4]["score"] > inn[opp]["score"]:
        return inn, bat4, {"kind": "wkts", "n": max(wkt_cap(g, bat4) - log[3]["wkts"], 0)}
    if inn[bat4]["score"] == inn[opp]["score"]:
        return inn, None, {"kind": "draw", "n": 0}
    return inn, opp, {"kind": "runs", "n": inn[opp]["score"] - inn[bat4]["score"]}


async def _test_next_innings(ctx, g: TeamGame, bat: str, target: int = 0):
    g.innings += 1
    g.bat, g.target = bat, target
    reset_innings(g)
    g.score = g.tcarry.pop(bat, 0)  # penalties earned while bowling count against this innings
    await prompt_bat(ctx, g)


async def test_end_innings(ctx, g: TeamGame):
    team = g.bat
    g.inn_log.append({"team": team, "score": g.score, "wkts": g.wkts, "balls": g.balls})
    n = len(g.inn_log)
    if n == 1:
        g.first = {"team": team, "score": g.score, "wkts": g.wkts, "balls": g.balls}
        g.order = [team, other(team)]
    bats = [g.players[u] for u in g.teams[team] if g.players[u].batted]
    bowls = [g.players[u] for u in g.teams[other(team)] if g.players[u].balls_bowled]
    star = max(bats, key=lambda p: p.inn_runs, default=None)
    ace = max(bowls, key=lambda p: (p.wickets, -p.runs_conceded), default=None)
    stars = ((f"\n⭐ {nm(star)} · <b>{star.inn_runs}</b> ({star.inn_balls}b)" if star else "")
             + (f"\n🎯 {nm(ace)} · <b>{ace.wickets}/{ace.runs_conceded}</b>" if ace else ""))
    head = (f"<b>『 🏁 INNINGS {n} COMPLETE 』</b>\n{LINE}\n"
            f"<blockquote>{tname(team)} · <b>{g.score}/{g.wkts}</b> ({g.balls // 6}.{g.balls % 6} ov){stars}</blockquote>")
    if n == 1:
        await say(ctx, g.chat_id, head + f"🏏 <b>{tname(other(team))}</b> bat next.")
        await _test_next_innings(ctx, g, other(team))
    elif n == 2:
        first, second = g.inn_log[0]["team"], g.inn_log[1]["team"]
        lead = g.inn_log[0]["score"] - g.inn_log[1]["score"]
        if lead >= TEST_FOLLOW_ON:
            await say(ctx, g.chat_id, head + f"📈 {tname(first)} lead by <b>{lead}</b> runs.")
            await test_ask_followon(ctx, g, lead)
        else:
            diff = (f"{tname(first)} lead by <b>{lead}</b> runs" if lead > 0 else
                    f"{tname(second)} lead by <b>{-lead}</b> runs" if lead < 0 else "Scores are level")
            await say(ctx, g.chat_id, head + f"📈 {diff} · no follow-on.")
            await test_begin_third(ctx, g, False, announce=False)
    elif n == 3:
        bat4 = g.order[3]
        opp = other(bat4)
        target = (sum(i["score"] for i in g.inn_log if i["team"] == opp)
                  - sum(i["score"] for i in g.inn_log if i["team"] == bat4) + 1)
        if target <= 0:  # the side that would bat 4th already has more than the other side's two innings
            await say(ctx, g.chat_id, head + f"🏆 {tname(bat4)} are ahead by an innings — no 4th innings is needed.")
            await t_finish(ctx, g)
            return
        await say(ctx, g.chat_id, head + f"🎯 <b>{tname(bat4)}</b> need <b>{target}</b> to win. "
                                          "If they are bowled out level, the match is drawn.")
        await _test_next_innings(ctx, g, bat4, target)
    else:
        await t_finish(ctx, g)


async def test_ask_followon(ctx, g: TeamGame, lead: int):
    first = g.inn_log[0]["team"]
    g.state = "followon"
    t_schedule(ctx, g)
    await sweep(ctx, g.chat_id)
    cap = g.players[g.captains[first]]
    await say(ctx, g.chat_id,
              f"<b>『 🔁 FOLLOW-ON 』</b>\n{LINE}\n{tname(first)} lead by <b>{lead}</b> runs.\n"
              f"🧢 {nm(cap)}, do you want to enforce the follow-on?\n"
              f"<i>(No answer = no follow-on.)</i>",
              Markup([[Btn("🔁 Enforce follow-on", callback_data="tfo:y"),
                       Btn("🏏 Bat again", callback_data="tfo:n")]]))


async def test_begin_third(ctx, g: TeamGame, follow: bool, announce: bool = True):
    first, second = g.inn_log[0]["team"], g.inn_log[1]["team"]
    g.follow_on = follow
    g.order = [first, second, second, first] if follow else [first, second, first, second]
    if announce:
        await say(ctx, g.chat_id,
                  (f"🔁 <b>FOLLOW-ON ENFORCED!</b> {tname(second)} bat again." if follow else
                   f"▶️ <b>No follow-on.</b> {tname(first)} bat again."))
    await _test_next_innings(ctx, g, g.order[2])


async def tfollow_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    g = tgames.get(q.message.chat_id)
    if not g or g.state != "followon" or len(g.inn_log) < 2:
        return await q.answer("This is no longer possible.", show_alert=True)
    first, uid = g.inn_log[0]["team"], q.from_user.id
    if not (uid in (g.captains.get(first), g.vcs.get(first)) or await is_admin(ctx, g, uid)):
        return await q.answer("Only the leading team's captain (or the host) can decide.", show_alert=True)
    await q.answer()
    follow = q.data.endswith(":y")
    cancel_jobs(ctx, f"tmove:{g.chat_id}")
    g.seq += 1
    _drop_warn(ctx, g)
    g.state = "busy"
    g.__dict__["busy_since"] = time.time()
    g.__dict__["busy_phase"] = "followon"
    try:
        await q.message.delete()
    except Exception:
        pass
    await test_begin_third(ctx, g, follow)


async def _t_finish_test(ctx, g: TeamGame):
    _drop_warn(ctx, g)
    inn, winner, res = test_outcome(g)
    g.test_result = res
    result = (f"🏆 {html.escape(test_result_str(res, tname(winner)), quote=False)}" if winner
              else f"🤝 <b>{test_result_str(res, '')}</b>")
    if winner:
        result = result.replace(tname(winner), f"<b>{tname(winner)}</b>", 1)
    winners = set(g.teams[winner]) if winner else set()
    if winner is None:
        closing = random.choice(TIE_QUOTES)
    else:
        closing = random.choice(CHASE_WIN_QUOTES if res["kind"] == "wkts" else DEFEND_WIN_QUOTES)
    ps = list(g.players.values())
    pool = [p for p in ps if p.uid in winners] or ps
    potm = max(pool, key=lambda p: p.runs + 5 * p.wickets)
    orange = max(ps, key=lambda p: p.runs)
    orange = orange if orange.runs else None
    purple = max(ps, key=lambda p: (p.wickets, -p.runs_conceded))
    purple = purple if purple.wickets else None
    reward_txt = save_match(ps, orange, purple, potm, winners, chat_id=g.chat_id,
                            kind="tour" if getattr(g, "tour", None) else "team")
    h2h_record("team", [(x, g.players[x].name, y, g.players[y].name,
                         x if winner == "A" else y if winner == "B" else None)
                        for x in g.teams["A"] for y in g.teams["B"] if x in g.players and y in g.players])
    outs = None if so_text else (set(getattr(g, "all_out", set())) | set(g.out))  # None: no not-out stars after a Super Over
    card = team_final_card(g, inn, outs, result, closing, orange, purple, potm)
    rewards = (f"🎁 <b>REWARDS</b>\n{reward_txt}\n\n"
               + f"🏆 <b>MATCH COMPLETED</b>\n<i>“{rq(FAREWELL_QUOTES)}”</i>")
    bet_txt = team_bets_settle(g, winner)
    cleanup_team(ctx, g)
    await send_potm(ctx, g.chat_id, potm)
    await say_card(ctx, g.chat_id, "scorecard", card)
    if bet_txt:
        await say_long(ctx, g.chat_id, bet_txt)
    await say_long(ctx, g.chat_id, rewards,
                   None if g.tour else Markup([[Btn("🔄 Play Again", callback_data="t:again2" if g.duo else "t:again"),
                                                Btn("🎮 More Modes", callback_data="other")]]))
    if g.tour:
        try:
            import tournament_mode
            await tournament_mode.on_finish(ctx, g, winner, inn)
        except Exception as e:
            logging.getLogger("cricket").exception("tournament result hook failed: %s", e)
        finally:
            persist_live_team_matches()
    else:
        try:
            import club_mode
            await club_mode.on_team_finish(ctx, g, winner, inn)
        except Exception as e:
            logging.getLogger("cricket").exception("club result hook failed: %s", e)


# =====================================================================
#            SCORECARD TABLES  (monospace tables, scoreboard style)
# =====================================================================
def _short(name: str, width: int = 10) -> str:
    """Name that lines up in a monospace table: fancy letters -> plain, emoji and decorations dropped."""
    t = unicodedata.normalize("NFKC", name or "")
    t = "".join(ch for ch in t if ch.isalnum() or ch in " ._-'")
    t = " ".join(t.split())
    return t[:width].rstrip() or "Player"


def _pre_table(head: list, rows: list) -> str:
    """Monospace table: first column left-aligned, the rest right-aligned."""
    cols = len(head)
    w = [max(len(str(r[i])) for r in [head] + rows) for i in range(cols)]

    def line(cells):
        return " ".join(str(c).ljust(w[i]) if i == 0 else str(c).rjust(w[i]) for i, c in enumerate(cells))
    body = [line(head), "─" * len(line(head))] + [line(r) for r in rows]
    return "<pre>" + html.escape("\n".join(body), quote=False) + "</pre>"


def _bat_table(players, outs=None) -> str:
    """Batting table (+ 'Did not bat' line). `outs` = uids that were dismissed; the rest get a * (not out).
    With outs=None no stars are shown."""
    rows, dnb = [], []
    for p in players:
        if not p.batted:
            dnb.append(html.escape(_short(p.name)))
            continue
        sr = p.runs / p.balls * 100 if p.balls else 0
        star = "*" if outs is not None and p.uid not in outs else ""
        rows.append([_short(p.name, 9) + star, p.runs, p.balls, p.fours, p.sixes, f"{sr:.0f}"])
    text = _pre_table(["Batter", "R", "B", "4s", "6s", "SR"], rows) if rows else ""
    if dnb:
        text += f"<i>Did not bat: {', '.join(dnb)}</i>\n"
    return text


def _bowl_table(players) -> str:
    rows = []
    for p in players:
        if not p.balls_bowled:
            continue
        eco = p.runs_conceded / (p.balls_bowled / 6)
        rows.append([_short(p.name, 9), f"{p.balls_bowled // 6}.{p.balls_bowled % 6}", p.runs_conceded,
                     p.wickets, f"{eco:.1f}"])
    return _pre_table(["Bowler", "O", "R", "W", "Eco"], rows) if rows else ""


def _score_table(g, inn: dict) -> str:
    """Team | Score | Overs | RR for the sides that have batted. inn: {side: {score, wkts, balls}}."""
    rows = []
    for t in "AB":
        i = inn.get(t)
        if not i:
            continue
        rr = i["score"] * 6 / i["balls"] if i["balls"] else 0
        rows.append([_short(_team_plain(g, t), 10), f"{i['score']}/{i['wkts']}",
                     f"{i['balls'] // 6}.{i['balls'] % 6}", f"{rr:.2f}"])
    return _pre_table(["Team", "Score", "Overs", "RR"], rows) if rows else ""


def _box(items: list, w: int = 34) -> str:
    """ONE monospace box. items: text lines, "=" = heavy divider, "-" = light divider."""
    out = ["╔" + "═" * (w + 2) + "╗"]
    for it in items:
        if it == "=":
            out.append("╠" + "═" * (w + 2) + "╣")
        elif it == "-":
            out.append("╟" + "─" * (w + 2) + "╢")
        else:
            out.append("║ " + it.ljust(w) + " ║")
    out.append("╚" + "═" * (w + 2) + "╝")
    return "<pre>" + html.escape("\n".join(out), quote=False) + "</pre>"


def _plain(text: str) -> str:
    """HTML result text -> plain text for the box (tags and emoji removed)."""
    t = html.unescape(re.sub(r"<[^>]+>", "", text or ""))
    t = "".join(ch for ch in t if not (ord(ch) >= 0x1F000 or 0x2600 <= ord(ch) <= 0x27BF or ord(ch) in (0xFE0F, 0x200D)))
    return " ".join(t.split())


def _bat_rows(players, outs=None) -> list:
    import textwrap
    head = f"{'BATTER':<12}{'R':>4}{'B':>4}{'4s':>3}{'6s':>3}{'SR':>5}"
    rows, dnb = [], []
    for p in players:
        if not p.batted:
            dnb.append(_short(p.name, 10))
            continue
        sr = p.runs / p.balls * 100 if p.balls else 0
        star = "*" if outs is not None and p.uid not in outs else ""
        rows.append(f"{(_short(p.name, 11) + star):<12}{p.runs:>4}{p.balls:>4}{p.fours:>3}{p.sixes:>3}{sr:>5.0f}")
    items = [head, "-"] + (rows or ["—"])
    if dnb:
        items += ["-"] + textwrap.wrap("DNB: " + ", ".join(dnb), 34)
    return items


def _bowl_rows(players) -> list:
    rows = []
    for p in players:
        if not p.balls_bowled:
            continue
        eco = p.runs_conceded / (p.balls_bowled / 6)
        rows.append(f"{_short(p.name, 11):<12}{str(p.balls_bowled // 6) + '.' + str(p.balls_bowled % 6):>4}"
                    f"{p.runs_conceded:>4}{p.wickets:>3}{eco:>8.1f}")
    if not rows:
        return []
    return ["-", f"{'BOWLER':<12}{'O':>4}{'R':>4}{'W':>3}{'ECO':>8}", "-"] + rows


_SC = dict(zip("abcdefghijklmnopqrstuvwxyz", "ᴀʙᴄᴅᴇꜰɢʜɪᴊᴋʟᴍɴᴏᴘǫʀsᴛᴜᴠᴡxʏᴢ"))


def _sc(text: str) -> str:
    """small-caps label (plain letters only; digits and symbols stay)."""
    return "".join(_SC.get(ch, ch) for ch in text.lower())


def _pname(p, n: int = 26) -> str:
    return html.escape((p.name or "Player").strip()[:n].strip(), quote=False)


def team_final_card(g, inn: dict, outs, result: str, closing: str, orange, purple, potm) -> str:
    """GPL-style tree scorecard: one block per player (batting + bowling), team headers, quote, awards."""
    out = [f"<b>『 🏁 {_sc('match over')} 』</b>  <i>· {g.overs} {_sc('over' + ('s' if g.overs != 1 else ''))} {_sc('a side')}</i>",
           f"<blockquote>{result}\n<i>“{html.escape(closing, quote=False)}”</i></blockquote>"]
    for t in "AB":
        i = inn[t]
        rr = i["score"] * 6 / i["balls"] if i["balls"] else 0
        out += [f"{ICON[t]} <b>{html.escape(_team_plain(g, t)).upper()}</b> ➜ <b>{i['score']}/{i['wkts']}</b> "
                f"· ⏳ {i['balls'] // 6}.{i['balls'] % 6} {_sc('ov')} • {_sc('rr')} {rr:.2f}"]
        blk = []
        bats = [g.players[u] for u in g.teams[t] if u in g.players]
        bowls = [g.players[u] for u in g.teams[other(t)] if u in g.players]
        for p in bats:
            det = []
            if not p.batted:
                tag = "⏳"
            else:
                dead = outs is not None and p.uid in outs
                tag = "🎯" if dead else ("🟢" if outs is not None else "🏏")
                sr = p.runs / p.balls * 100 if p.balls else 0
                extra = (f" · {p.fours}×4" if p.fours else "") + (f" · {p.sixes}×6" if p.sixes else "")
                det.append(f"🏏 <b>{p.runs}</b> ({p.balls}) · {_sc('sr')} {sr:.1f}{extra}"
                           + ("" if dead or outs is None else " · <i>not out</i>"))
            if p.balls_bowled:
                det.append(_bowl_line(p))
            if not det:
                det = [f"🏏 <i>{_sc('did not bat')}</i>"]
            blk += [f"👤 <b>{_pname(p)}</b> {tag}"]
            blk += [("├ " if k < len(det) - 1 else "└ ") + d for k, d in enumerate(det)]
            blk.append("")
        out.append("<blockquote>" + "\n".join(blk).rstrip("\n") + "</blockquote>")
    out += [f"<blockquote>🟠 <b>{_sc('orange cap')}</b> ➜ {nm(orange) + f' · {orange.runs} runs' if orange else '—'}",
            f"🟣 <b>{_sc('purple cap')}</b> ➜ {nm(purple) + f' · {purple.wickets} wickets' if purple else '—'}",
            f"🏆 <b>{_sc('player of the match')}</b> ➜ {nm(potm)}</blockquote>"]
    return "\n".join(out)


def _bowl_line(p) -> str:
    if not p.balls_bowled:
        return f"🥎 <i>{_sc('did not bowl')}</i>"
    eco = p.runs_conceded / (p.balls_bowled / 6)
    return (f"🥎 <b>{p.wickets}</b>W · {p.runs_conceded}R · {p.balls_bowled // 6}.{p.balls_bowled % 6} ov · "
            f"{_sc('eco')} {eco:.1f}")


def card_line(p: Player) -> str:
    bat = f"<b>{p.runs}</b> ({p.balls})" if p.batted else "DNB"
    bowl = (f" · 🎯 {p.wickets}/{p.runs_conceded} ({p.balls_bowled // 6}.{p.balls_bowled % 6})"
            if p.balls_bowled else "")
    return f"• {nm(p)} — {bat}{bowl}"


# =====================================================================
#            TEAM MATCH BETTING  (/bet - open during the 1st innings)
# =====================================================================
# Stakes are taken from the player's Cash straight away and stored in g.bets (uid -> (team, amount, name)).
# Winning side: stake x2 back. Tie: stake refunded. Match stopped without a result: cleanup_team refunds.
# Tournament matches don't use this - they have /predict (see tournament_mode.py).
BET_AMOUNTS = (500, 1000, 2500, 5000)
BET_MIN = 100


def _bet_open(g) -> bool:
    return (not g.tour) and not g.so and g.innings == 1 and g.first is None and g.state in PLAY_STATES


def team_bet_pool(g) -> dict:
    pool = {"A": [0, 0], "B": [0, 0]}  # side -> [people, total stake]
    for _uid, (s, amt, _n) in g.bets.items():
        pool[s][0] += 1
        pool[s][1] += amt
    return pool


def team_bet_place(g, user, side: str, amount: int):
    """-> (ok, message). The cash check and the deduction happen with no await in between."""
    if g.tour:
        return False, "🏆 Tournament matches use /predict (before the match starts)."
    if not _bet_open(g):
        return False, "🚫 Betting is only open during the 1st innings."
    if side not in ("A", "B"):
        return False, "🚫 Pick Team A or Team B."
    if amount < BET_MIN:
        return False, f"🚫 The minimum bet is {BET_MIN:,} 💵."
    own = "A" if user.id in g.teams["A"] else "B" if user.id in g.teams["B"] else None
    if own and own != side:
        return False, "🚫 You can't bet against your own team."
    old = g.bets.get(user.id)
    if old and old[0] != side:
        return False, f"🚫 You already bet on Team {old[0]}."
    have = cash_total(user.id)
    if amount > have:
        return False, f"🚫 Not enough Cash. You have {have:,} 💵."
    cash_add(user.id, -amount, user.full_name)
    total = amount + (old[1] if old else 0)
    g.bets[user.id] = (side, total, user.full_name)
    try:
        persist_live_team_matches()
    except Exception:
        pass
    return True, f"✅ Bet placed: {total:,} 💵 on Team {side}. A win pays {total * 2:,} 💵."


def team_bets_settle(g, winner) -> str:
    """Pays out (or refunds) every bet of a finished team match and returns the announcement ('' if no bets)."""
    bets, g.bets = dict(g.bets), {}
    if not bets:
        return ""
    if winner is None:
        for uid, (_s, amt, name) in bets.items():
            cash_add(uid, amt, name)
        return (f"<b>『 🎰 BETS 』</b>\n{LINE}\n<blockquote>🤝 The match was tied - all stakes were refunded.</blockquote>")
    won, lost = [], 0
    for uid, (s, amt, name) in bets.items():
        if s == winner:
            cash_add(uid, amt * 2, name)
            won.append(f"• {link(uid, name)} · +{amt:,} 💵")
        else:
            lost += 1
    body = "\n".join(won[:15]) + (f"\n…and {len(won) - 15} more" if len(won) > 15 else "") if won else "Nobody backed the winner."
    return (f"<b>『 🎰 BET RESULTS 』</b>\n{LINE}\n<blockquote>🏆 Team {winner} won\n{body}</blockquote>"
            f"💸 {lost} bet{'s' if lost != 1 else ''} lost")


def _bet_panel(g):
    pool = team_bet_pool(g)
    text = (f"<b>『 🎰 MATCH BETTING 』</b>\n{LINE}\n"
            f"<blockquote>🔴 Team A · <b>{pool['A'][0]}</b> bet(s) · {pool['A'][1]:,} 💵\n"
            f"🔵 Team B · <b>{pool['B'][0]}</b> bet(s) · {pool['B'][1]:,} 💵</blockquote>"
            f"Tap an amount to back a team. A win pays <b>2x</b>, a tie refunds you.\n"
            f"Open during the 1st innings · or type <code>/bet A 1000</code>")
    rows = [[Btn(f"{'🔴' if s == 'A' else '🔵'} {s} · {a:,}", callback_data=f"tbet:{s}:{a}") for a in BET_AMOUNTS]
            for s in "AB"]
    return text, Markup(rows)


async def bet_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/bet  (panel)  or  /bet [A|B] [amount]  - back a team during the 1st innings of a team match."""
    msg, user = update.message, update.effective_user
    g = tgames.get(msg.chat_id)
    if not g:
        return await msg.reply_text("🎰 There is no team match running here. Tournament matches use /predict.")
    if g.tour:
        return await msg.reply_text("🏆 Tournament matches use /predict (before the match starts).")
    args = ctx.args or []
    if len(args) >= 2 and args[0].upper() in ("A", "B") and args[1].isdigit():
        ok, text = team_bet_place(g, user, args[0].upper(), int(args[1]))
        return await msg.reply_text(text)
    if not _bet_open(g):
        return await msg.reply_text("🚫 Betting is only open during the 1st innings of a team match.")
    text, markup = _bet_panel(g)
    await msg.reply_text(text, parse_mode=HTML, reply_markup=markup)


async def tbet_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    g = tgames.get(q.message.chat_id)
    _, side, amt = q.data.split(":")
    if not g:
        return await q.answer("This match is over.", show_alert=True)
    ok, text = team_bet_place(g, q.from_user, side, int(amt))
    await q.answer(text, show_alert=True)
    if ok:
        try:
            ptext, markup = _bet_panel(g)
            await q.message.edit_text(ptext, parse_mode=HTML, reply_markup=markup)
        except Exception:
            pass


async def _send_team_poster(ctx, g, inn, result_html, potm):
    """The Matrix Cricket Bot scorecard poster (graphics.py) for a finished Team match."""
    try:
        import graphics as msc

        def side(t):
            ps = [g.players[u] for u in g.teams[t] if u in g.players]
            return ([(p.name, p.runs, p.balls) for p in ps if p.batted],
                    [(p.name, p.wickets, p.runs_conceded) for p in ps if p.balls_bowled])
        teams = []
        for t in "AB":
            bat, bowl = side(t)
            teams.append({"name": f"Team {t}", "score": inn[t]["score"], "wkts": inn[t]["wkts"],
                          "balls": inn[t]["balls"], "bat": bat, "bowl": bowl})
        text = html.unescape(re.sub(r"<[^>]+>", "", result_html)).strip()
        async with Generating(ctx, g.chat_id, "📊 <b>Generating scorecard...</b>"):
            png = await asyncio.to_thread(msc.summary_png, "TEAM MATCH", None, teams, text, potm.name,
                                          "MODE", "TEAM A VS TEAM B")
        await _retry(ctx.bot.send_photo, g.chat_id, png)
    except Exception:
        logging.getLogger("cricket").exception("team match poster failed")


_SO_STATS = ("runs", "balls", "fours", "sixes", "wickets", "balls_bowled", "runs_conceded",
             "wkt_streak", "fifties", "hundreds", "ducks", "hattricks")


def _so_summary(g: TeamGame, winner) -> str:
    rounds = "\n".join(f"Super Over {i}: {line}" for i, line in enumerate(g.so_log, 1))
    head = (f"🏆 {tname(winner)} won the <b>Super Over</b>!" if winner
            else "🤝 <b>MATCH TIED</b> even after the Super Over!")
    return f"🤝 Scores were level · {head}\n<i>{rounds}</i>"


def _so_restore(g: TeamGame):
    """After the Super Over: the normal match's scores, player stats and overs come back."""
    m = g.so_main or {}
    for uid, snap in (g.so_snap or {}).items():
        p = g.players.get(int(uid))
        if p:
            p.__dict__.update(snap)
    for k, v in (g.__dict__.pop("so_stash", None) or {}).items():
        if v is None:
            g.__dict__.pop(k, None)
        else:
            g.__dict__[k] = v
    g.overs = g.so_overs or g.overs
    g.first = dict(m.get("first") or g.first)
    g.innings, g.bat = 2, m.get("bat", other(g.first["team"]))
    g.score, g.wkts, g.balls = m.get("score", 0), m.get("wkts", 0), m.get("balls", 0)
    g.target = g.first["score"] + 1
    g.so = 0
    g.so_snap = {}


async def start_super_over(ctx, g: TeamGame):
    """The normal match is tied (or the last Super Over was): play 1 over a side, 2 wickets, captains pick again.
    The side that batted second in the match bats first; each further round swaps the order."""
    cancel_jobs(ctx, f"tmove:{g.chat_id}")
    if not g.so:  # first Super Over: remember the tied match and park every player's stats
        g.so_overs = g.overs
        g.so_main = {"first": dict(g.first), "bat": g.bat, "score": g.score, "wkts": g.wkts, "balls": g.balls}
        g.so_snap = {str(u): dict(p.__dict__) for u, p in g.players.items()}
        g.so_log = []
        g.__dict__["so_stash"] = {k: g.__dict__.get(k) for k in ("log", "worm")}  # ball log + worm of the match
        first_bat = g.bat
        intro = (f"<b>『 ⚡ MATCH TIED · SUPER OVER 』</b>\n{LINE}\n"
                 f"<blockquote>{tname(g.first['team'])} <b>{g.first['score']}/{g.first['wkts']}</b> · "
                 f"{tname(g.bat)} <b>{g.score}/{g.wkts}</b>\nScores are level!</blockquote>")
    else:  # level again: the side that batted second last time goes first now
        first_bat = g.bat
        intro = (f"<b>『 ⚡ SUPER OVER TIED · ANOTHER ONE 』</b>\n{LINE}\n"
                 f"<blockquote>{g.so_log[-1]}\nStill level!</blockquote>")
    g.so += 1
    for p in g.players.values():  # clean slate: the Super Over's own runs, balls and wickets
        for k in _SO_STATS:
            setattr(p, k, 0)
        p.batted = False
    g.__dict__.pop("log", None)   # the Super Over gets its own ball log / worm (innings numbers repeat)
    g.__dict__.pop("worm", None)
    g.overs = 1
    g.innings, g.bat = 1, first_bat
    g.first, g.target = None, 0
    g.carry = 0
    g.__dict__.pop("wkt_bonus", None)
    reset_innings(g)
    await say(ctx, g.chat_id, intro + f"\n🏏 <b>1 over a side</b> · <b>{SUPER_OVER_WKTS}</b> wickets and the innings ends\n"
                                     f"🔁 Captains, pick your batters and a bowler again.\n"
                                     f"{tname(first_bat)} bat first.")
    await prompt_bat(ctx, g)


async def t_finish(ctx, g: TeamGame):
    if g.test:
        await _t_finish_test(ctx, g)
        return
    _drop_warn(ctx, g)
    so_winner, so_text = None, ""
    if g.so:  # a Super Over round has just finished
        f = g.first
        g.so_log.append(f"{tname(f['team'])} <b>{f['score']}/{f['wkts']}</b> · "
                        f"{tname(g.bat)} <b>{g.score}/{g.wkts}</b>")
        if g.score == f["score"] and g.so < SUPER_OVER_MAX:
            await start_super_over(ctx, g)  # level again: another Super Over
            return
        if g.score != f["score"]:
            so_winner = g.bat if g.score > f["score"] else f["team"]
        so_text = _so_summary(g, so_winner)
        _so_restore(g)  # back to the normal match's scores, stats and overs
    elif SUPER_OVER_ON and g.first and g.score == real_par(g):
        await start_super_over(ctx, g)  # the match is tied
        return
    f = g.first
    par = f["score"] if so_text else real_par(g)  # after rain the DLS par replaces the 1st innings score
    inn = {f["team"]: f, g.bat: {"score": g.score, "wkts": g.wkts, "balls": g.balls}}
    if so_text:
        winner = so_winner
        result = so_text
    elif g.score > par:
        winner = g.bat
        wk = wkt_cap(g, winner) - g.wkts
        result = (f"🏆 {tname(winner)} won by <b>{wk}</b> wicket{'s' if wk != 1 else ''} "
                  f"({g.overs * 6 - g.balls} balls left)")
    elif g.score < par:
        winner = f["team"]
        result = f"🏆 {tname(winner)} won by <b>{par - g.score}</b> runs"
    else:
        winner, result = None, "🤝 <b>MATCH TIED!</b>"
    if g.real and (g.dls or {}).get("done") and not so_text:
        result += " <i>(DLS method)</i>"
    winners = set(g.teams[winner]) if winner else set()
    g.so_text = so_text  # read by tournament_mode.on_finish
    if winner is None:
        closing = random.choice(TIE_QUOTES)
    elif so_text:
        closing = random.choice(CLOSE_QUOTES)
    elif winner == g.bat:  # the chasing side won
        left = wkt_cap(g, winner) - g.wkts
        closing = random.choice(CLOSE_QUOTES if left <= 1 else CHASE_WIN_QUOTES)
    else:
        closing = random.choice(CLOSE_QUOTES if f["score"] - g.score <= 5 else DEFEND_WIN_QUOTES)

    ps = list(g.players.values())
    pool = [p for p in ps if p.uid in winners] or ps
    potm = max(pool, key=lambda p: p.runs + 5 * p.wickets)
    orange = max(ps, key=lambda p: p.runs)
    orange = orange if orange.runs else None
    purple = max(ps, key=lambda p: (p.wickets, -p.runs_conceded))
    purple = purple if purple.wickets else None
    dummy = bool(g.__dict__.get("dummy"))
    reward_txt = "Test match: nothing was saved." if dummy else save_match(ps, orange, purple, potm, winners, chat_id=g.chat_id,
                             kind="tour" if getattr(g, "tour", None) else "team")
    if not dummy:
        h2h_record("team", [(x, g.players[x].name, y, g.players[y].name,
                         x if winner == "A" else y if winner == "B" else None)
                        for x in g.teams["A"] for y in g.teams["B"] if x in g.players and y in g.players])
    outs = None if so_text else (set(getattr(g, "all_out", set())) | set(g.out))
    card = team_final_card(g, inn, outs, result, closing, orange, purple, potm)
    rewards = (f"🎁 <b>REWARDS</b>\n{reward_txt}\n\n"
               + f"🏆 <b>MATCH COMPLETED</b>\n<i>“{rq(FAREWELL_QUOTES)}”</i>")
    bet_txt = "" if dummy else team_bets_settle(g, winner)  # pay the bets before cleanup_team would refund them
    cleanup_team(ctx, g)
    await send_potm(ctx, g.chat_id, potm)
    await say_card(ctx, g.chat_id, "scorecard", card)  # scorecard image + scorecard text together
    if bet_txt:
        await say_long(ctx, g.chat_id, bet_txt)
    await say_long(ctx, g.chat_id, rewards,
                   None if g.tour else Markup([[Btn("🔄 Play Again", callback_data="t:again2" if g.duo else "t:again"),
                                                Btn("🎮 More Modes", callback_data="other")]]))
    if g.tour:  # tournament match: record the result, update the points table
        try:
            import tournament_mode
            await tournament_mode.on_finish(ctx, g, winner, inn)
        except Exception as e:  # a tournament bug must never break the match flow
            logging.getLogger("cricket").exception("tournament result hook failed: %s", e)
        finally:
            persist_live_team_matches()
    elif not dummy:  # a normal Team match between two clubs' players: record it if it is a scheduled club fixture
        try:
            import club_mode
            await club_mode.on_team_finish(ctx, g, winner, inn)
        except Exception as e:  # a club bug must never break the match flow
            logging.getLogger("cricket").exception("club result hook failed: %s", e)


# =====================================================================
#                      1v1 DUEL  (/1v1)
# =====================================================================
# Someone sends /1v1, a challenge card appears with an "Accept Challenge" button. The first person
# to tap it plays: a coin toss decides who bats first, each batter bats until out (the other player
# bowls by DM, exactly like solo mode) and the higher score wins. It runs on the solo engine.
DUEL_SECONDS = 120


def duel_format(g: Game) -> str:
    return f"{g.duel_overs} overs each (or until you get out)" if g.duel_overs else "Unlimited: bat until you get out"


def duel_kb(g: Game):
    label = g.duel_overs or "Unlimited"
    return Markup([[Btn("⚔️ Accept Challenge", callback_data="duel:accept")],
                   [Btn(f"🔢 Overs: {label}", callback_data="duel:overs")]])


async def duel_overs_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """The Overs button under a 1v1 challenge: only the challenger can change it."""
    q = update.callback_query
    g = games.get(q.message.chat_id)
    if not g or not g.duel or g.state != "lobby":
        return await q.answer("This challenge is no longer open.", show_alert=True)
    if q.from_user.id != g.host_id:
        return await q.answer("Only the challenger can set the overs.", show_alert=True)
    await q.answer()
    part = q.data.split(":")
    if part[1] == "overs":  # show the choices
        kb = Markup([[Btn("2", callback_data="duel:ov:2"), Btn("5", callback_data="duel:ov:5"),
                      Btn("10", callback_data="duel:ov:10")],
                     [Btn("♾ Unlimited", callback_data="duel:ov:0")]])
        try:
            await q.edit_message_reply_markup(reply_markup=kb)
        except TelegramError:
            pass
        return
    g.duel_overs = int(part[2])
    try:
        if q.message.caption is not None:
            await q.edit_message_caption(caption=duel_text(g), parse_mode=HTML, reply_markup=duel_kb(g))
        else:
            await q.edit_message_text(duel_text(g), parse_mode=HTML, reply_markup=duel_kb(g))
    except TelegramError:
        pass


def duel_text(g: Game) -> str:
    return (f"<b>『 ⚔️ 1V1 CHALLENGE 』</b>\n{LINE}\n"
            f"👤 Challenger : {nm(g.players[g.host_id])}\n"
            f"🏏 Format - {duel_format(g)}\n\n"
            f"⏳ Challenge auto closes in <b>{DUEL_SECONDS} seconds</b>.\n"
            f"Tap the button below to accept the challenge 👇")


def _start_dm_kb(ctx):
    return Markup([[Btn("💬 Start Bot in DM", url=f"https://t.me/{ctx.bot.username}?start=welcome")]])


def running_blockers(chat_id: int, update=None) -> list:
    """Why a new match can't start in this chat (empty list = free)."""
    out = []
    if chat_id in games:
        out.append(f"solo/1v1 ({games[chat_id].state})")
    if chat_id in tgames:
        out.append(f"team ({tgames[chat_id].state})")
    # Only a RUNNING auction blocks games. Setting one up / player registration (status "lobby")
    # must not stop people from playing in the group.
    if auction_mode:
        a = auction_mode.active_auction(chat_id)
        if a and a.status == "running":
            out.append("auction")
    return out


def busy_text(blockers: list) -> str:
    if blockers == ["auction"]:
        return ("🔨 An auction is running in this group. Games are on hold until it ends. "
                "The auctioneer, owner or a sudo user can stop it with /endgame.")
    return ("⚠️ A match is already running in this group (" + ", ".join(blockers) + "). "
            "Finish it first, or ask the host / an admin to use /endgame.")


async def duel_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/1v1 - open a challenge anyone in the group can accept."""
    chat, user, msg = update.effective_chat, update.effective_user, update.message
    blockers = running_blockers(chat.id, update)
    if blockers:
        await msg.reply_text(busy_text(blockers))
        return
    try:  # the bowler plays by DM, so the bot must be able to message the challenger
        await ctx.bot.send_message(user.id, "⚔️ Your 1v1 challenge is live! I'll DM you here when it's "
                                            "your turn to bowl.")
    except Forbidden:
        await msg.reply_text("Start me in DM first (so I can message you when you bowl), "
                             "then send /1v1 again 👇", reply_markup=_start_dm_kb(ctx))
        return
    g = Game(chat.id, user.id, user.full_name, spell=10 ** 9, spam_free=True,
             chat_title=chat.title or "")
    g.duel, g.state = True, "lobby"
    g.players[user.id] = Player(user.id, user.full_name)
    ug_add(user.id, chat.id)
    games[chat.id] = g
    g.duel_msg = await say_media(ctx, chat.id, "duel", duel_text(g), duel_kb(g))
    ctx.job_queue.run_once(duel_expire, DUEL_SECONDS, data=chat.id, name=f"duel:{chat.id}")


async def duel_expire(ctx):
    g = games.get(ctx.job.data)
    if not g or not g.duel or g.state != "lobby":
        return
    msg = g.duel_msg
    cleanup(ctx, g)
    text = (f"⌛ <b>1v1 challenge closed.</b>\nNobody accepted {link(g.host_id, g.host_name)}'s challenge "
            f"in {DUEL_SECONDS} seconds.")
    try:
        await edit_any(msg, text)
    except Exception:
        await say(ctx, g.chat_id, text)


async def duel_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    chat_id, user = q.message.chat_id, q.from_user
    g = games.get(chat_id)
    if not g or not g.duel or g.state != "lobby":
        await q.answer("This challenge is no longer open.", show_alert=True)
        return
    if user.id == g.host_id:
        await q.answer("You can't accept your own challenge 😄", show_alert=True)
        return
    try:
        await ctx.bot.send_message(user.id, "✅ Challenge accepted! I'll DM you here when it's your turn to bowl.")
    except Forbidden:
        await q.answer("Open the bot in DM and press Start first, then tap Accept again.", show_alert=True)
        await say(ctx, chat_id, f"⚠️ {link(user.id, user.full_name)}, start me in DM first, "
                                "then tap <b>Accept Challenge</b> again 👇", _start_dm_kb(ctx))
        return
    g.state = "starting"  # nobody else can take the challenge now
    cancel_jobs(ctx, f"duel:{chat_id}")
    g.players[user.id] = Player(user.id, user.full_name)
    ug_add(user.id, chat_id)
    await q.answer()
    await edit_any(q.message, f"<b>『 ⚔️ 1V1 CHALLENGE 』</b>\n{LINE}\n"
                              f"{link(g.host_id, g.host_name)}  🆚  {link(user.id, user.full_name)}\n"
                              "✅ Accepted")
    await say_tmp(ctx, chat_id, f"🍃 {link(user.id, user.full_name)} has accepted the challenge!", tag="toss")
    await start_duel(ctx, g)


DUEL_TOSS_SECONDS = 30


async def start_duel(ctx, g: Game):
    """1v1 has no toss: who bats first is random and play starts at once. /vsbot keeps its toss."""
    g.order = list(g.players)
    if not g.ai:
        random.shuffle(g.order)
        return await duel_begin(ctx, g, "bat")
    g.duel_caller = g.host_id if g.ai else random.choice(g.order)
    g.state = "toss"
    caller = g.players[g.duel_caller]
    await say_tmp(ctx, g.chat_id,
              f"<b>『 🪙 TOSS TIME 』</b>\n{LINE}\n{nm(caller)} calls the toss. Heads or Tails? 👇\n"
              f"⏳ Auto-called in {DUEL_TOSS_SECONDS}s.",
              Markup([[Btn("🪙 Heads", callback_data="duel:toss:H"),
                       Btn("🪙 Tails", callback_data="duel:toss:T")]]), tag="toss")
    # named duel:<chat> so cleanup() cancels it if the match is ended
    ctx.job_queue.run_once(duel_toss_timeout, DUEL_TOSS_SECONDS, data=g.chat_id,
                           name=f"duel:{g.chat_id}")


async def duel_toss_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    chat_id, user = q.message.chat_id, q.from_user
    g = games.get(chat_id)
    if not g or not g.duel or g.state != "toss":
        await q.answer("There's no toss to call.", show_alert=True)
        return
    if user.id != g.duel_caller:
        await q.answer(f"Only {g.players[g.duel_caller].name} calls the toss.", show_alert=True)
        return
    await q.answer()
    call = q.data.split(":")[2]
    try:
        await q.message.edit_reply_markup(reply_markup=None)  # remove the buttons
    except TelegramError:
        pass
    await duel_toss_flip(ctx, g, call)


async def duel_toss_timeout(ctx):
    g = games.get(ctx.job.data)
    if not g or not g.duel or g.state != "toss":
        return
    call = random.choice("HT")
    await say_tmp(ctx, g.chat_id, f"⏱ {nm(g.players[g.duel_caller])} didn't call in time "
                              f"— auto-called {'Heads' if call == 'H' else 'Tails'}.", tag="toss")
    await duel_toss_flip(ctx, g, call)


async def duel_toss_flip(ctx, g: Game, call: str):
    cancel_jobs(ctx, f"duel:{g.chat_id}")
    g.state = "starting"  # blocks a double tap
    names = {"H": "Heads", "T": "Tails"}
    caller_id = g.duel_caller
    other_id = next(u for u in g.order if u != caller_id)
    coin = random.choice("HT")
    winner_id = caller_id if coin == call else other_id
    loser_id = other_id if winner_id == caller_id else caller_id
    g.order = [winner_id, loser_id]  # order[0] = toss winner (final order is set after their choice)
    winner = g.players[winner_id]
    await sweep(ctx, g.chat_id)  # the "TOSS TIME" call and the acceptance note are done
    toss = await say_tmp(ctx, g.chat_id, "🪙 <b>TOSS TIME!</b> Flipping the coin...", tag="toss")
    await asyncio.sleep(2)
    await edit_any(toss, f"🪙 <b>TOSS</b>\n{LINE}\n"
                         f"{nm(g.players[caller_id])} called <b>{names[call]}</b> — it's <b>{names[coin]}</b>!\n"
                         f"🏆 {nm(winner)} wins the toss.")
    g.state = "toss_choice"
    ctx.application.create_task(_duel_ask(ctx, g, winner))  # background: never freezes the bot


async def _duel_ask(ctx, g: Game, winner):
    await asyncio.sleep(3)  # let everyone read the toss result
    if games.get(g.chat_id) is not g or g.state != "toss_choice":  # the match was ended meanwhile
        return
    if g.ai and winner.uid == g.ai_uid:  # the AI decides for itself
        await duel_begin(ctx, g, random.choice(("bat", "bowl")))
        return
    await sweep(ctx, g.chat_id)  # result goes away, then the choice is asked
    await say_tmp(ctx, g.chat_id,
                  f"{nm(winner)}, will you bat or bowl first? 👇\n⏳ Auto-bat in {DUEL_TOSS_SECONDS}s.",
                  Markup([[Btn("🏏 Bat", callback_data="duel:opt:bat"),
                           Btn("🎯 Bowl", callback_data="duel:opt:bowl")]]), tag="toss")
    ctx.job_queue.run_once(duel_opt_timeout, DUEL_TOSS_SECONDS, data=g.chat_id,
                           name=f"duel:{g.chat_id}")


async def duel_opt_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    chat_id, user = q.message.chat_id, q.from_user
    g = games.get(chat_id)
    if not g or not g.duel or g.state != "toss_choice":
        await q.answer("There's no toss decision to make.", show_alert=True)
        return
    if user.id != g.order[0]:
        await q.answer(f"Only {g.players[g.order[0]].name} (the toss winner) chooses.", show_alert=True)
        return
    await q.answer()
    try:
        await q.message.edit_reply_markup(reply_markup=None)
    except TelegramError:
        pass
    await duel_begin(ctx, g, q.data.split(":")[2])


async def duel_opt_timeout(ctx):
    g = games.get(ctx.job.data)
    if not g or not g.duel or g.state != "toss_choice":
        return
    await say_tmp(ctx, g.chat_id, f"⏱ {nm(g.players[g.order[0]])} didn't choose in time — batting first.", tag="toss")
    await duel_begin(ctx, g, "bat")


async def duel_begin(ctx, g: Game, choice: str):
    cancel_jobs(ctx, f"duel:{g.chat_id}")
    g.state = "starting"
    if choice == "bowl":
        g.order.reverse()  # the toss winner bowls, the other player bats first
    g.bat_idx, g.bowl_ptr = 0, 0
    pick_bowler(g)           # the other player bowls
    first, second = g.players[g.order[0]], g.players[g.order[1]]
    await sweep(ctx, g.chat_id)  # the bat/bowl question is answered
    await say(ctx, g.chat_id,
              f"<b>『 ⚔️ 1V1 ARENA: LIVE 』</b>\n{LINE}\n"
              f"🏏 Batting: {nm(first)}\n🎯 Bowling: {nm(second)} (send your numbers in DM)\n\n"
              f"Format: {duel_format(g)}. The winner is decided by runs "
              f"(then wickets if the runs are level).")
    await solo_new_batter(ctx, g)  # opening batter
    await call_bowl(ctx, g)


async def finish_duel(ctx, g: Game, forfeit_uid=None):
    cancel_jobs(ctx, f"move:{g.chat_id}")
    p1, p2 = list(g.players.values())
    if forfeit_uid is not None:
        winner = p2 if forfeit_uid == p1.uid else p1
        result = f"🏆 {nm(winner)} wins! Their opponent timed out."
    elif (p1.runs, p1.wickets) != (p2.runs, p2.wickets):  # runs decide, then wickets
        winner = p1 if (p1.runs, p1.wickets) > (p2.runs, p2.wickets) else p2
        loser = p2 if winner is p1 else p1
        by = (f"by <b>{winner.runs - loser.runs}</b> runs" if winner.runs != loser.runs
              else f"on wickets ({winner.wickets} vs {loser.wickets})")
        result = f"🏆 {nm(winner)} wins {by}!"
    else:
        winner, result = None, "🤝 <b>IT'S A TIE!</b>"
    reward_txt = (None if g.ai else save_match([p1, p2], None, None, None, {winner.uid} if winner else set(),
                                              chat_id=g.chat_id, kind="solo"))
    if not g.ai:
        h2h_record("duel", [(p1.uid, p1.name, p2.uid, p2.name, winner.uid if winner else None)])
    rows = []
    for p in (p1, p2):
        sr = p.runs / p.balls * 100 if p.balls else 0
        rows.append(f"<blockquote>🏏 {nm(p)}\n<b>{p.runs}</b> runs ({p.balls}b) · 🎯 <b>{p.wickets}</b> "
                    f"wkt{'s' if p.wickets != 1 else ''}\n4s {p.fours} · 6s {p.sixes} · SR {sr:.1f}</blockquote>")
    if forfeit_uid is not None:
        dq = DUEL_FORFEIT_QUOTES
    elif winner is None:
        dq = DUEL_TIE_QUOTES
    else:
        dq = DUEL_CLOSE_QUOTES if abs(p1.runs - p2.runs) <= 5 else DUEL_WIN_QUOTES
    text = (f"🏁 <b>𝟭𝗩𝟭 · 𝗙𝗜𝗡𝗔𝗟 𝗥𝗘𝗦𝗨𝗟𝗧</b>\n" + "\n".join(rows) + f"\n{result}\n"
            f"<blockquote><i>“{rq(dq)}”</i></blockquote>")
    cleanup(ctx, g)
    sent = False
    if winner and not (g.ai and winner.uid == g.ai_uid):  # the winner's profile picture with the result as its caption
        try:
            photos = await ctx.bot.get_user_profile_photos(winner.uid, limit=1)
            if photos.total_count and photos.photos and len(text) <= 1000:
                await ctx.bot.send_photo(g.chat_id, photos.photos[0][-1].file_id,
                                         caption=text, parse_mode=HTML)
                sent = True
        except TelegramError:
            pass
    if not sent:
        await say(ctx, g.chat_id, text)
    if g.ai:
        await say(ctx, g.chat_id, "🤖 Practice match vs Matrix AI — no XP or Cash.\nPlay again with /vsbot")
    else:
        await say(ctx, g.chat_id, f"🎁 <b>REWARDS</b>\n<blockquote>{reward_txt}</blockquote>\n"
                                  "⚔️ Challenge someone again with /1v1")


# =====================================================================
#                      AI MODE  (/vsbot)
# You play a 1v1 against the bot itself. It uses the normal 1v1 flow, so everything (toss,
# 1 innings each, chase, result) is identical; the bot just answers its own turns.
# =====================================================================
AI_NAME = "Matrix AI 🤖"


def _ai_pick_bowl(g: Game) -> int:
    """The AI bowls at the human batter: leans (not always) towards the shots he keeps playing."""
    shots = [int(x) for x in g.form[-8:] if str(x).isdigit()]
    vals = list(range(1, 7))
    while True:
        if random.random() < 0.35:
            w = [1.0] * len(vals)
        else:
            w = [1.0 + 0.9 * shots.count(v) for v in vals]
        v = random.choices(vals, weights=w)[0]
        if len(vals) == 1 or not repeat_blocked(g, g.ai_uid, v):
            return v
        vals.remove(v)


def _ai_pick_shot(g: Game, bat: Player) -> int:
    """The AI bats: avoids the numbers the human bowls most, likes bigger shots, and goes for the
    win when the target is within one hit."""
    hist = [v for u, v in g.bowl_hist[-12:] if u != g.ai_uid]
    w = {v: (1.0 + 0.12 * v) / (1.0 + 0.8 * hist.count(v)) for v in range(1, 7)}
    if g.bat_idx == 1:
        need = g.players[g.order[0]].runs - bat.runs + 1
        if need <= 6:
            for v in range(max(need, 1), 7):
                w[v] *= 3
    return random.choices(list(w), weights=list(w.values()))[0]


async def ai_bowl(ctx, g: Game):
    try:
        await asyncio.sleep(random.uniform(1.5, 3.0))  # looks like a person thinking
        if games.get(g.chat_id) is not g or g.state != "await_bowl" or g.bowler_id != g.ai_uid:
            return
        try:
            val = _ai_pick_bowl(g)
        except Exception:
            val = random.randint(1, 6)
        g.bowl_value = val
        g.bowl_hist.append((g.ai_uid, val))
        cancel_jobs(ctx, f"move:{g.chat_id}")
        await call_bat(ctx, g)
    except Exception:
        logging.getLogger("cricket").exception("AI bowl failed in chat %s", g.chat_id)


async def ai_bat(ctx, g: Game):
    try:
        await asyncio.sleep(random.uniform(1.5, 3.0))
        if games.get(g.chat_id) is not g or g.state != "await_bat" or striker(g).uid != g.ai_uid:
            return
        try:
            shot = _ai_pick_shot(g, striker(g))
        except Exception:
            shot = random.randint(1, 6)
        await resolve(ctx, g, shot)
    except Exception:
        logging.getLogger("cricket").exception("AI bat failed in chat %s", g.chat_id)


async def aimode_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/vsbot - asks the player to confirm before a 1v1 against the bot starts."""
    chat, user, msg = update.effective_chat, update.effective_user, update.message
    if chat.type == ChatType.PRIVATE:
        await msg.reply_text("🤖 Use /vsbot in a group where I'm added.")
        return
    blockers = running_blockers(chat.id, update)
    if blockers:
        await msg.reply_text(busy_text(blockers))
        return
    kb = Markup([[Btn("✅ Confirm", callback_data=f"vsb:yes:{user.id}"),
                  Btn("✖️ Cancel", callback_data=f"vsb:no:{user.id}")]])
    await msg.reply_text(f"🤖 Are you sure you want to play against {AI_NAME}?", reply_markup=kb)


async def aimode_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """The Confirm / Cancel buttons under /vsbot."""
    q, chat, user = update.callback_query, update.effective_chat, update.effective_user
    _, choice, uid = q.data.split(":")
    if user.id != int(uid):
        await q.answer("Only the player who sent /vsbot can use these buttons.", show_alert=True)
        return
    await q.answer()
    msg = q.message
    try:  # removes the buttons; a second tap fails here, so only one match can start
        await q.edit_message_text("✅ Confirmed" if choice == "yes" else "✖️ AI match cancelled.")
    except TelegramError:
        return
    if choice == "no":
        return
    blockers = running_blockers(chat.id, update)  # something may have started meanwhile
    if blockers:
        await msg.reply_text(busy_text(blockers))
        return
    try:  # you bowl by DM, so the bot must be able to message you
        await ctx.bot.send_message(user.id, "🤖 Your AI match is starting! I'll DM you here when it's "
                                            "your turn to bowl.")
    except Forbidden:
        await msg.reply_text("Start me in DM first (so I can message you when you bowl), "
                             "then send /vsbot again 👇", reply_markup=_start_dm_kb(ctx))
        return
    g = Game(chat.id, user.id, user.full_name, spell=10 ** 9, spam_free=True, chat_title=chat.title or "")
    g.duel, g.ai, g.ai_uid, g.state = True, True, ctx.bot.id, "starting"
    g.players[user.id] = Player(user.id, user.full_name)
    g.players[g.ai_uid] = Player(g.ai_uid, AI_NAME)
    ug_add(user.id, chat.id)
    games[chat.id] = g
    await say_tmp(ctx, chat.id, f"<b>『 🤖 AI 1V1 』</b>\n{LINE}\n"
                                f"{link(user.id, user.full_name)}  🆚  <b>{AI_NAME}</b>\n✅ Match accepted",
                  tag="toss")
    g.order = random.sample(list(g.players), 2)  # no toss: order[0] bats first, the other bowls
    await duel_begin(ctx, g, "bat")


# =====================================================================
#            LIVE SCOREBOARD  (/score = team mode, /solo_score = solo mode)
# =====================================================================
# The bot posts the scoreboard, pins it, and keeps editing the same message while the match
# is running. When the match ends it shows the final state and unpins it.
LIVE_REFRESH = 4                                  # seconds between refresh checks
SOLO_LIVE = ("await_bowl", "await_bat", "busy")   # solo states in which a match is being played
live_boards: dict = {}  # (mode, chat_id) -> {"g", "msg_id", "text", "pinned", "posted"}


def _pn(p: Player) -> str:
    """Plain bold name (no profile link, so a refreshing board never pings anyone)."""
    return f"<b>{html.escape(p.name)}</b>"


def _team_plain(g: TeamGame, side: str) -> str:
    """Plain team name for the score picture: the real name in a tournament match, else 'Team A'."""
    if g.tour:
        try:
            import tournament_mode as tmod
            t = tmod._tour(g.tour[0])
            return t["teams"][tmod._match(t, g.tour[1])["a" if side == "A" else "b"]]["name"]
        except Exception:
            pass
    return f"Team {side}"


def _score_pic_key(g: TeamGame, final: bool):
    bw = g.players.get(g.bowler)
    return (final, g.innings, g.bat, g.score, g.wkts, g.balls, g.striker, g.non_striker, g.bowler,
            bw.balls_bowled if bw else 0, tuple(_team_innings(g, t) for t in "AB"))


def _score_pic_sync(g: TeamGame, final: bool):
    """PNG bytes of the live scoreboard picture (graphics.py + score_template.png), or None."""
    if g.test:  # the picture is drawn for a fixed number of overs
        return None
    try:
        import graphics as score_image
    except ImportError:
        return None
    if not score_image.score_image_available():
        return None
    batters = []
    for uid, on in ((g.striker, True), (g.non_striker, False)):
        p = g.players.get(uid)
        if p:
            batters.append((p.name, p.runs, p.balls, p.fours, p.sixes, on))
    bw = g.players.get(g.bowler)
    win_bat, proj = win_forecast(g)
    first = g.first if (g.innings == 2 and g.first) else None
    return score_image.live_score_png({
        "bat_team": _team_plain(g, g.bat), "bowl_team": _team_plain(g, other(g.bat)),
        "innings": g.innings, "overs": g.overs, "balls": g.balls, "score": g.score, "wkts": g.wkts,
        "target": g.target if g.innings == 2 else None,
        "bowl_score": (first["score"], first["wkts"]) if first else None,
        "batters": batters,
        "bowler": (bw.name, bw.balls_bowled, bw.runs_conceded, bw.wickets) if (bw and not final) else None,
        "win_bat": win_bat, "proj": proj, "wk_left": max(wkt_cap(g, g.bat) - g.wkts, 0), "final": final,
    })


async def _score_pic(g: TeamGame, final: bool = False):
    """PNG bytes of the Matrix Cricket Bot score card, or None when it can't be drawn."""
    try:
        return await asyncio.to_thread(_score_pic_sync, g, final)
    except Exception:
        logging.getLogger("cricket").exception("score picture failed")
        return None


def _team_innings(g: TeamGame, t: str):
    """(score, wkts, balls) of team t so far, or None if it has not batted yet."""
    if g.test:
        mine = [(i["score"], i["wkts"], i["balls"]) for i in g.inn_log if i["team"] == t]
        if t == g.bat and len(g.inn_log) < g.innings:  # the innings in progress is not in the log yet
            mine.append((g.score, g.wkts, g.balls))
        return tuple(sum(x[k] for x in mine) for k in range(3)) if mine else None
    if g.innings == 1:
        return (g.score, g.wkts, g.balls) if t == g.bat else None
    if g.first and t == g.first["team"]:
        return (g.first["score"], g.first["wkts"], g.first["balls"])
    return (g.score, g.wkts, g.balls)


def _team_row(g: TeamGame, t: str, uid: int) -> str:
    p = g.players[uid]
    mark = ""
    if t == g.bat and g.state in PLAY_STATES:
        mark = "❌ " if uid in g.out else "🏏 " if uid == g.striker else "🏃 " if uid == g.non_striker else ""
    elif t != g.bat and uid == g.bowler:
        mark = "🎯 "
    bat = f"<b>{p.runs}</b> ({p.balls})" if p.batted else "DNB"
    bowl = (f" · 🎯 {p.wickets}/{p.runs_conceded} ({p.balls_bowled // 6}.{p.balls_bowled % 6})"
            if p.balls_bowled else "")
    return f"  {mark}{_pn(p)} — {bat}{bowl}"


def _score_box(score, wkts, balls, icon, team, inn, overs=None, target=None, batters=(), bowler=None, extra=""):
    """The live score as one box: score, team, run rate, who is batting and who is bowling."""
    crr = score * 6 / balls if balls else 0.0
    rows = [f"📊 <b>SCORE - {score}/{wkts}</b> · <b>{balls // 6}.{balls % 6}</b> Ov",
            f"{icon} <b>{html.escape(team)}</b> · {inn}", "", "📈 <b>INNINGS</b>", f"CRR: <b>{crr:.2f}</b>"]
    if overs:
        left = max(overs * 6 - balls, 0)
        rows.append(f"Overs Left: <b>{left // 6}.{left % 6}</b>")
        if target:
            rows += [f"Target: <b>{target}</b> · Need <b>{max(target - score, 0)}</b> from <b>{left}</b> balls"]
            if left:
                rows.append(f"RRR: <b>{max(target - score, 0) * 6 / left:.2f}</b>")
    if extra:
        rows.append(extra)
    rows += ["", "🏏 <b>BATTING</b>"]
    for name, runs, b, on_strike in batters:
        sr = runs / b * 100 if b else 0.0
        rows.append(f"{html.escape(name)}{' 🏏' if on_strike else ''} — <b>{runs}</b> ({b}b) · SR {sr:.1f}")
    if not batters:
        rows.append("—")
    rows += ["", "⚾ <b>BOWLING</b>"]
    if bowler:
        name, w, r, bb = bowler
        eco = r / (bb / 6) if bb else 0.0
        rows.append(f"{html.escape(name)} — <b>{w}/{r}</b> · {bb // 6}.{bb % 6} Ov · Eco {eco:.2f}")
    else:
        rows.append("—")
    return "<blockquote>" + "\n".join(rows) + "</blockquote>"


def team_score_box(g: TeamGame) -> str:
    """/score of a team match: only the live score, in a box."""
    bats = []
    for uid, on in ((g.striker, True), (g.non_striker, False)):
        p = g.players.get(uid)
        if p:
            bats.append((p.name, bs_runs(g, p), bs_balls(g, p), on))
    bw = g.players.get(g.bowler)
    inn = f"Inn {g.innings}/4" if g.test else ("1st Inn" if g.innings == 1 else "2nd Inn")
    return _score_box(g.score, g.wkts, g.balls, ICON[g.bat], _team_plain(g, g.bat), inn,
                      None if g.test else g.overs,
                      g.target if (g.innings == 2 and not g.test) else None, bats,
                      (bw.name, bw.wickets, bw.runs_conceded, bw.balls_bowled) if bw else None,
                      chase_line(g).strip() if g.test else "")


def live_score_text(g: TeamGame) -> str:
    overs = f"{g.balls // 6}.{g.balls % 6}"
    nth = "1st" if g.innings == 1 else "2nd"
    out = [f"📊 <b>SCORE - {g.score}/{g.wkts} · {overs} Ov</b>", "",
           f"{'🅰️' if g.bat == 'A' else '🅱️'} <b>Team {g.bat}</b> · {nth} Innings", "", "🏏 <b>BATTING</b>"]
    for uid in (g.striker, g.non_striker):
        p = g.players.get(uid)
        if p:
            sr = p.runs * 100 / p.balls if p.balls else 0
            mark = " 🏏" if uid == g.striker else ""
            out.append(f"{nm(p)}{mark} — <b>{p.runs}</b> ({p.balls}b) · SR: <b>{sr:.1f}</b>")
    ps = g.__dict__.get("pship") if g.balls else None
    out += ["", f"<b>Partnership:</b> {ps['runs'] if ps else 0} runs ({ps['balls'] if ps else 0} balls)"]
    bw = g.players.get(g.bowler if g.bowler is not None else g.last_bowler)
    if bw:
        eco = bw.runs_conceded * 6 / bw.balls_bowled if bw.balls_bowled else 0
        out += ["", "🥎 <b>BOWLING</b>",
                f"{nm(bw)} — <b>{bw.wickets}/{bw.runs_conceded}</b> · {_ov(bw.balls_bowled)} Ov",
                f"Eco <b>{eco:.2f}</b>"]
    crr = g.score * 6 / g.balls if g.balls else 0
    left = max(g.overs * 6 - g.balls, 0)
    out += ["", "📈 <b>SCORING</b>", f"<b>CRR:</b> {crr:.2f} · <b>Overs left:</b> {left // 6}.{left % 6}", ""]
    if g.innings == 2:
        out.append(f"🎯 <b>Target {g.target}</b> · need {max(g.target - g.score, 0)} from {left} balls")
    elif not g.balls:
        out += ["⚪ <b>Yet to start</b> · Projected total: —",
                "💬 Take a breath. The first over sets the mood for the whole innings."]
    else:
        out.append(f"🔮 Projected total: <b>{round(win_forecast(g)[1])}</b>")
    return "\n".join(out)


def team_board(g: TeamGame, final: bool = False) -> str:
    if not final:  # the full scorecard comes when the match ends
        return team_score_box(g) if g.test else live_score_text(g)
    where = f"🏟 <b>{html.escape(g.chat_title)}</b>\n" if g.chat_title else ""
    out = [f"<b>『 📊 LIVE SCOREBOARD · TEAM MATCH 』</b>", LINE,
           (f"{where}🏏 Test match · Innings <b>{g.innings}</b>/4" if g.test else
            f"{where}🎯 {g.overs} over{'s' if g.overs != 1 else ''} a side · Innings <b>{g.innings}</b>/2")]
    if not g.test:  # table layout: scores, then the batting side's batters and the bowling side's bowlers
        sc = {}
        for t in "AB":
            i = _team_innings(g, t)
            if i:
                sc[t] = {"score": i[0], "wkts": i[1], "balls": i[2]}
        out.append(_score_table(g, sc) + (f"🏏 <b>{html.escape(_team_plain(g, g.bat))}</b> batting\n" if not final else ""))
        outs = set(getattr(g, "all_out", set())) | set(g.out)
        for t in ("A", "B"):
            if t not in sc:
                continue
            bats = [g.players[u] for u in g.teams[t] if u in g.players]
            bowls = [g.players[u] for u in g.teams[other(t)] if u in g.players]
            out.append(f"{ICON[t]} <b>{html.escape(_team_plain(g, t)).upper()}</b>")
            out.append(_bat_table(bats, outs) + _bowl_table(bowls))
    else:
        for t in "AB":
            inn = _team_innings(g, t)
            head = (f"{ICON[t]} <b>TEAM {t}</b> · <b>{inn[0]}/{inn[1]}</b> ({inn[2] // 6}.{inn[2] % 6} ov)"
                    if inn else f"{ICON[t]} <b>TEAM {t}</b> · yet to bat")
            if t == g.bat and not final:
                head += "  🏏 batting"
            out.append(f"<blockquote>{head}\n" + "\n".join(_team_row(g, t, u) for u in g.teams[t]) + "</blockquote>")
    out.append(LINE)
    if not final:
        info = []
        if g.test:
            if chase_line(g):
                info.append(chase_line(g).strip())
        elif g.innings == 2:
            info.append(f"🎯 Target <b>{g.target}</b> · need <b>{max(g.target - g.score, 0)}</b> from "
                        f"<b>{max(g.overs * 6 - g.balls, 0)}</b> balls")
        info.append(f"📈 {rate_line(g)}")
        ov_txt, ov_runs = over_line(g)
        if getattr(g, "log", None):
            info.append(f"🎯 This over: {ov_txt} · <b>{ov_runs}</b>")
        bat, bowl = g.players.get(g.striker), g.players.get(g.bowler)
        if bat:
            info.append(f"🏏 {_pn(bat)} · <b>{bs_runs(g, bat)}</b> ({bs_balls(g, bat)})"
                        + (f" · {hearts(bat)}" if g.test else ""))
        if bowl:
            info.append(f"⚾ {_pn(bowl)} · <b>{bowl.wickets}/{bowl.runs_conceded}</b>")
        out.append("<blockquote>" + "\n".join(info) + "</blockquote>")
        out.append("🔄 <i>This board refreshes by itself.</i>")
    else:
        if g.innings == 2:
            out.append(f"🎯 Target <b>{g.target}</b>")
        out.append("🏁 <b>MATCH OVER</b> · see the final scorecard below")
    return "\n".join(out)


def solo_board(g: Game, final: bool = False) -> str:
    ps = list(g.players.values())
    out = [f"<b>『 📊 LIVE SCOREBOARD · SOLO MATCH 』</b>",
           f"📊 <b>{sum(p.runs for p in ps)}</b> runs · <b>{sum(p.balls for p in ps)}</b> balls · "
           f"<b>{sum(p.wickets for p in ps)}</b> wickets", LINE]
    if not final and g.bat_idx < len(g.order) and g.order[g.bat_idx] in g.players:
        out.append(f"🏏 Batting: {_pn(g.players[g.order[g.bat_idx]])}")
        if g.bowler_id in g.players:
            out.append(f"⚾ Bowling: {_pn(g.players[g.bowler_id])}")
        out.append(LINE)
    out += [_bat_table(ps) + _bowl_table(ps), LINE,
            "🏁 <b>MATCH OVER</b> · see the final scorecard below" if final
            else "🔄 <i>This board refreshes by itself.</i>"]
    return "\n".join(out)


def _log(g, ov, k, bat, bowl, txt):
    """Ball-by-ball commentary for the mini app (kept on the game object, last 150 balls)."""
    lg = g.__dict__.setdefault("log", [])
    lg.append({"i": getattr(g, "innings", 1), "ov": ov, "k": k, "bat": bat.name, "bowl": bowl.name, "txt": txt,
               "r": bat.runs, "b": bat.balls, "sc": f"{g.score}/{g.wkts}" if hasattr(g, "score") else ""})
    del lg[:-150]


def _board_kb(ctx, chat_id, live=True):
    """Buttons under the /score message: Refresh (+ Open Mini App when it is on). None once the match is over."""
    if not live:
        return None
    rows = [[InlineKeyboardButton("🔄 Refresh", callback_data="sb:ref")]]
    try:
        import miniapp
        kb = miniapp.live_markup(ctx.bot.username, chat_id)
        if kb:
            rows += [[InlineKeyboardButton("📱 Open Mini App", url=b.url, web_app=b.web_app,
                                           callback_data=b.callback_data) for b in row]
                     for row in kb.inline_keyboard]
    except Exception:
        pass
    return InlineKeyboardMarkup(rows)


_REFRESHED = {}  # chat id -> time of the last Refresh tap


async def board_refresh_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    chat_id = q.message.chat.id
    key = next((k for k, rec in live_boards.items()
                if k[1] == chat_id and rec["msg_id"] == q.message.message_id), None)
    if not key:
        return await q.answer("This scoreboard is old. Send /score for a new one.", show_alert=True)
    if time.time() - _REFRESHED.get(chat_id, 0) < 5:
        return await q.answer("Just refreshed, wait a few seconds.")
    _REFRESHED[chat_id] = time.time()
    await q.answer("🔄 Refreshing...")
    await _refresh_board(ctx, key, force=True)


async def _drop_board(ctx, rec):
    """Unpin (if we pinned it) - used when the match is over."""
    if rec.get("pinned"):
        try:
            await ctx.bot.unpin_chat_message(rec["g"].chat_id, rec["msg_id"])
        except Exception:
            pass


def _caption_for(g, text: str) -> str:
    """A photo caption holds 1024 characters: the long final scorecard falls back to the short score box."""
    return text if len(re.sub(r"<[^>]+>", "", text)) <= 1000 else team_score_box(g)


async def _edit_score_photo(ctx, chat_id, msg_id, g, final, caption=None, markup=None):
    """Swap the picture of an existing score message. While the new picture is being made the bot posts a
    temporary '📊 Generating scorecard...' note, which is deleted right after the final edit.
    The whole thing (picture + edit) is held to ~4 seconds: a slower picture is skipped (the old one stays,
    the caption/text is still refreshed) and tried again on a later round.
    Returns True if the picture was replaced. Telegram errors are raised to the caller."""
    from telegram import InputMediaPhoto
    t0 = time.monotonic()
    gen = await Generating(ctx, chat_id, "📊 <b>Generating scorecard...</b>").start()
    try:
        data = await asyncio.wait_for(_score_pic(g, final=final), 2.5)
        if not data:
            return False
        left = max(EDIT_BUDGET - (time.monotonic() - t0), 1.0)
        media = (InputMediaPhoto(data, caption=caption, parse_mode=HTML) if caption is not None
                 else InputMediaPhoto(data))
        kw = {"reply_markup": markup} if markup is not None else {}
        tok = _GEN_SKIP.set(True)  # this helper has its own "Generating scorecard..." note
        try:
            await asyncio.wait_for(ctx.bot.edit_message_media(chat_id=chat_id, message_id=msg_id, media=media,
                                                              **kw), left)
        finally:
            _GEN_SKIP.reset(tok)
        return True
    except asyncio.TimeoutError:
        return False
    finally:
        await gen.stop()


EDIT_BUDGET = 4.0  # seconds: "Generating..." note + new picture + final edit


async def _refresh_photo_board(ctx, key, rec, g, live: bool, force: bool):
    """/score of a team match: ONE photo message (score picture + the live box as its caption)."""
    mode, chat_id = key
    cap = _caption_for(g, team_board(g, final=not live))
    pkey = _score_pic_key(g, not live)
    now = time.time()
    stale = pkey != rec.get("img_key")
    do_pic = stale and (force or not live or now - rec.get("img_t", 0) >= 6)
    try:
        edited = False
        if do_pic:
            edited = await _edit_score_photo(ctx, chat_id, rec["msg_id"], g, not live, caption=cap,
                                             markup=_board_kb(ctx, chat_id, live))
            if not edited:
                rec["img_t"] = time.time()  # too slow / no picture: back off before the next try
        if edited:
            rec["text"], rec["img_key"], rec["img_t"] = cap, pkey, now
        elif cap != rec["text"] or force:
            await ctx.bot.edit_message_caption(chat_id=chat_id, message_id=rec["msg_id"], caption=cap,
                                               parse_mode=HTML, reply_markup=_board_kb(ctx, chat_id, live))
            rec["text"] = cap
    except RetryAfter:
        return  # Telegram says slow down: try again on the next round
    except BadRequest as e:
        if "not modified" in str(e).lower():
            rec["text"] = cap
            if do_pic:
                rec["img_key"], rec["img_t"] = pkey, now
        else:  # the board message was deleted: stop refreshing it
            live_boards.pop(key, None)
            return
    except TelegramError:
        pass
    if not live:
        await _drop_board(ctx, rec)
        live_boards.pop(key, None)


async def _refresh_board(ctx, key, force: bool = False):
    rec = live_boards.get(key)
    if not rec:
        return
    mode, chat_id = key
    g = rec["g"]
    live = (tgames if mode == "team" else games).get(chat_id) is g
    if rec.get("photo"):
        return await _refresh_photo_board(ctx, key, rec, g, live, force)
    text = (team_board if mode == "team" else solo_board)(g, final=not live)
    if text != rec["text"] or force:
        try:
            await ctx.bot.edit_message_text(text, chat_id=chat_id, message_id=rec["msg_id"], parse_mode=HTML,
                                            reply_markup=_board_kb(ctx, chat_id, live))
            rec["text"] = text
        except RetryAfter:
            return  # Telegram says slow down: try again on the next round
        except BadRequest as e:
            if "not modified" in str(e).lower():
                rec["text"] = text
            else:  # the board message was deleted: stop refreshing it
                live_boards.pop(key, None)
                return
        except TelegramError:
            pass
    if rec.get("img_id"):  # the score picture above the board (team matches)
        pkey = _score_pic_key(g, not live)
        if pkey != rec.get("img_key") and (not live or time.time() - rec.get("img_t", 0) >= 8):
            if True:
                try:
                    if await _edit_score_photo(ctx, chat_id, rec["img_id"], g, not live):
                        rec["img_key"], rec["img_t"] = pkey, time.time()
                    else:
                        rec["img_t"] = time.time()
                except RetryAfter:
                    pass
                except BadRequest as e:
                    if "not modified" in str(e).lower():
                        rec["img_key"], rec["img_t"] = pkey, time.time()
                    else:
                        rec["img_id"] = None
                except TelegramError:
                    pass
    if not live:
        await _drop_board(ctx, rec)
        live_boards.pop(key, None)


async def board_job(ctx):
    for key in list(live_boards):
        try:
            await _refresh_board(ctx, key)
        except Exception as e:  # never let one chat stop the others
            logging.getLogger("cricket").warning("scoreboard refresh failed: %s", e)
        await asyncio.sleep(0.2)


async def _post_board(ctx, mode: str, g):
    key = (mode, g.chat_id)
    rec = live_boards.get(key)
    if rec and rec["g"] is g and time.time() - rec["posted"] < 8:
        return await _refresh_board(ctx, key, force=True)  # repeated /score: just refresh the board
    if rec:  # move the board to the bottom of the chat: remove the old one
        await _drop_board(ctx, rec)
        for mid in (rec["msg_id"], rec.get("img_id")):
            if mid:
                try:
                    await ctx.bot.delete_message(g.chat_id, mid)
                except Exception:
                    pass
    img_id = img_key = None
    text = (team_board if mode == "team" else solo_board)(g)
    msg, photo = None, False
    data = None
    if mode == "team":
        async with Generating(ctx, g.chat_id, "📊 <b>Generating scorecard...</b>"):
            data = await _score_pic(g)
    if data:  # picture + live box in ONE message
        try:
            text = _caption_for(g, text)
            msg = await ctx.bot.send_photo(g.chat_id, data, caption=text, parse_mode=HTML,
                                           reply_markup=_board_kb(ctx, g.chat_id))
            photo, img_key = True, _score_pic_key(g, False)
        except TelegramError as e:
            logging.getLogger("cricket").warning("score photo failed: %s", e)
    if msg is None:
        msg = await ctx.bot.send_message(g.chat_id, text, parse_mode=HTML, reply_markup=_board_kb(ctx, g.chat_id))
    pinned = False
    try:
        await ctx.bot.pin_chat_message(g.chat_id, msg.message_id, disable_notification=True)
        pinned = True
    except Exception:
        pass
    live_boards[key] = {"g": g, "msg_id": msg.message_id, "text": text, "pinned": pinned,
                        "posted": time.time(), "img_id": img_id, "img_key": img_key, "img_t": time.time(),
                        "photo": photo}
    if not pinned and not g.__dict__.get("pin_warned"):
        g.__dict__["pin_warned"] = True  # say it once, not every over
        await say(ctx, g.chat_id, "📌 I couldn't pin the scoreboard. Make me an admin with the "
                                  "<b>Pin Messages</b> right and use the command again. "
                                  "It still refreshes by itself until the match ends.")


# ---------------- /graph : worm graph (scoring comparison) ----------------
WORM_COLORS = {1: "#ef6f6c", 2: "#aab0b8", 3: "#f2a65a", 4: "#7fb3d5"}


def _worm_rec(g, wicket: bool):
    """Remember the score after every legal ball so /graph can draw the worm."""
    w = g.__dict__.setdefault("worm", {})
    inn = g.innings
    d = w.setdefault(inn, {"team": g.bat, "pts": [0], "wk": []})
    d["pts"].append(g.score)
    if wicket:
        d["wk"].append(len(d["pts"]) - 1)


def _worm_png(g):
    import io
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    import matplotlib.patheffects as pe
    from matplotlib.ticker import MaxNLocator
    w = g.__dict__.get("worm", {})
    bg, panel, fg, dim, grid = "#0f1420", "#171e2e", "#f2f4f8", "#8b95a9", "#28324a"
    colors = {1: "#ff5d6c", 2: "#38bdf8", 3: "#fbbf24", 4: "#4ade80"}
    test = getattr(g, "test", False)
    names = dict(zip("AB", _team_names(g))) if getattr(g, "tour", None) else {}

    def team_name(side):
        raw = unicodedata.normalize("NFKC", names.get(side) or f"Team {side}")
        return "".join(c for c in raw if ord(c) < 0x2000).strip()[:18] or f"Team {side}"

    fig, (ax, bx) = plt.subplots(1, 2, figsize=(9.6, 5.4), dpi=150,  # 16:9
                                 gridspec_kw={"width_ratios": [1.8, 1], "wspace": 0.14})
    fig.patch.set_facecolor(bg)
    if test:  # no fixed overs: the x-axis fits the longest innings
        ov = max([1] + [(len(d["pts"]) + 4) // 6 for d in w.values()])
    else:
        ov = max(int(g.overs), 1)
    top, low, best_over, order = 10, 0, 6, sorted(w)
    width = 0.8 / max(len(order), 1)
    ends = []
    for n, inn in enumerate(order):
        d, col = w[inn], colors.get(inn, "#ffffff")
        pts = d["pts"]
        xs = [i / 6 for i in range(len(pts))]
        ax.fill_between(xs, pts, color=col, alpha=0.10, lw=0, zorder=2)
        ax.plot(xs, pts, color=col, lw=3, solid_capstyle="round", solid_joinstyle="round", zorder=3,
                label=f"{team_name(d['team'])}  {pts[-1]}/{len(d['wk'])}",
                path_effects=[pe.Stroke(linewidth=6, foreground=col, alpha=0.18), pe.Normal()])
        ax.scatter([xs[i] for i in d["wk"]], [pts[i] for i in d["wk"]], color="#ffffff", s=60,
                   edgecolors=col, linewidths=2.4, zorder=5)
        ax.scatter([xs[-1]], [pts[-1]], color=col, s=50, zorder=4)
        ends.append((xs[-1], pts[-1], col))
        top, low = max(top, max(pts)), min(low, min(pts))
        # runs in each over (bars); wickets as dots on top of their over
        marks = list(range(0, len(pts) - 1, 6))
        per = [pts[min(i + 6, len(pts) - 1)] - pts[i] for i in marks]
        pos = [k + 0.1 + width * (n + 0.5) for k in range(len(per))]
        bx.bar(pos, per, width=width * 0.92, color=col, zorder=3)
        for k, x in enumerate(pos):
            wk = sum(1 for i in d["wk"] if (i - 1) // 6 == k)
            if wk:
                bx.scatter([x] * wk, [max(per[k], 0) + 2 + 3 * j for j in range(wk)], color="#ffffff",
                           edgecolors=col, linewidths=1.5, s=26, zorder=4)
            best_over = max(best_over, per[k] + (3 * wk + 1 if wk else 0))
    ymax = (int(top * 1.15) // 10 + 1) * 10
    ax.set_xlim(0, ov); ax.set_ylim(low, ymax); bx.set_ylim(0, best_over * 1.2)
    step = 1 if ov <= 12 else 5 if ov > 24 else 2
    ax.set_xticks(range(0, ov + 1, step))
    bx.set_xlim(0, ov)
    bx.set_xticks([k + 0.5 for k in range(0, ov, step)], [str(k + 1) for k in range(0, ov, step)])
    for axis in (ax, bx):
        axis.set_facecolor(panel)
        axis.tick_params(colors=dim, labelsize=9, length=0)
        axis.grid(color=grid, lw=.8); axis.set_axisbelow(True)
        axis.yaxis.set_major_locator(MaxNLocator(5 if axis is ax else 3, integer=True))
        for sp in axis.spines.values():
            sp.set_visible(False)
    last_y = None
    for x, y, col in sorted(ends, key=lambda e: e[1]):  # score tags, nudged apart if they would overlap
        ty = y if last_y is None else max(y, last_y + ymax * 0.07)
        last_y = ty
        ax.annotate(str(y), (x, ty), xytext=(0, 11), textcoords="offset points", ha="center", color="#ffffff",
                    fontsize=9, fontweight="bold", zorder=6, bbox={"boxstyle": "round,pad=0.3", "fc": col, "ec": "none"})
    if len(w) == 2 and g.target and not test:  # chase: show the target line
        ax.axhline(g.target, color="#facc15", lw=1.4, ls=(0, (5, 4)), zorder=2)
        ax.text(0.15, g.target, f"TARGET {g.target}", color="#facc15", fontsize=8.5, fontweight="bold", va="bottom")
    fig.text(0.05, 0.955, "MATCH GRAPH", color=fg, fontsize=19, fontweight="bold", va="top")
    fig.text(0.97, 0.945, "white dot = wicket", color=dim, fontsize=11, va="top", ha="right")
    ax.legend(loc="lower left", bbox_to_anchor=(-0.02, 1.0), ncol=2, frameon=False, fontsize=12, labelcolor=fg)
    bx.set_title("RUNS PER OVER", loc="left", color=dim, fontsize=11, fontweight="bold", pad=10)
    for axis in (ax, bx):
        axis.set_xlabel("overs", color=dim, fontsize=10)
    fig.subplots_adjust(left=0.06, right=0.97, bottom=0.11, top=0.76 if len(order) > 2 else 0.80)
    buf = io.BytesIO()
    fig.savefig(buf, format="png", facecolor=bg)
    plt.close(fig)
    buf.seek(0)
    return buf


async def _over_end_post(ctx, g, text: str):
    """End-of-over post for team / tournament matches: the over summary with the worm graph attached.
    Falls back to plain text if matplotlib is missing or the graph can't be drawn."""
    try:
        import asyncio
        buf = await asyncio.to_thread(_worm_png, g)
        data = buf.getvalue()
        if len(html.unescape(re.sub(r"<[^>]+>", "", text))) <= 1000:  # photo caption limit (visible text)
            await _retry(ctx.bot.send_photo, g.chat_id, data, caption=text, parse_mode=HTML)
            return
        await _retry(ctx.bot.send_photo, g.chat_id, data)
    except Exception:
        logging.getLogger("cricket").exception("over-end graph failed")
    await say(ctx, g.chat_id, text)


async def graph_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/graph - worm graph of the live team / tournament / club match."""
    msg = update.message
    g = tgames.get(update.effective_chat.id)
    if not g or g.state not in PLAY_STATES:
        if games.get(update.effective_chat.id):
            await msg.reply_text("📈 /graph works in team and tournament matches.")
        else:
            await msg.reply_text("📈 No team match is in progress.")
        return
    w = g.__dict__.get("worm", {})
    if not w or not any(len(d["pts"]) > 1 for d in w.values()):
        await msg.reply_text("📈 No balls bowled yet. Try /graph after the first ball.")
        return
    try:
        import asyncio
        async with Generating(ctx, msg.chat_id, "📈 <b>Generating graph...</b>"):
            buf = await asyncio.to_thread(_worm_png, g)
    except ImportError:
        await msg.reply_text("📈 The graph needs matplotlib on the bot server: <code>pip install matplotlib</code>", parse_mode=HTML)
        return
    except Exception:
        logging.getLogger("cricket").exception("graph failed")
        await msg.reply_text("📈 Couldn't draw the graph right now.")
        return
    lines = []
    for inn in sorted(w):
        d = w[inn]
        b = len(d["pts"]) - 1
        lines.append(f"{tname(d['team'])} · <b>{d['pts'][-1]}/{len(d['wk'])}</b> ({b // 6}.{b % 6} ov)")
    tour = f" · M{g.tour[1]}" if g.tour else ""
    await msg.reply_photo(buf, caption=f"📈 <b>WORM GRAPH</b>{tour}\n{LINE}\n" + "\n".join(lines) + "\n⚪ = wicket", parse_mode=HTML)


async def testgraph_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/testgraph [overs] - owner only: the real end-of-over post (graph + caption) built from made-up data."""
    if not owner_ok(update, strict=True):
        return
    msg = update.message
    try:
        ov = max(2, min(50, int(ctx.args[0]))) if ctx.args else 10
    except ValueError:
        ov = 10
    g = TeamGame(msg.chat_id, host_id=update.effective_user.id, host_name="Test")
    g.teams = {"A": list(range(1, 12)), "B": list(range(12, 23))}
    g.overs, g.innings, g.bat = ov, 2, "B"

    def fake(team, balls, bias):
        pts, wk, log = [0], [], []
        for i in range(balls):
            wicket = len(wk) < 9 and random.random() < 0.07
            run = 0 if wicket else random.choices([0, 1, 2, 3, 4, 6], bias)[0]
            pts.append(pts[-1] + run)
            if wicket:
                wk.append(i + 1)
            log.append({"i": 2, "ov": f"{i // 6}.{i % 6 + 1}", "k": "W" if wicket else run})
        return {"team": team, "pts": pts, "wk": wk}, log

    first, _ = fake("A", ov * 6, [20, 30, 12, 3, 22, 13])
    second, g.log = fake("B", max(1, int(ov * 0.8)) * 6, [22, 28, 12, 3, 22, 13])
    g.worm = {1: first, 2: second}
    g.balls, g.score, g.wkts = len(second["pts"]) - 1, second["pts"][-1], len(second["wk"])
    g.target = first["pts"][-1] + 1
    g.first = {"score": first["pts"][-1], "balls": ov * 6}
    await _over_end_post(ctx, g, over_end_text(g) + "\n<i>Test data</i>")


async def testscore_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/testscore [chase] - owners and sudo users: shows how /score looks, from made-up data (no match needed)."""
    if not owner_ok(update):
        return
    chase = bool(ctx.args and ctx.args[0].lower() in ("chase", "2", "2nd"))
    if chase:
        text = _score_box(64, 3, 27, "🔵", "Team Stephen", "2nd Inn", 5, 98,
                          [("Nachiket2417", 21, 11, True), ("Stephenn01", 10, 6, False)], ("Vintge_arrived", 1, 14, 12))
    else:
        text = _score_box(80, 3, 24, "🔵", "Team Stephen", "1st Inn", 10,
                          None, [("Nachiket2417", 5, 1, True), ("Stephenn01", 10, 3, False)], ("Vintge_arrived", 0, 0, 0))
    await update.message.reply_text(text + "<i>Sample data. Send /testscore chase for a chase.</i>", parse_mode=HTML)


async def score_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/score - live scoreboard of the TEAM match (pinned + refreshed automatically)."""
    chat_id = update.effective_chat.id
    g = tgames.get(chat_id)
    if g and g.state in PLAY_STATES:
        return await _post_board(ctx, "team", g)
    if games.get(chat_id) and games[chat_id].state in SOLO_LIVE:
        return await update.message.reply_text("🏏 This is a solo match. Use /solo_score for its scoreboard.")
    await update.message.reply_text("No team match is in progress.")


async def solo_score_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/solo_score - live scoreboard of the SOLO match (pinned + refreshed automatically)."""
    chat_id = update.effective_chat.id
    g = games.get(chat_id)
    if g and g.state in SOLO_LIVE:
        return await _post_board(ctx, "solo", g)
    if tgames.get(chat_id) and tgames[chat_id].state in PLAY_STATES:
        return await update.message.reply_text("👥 This is a team match. Use /score for its scoreboard.")
    await update.message.reply_text("No solo match is in progress.")


# ---- commands both modes use: send them to the right mode ----
def in_auction(update: Update) -> bool:
    chat = update.effective_chat
    return bool(auction_mode and chat and auction_mode.active_auction(chat.id))


def routed(cricket_fn, auction_fn):
    async def handler(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
        chat = update.effective_chat
        cricket_live = bool(chat and (chat.id in games or chat.id in tgames))
        # A running solo/team match always wins: /join must join it, not act as the auction's
        # manager-join (a stale auction in the group used to hijack the command).
        if in_auction(update) and not cricket_live:
            return await auction_fn(update, ctx)
        return await cricket_fn(update, ctx)
    return handler


async def bot_error_handler(update: object, context: ContextTypes.DEFAULT_TYPE):
    """Log uncaught handler/job errors with their traceback for deployment diagnostics."""
    err = context.error
    logger = logging.getLogger("cricket")
    if err is not None:
        logger.error("Unhandled Telegram update/job error (update=%r)", update,
                     exc_info=(type(err), err, err.__traceback__))
    else:
        logger.error("Unhandled Telegram update/job error (update=%r)", update)


# ---------- /dummyteammatch: a bot-played team match to check every message ----------
DUMMY_STEP = 4  # seconds between steps


async def _dummy_wait(ctx, g) -> bool:
    """Waits one step (and for as long as the test is paused). False once the match is over."""
    await asyncio.sleep(DUMMY_STEP)
    while tgames.get(g.chat_id) is g and is_paused(g):
        for n in ("tlobby", "tcap", "tover", "ttoss", "tmove"):  # no timeout may fire while paused
            cancel_jobs(ctx, f"{n}:{g.chat_id}")
        await asyncio.sleep(1)
    return tgames.get(g.chat_id) is g


async def _dummy_run(ctx, g, overs: int):
    chat, host = g.chat_id, link(g.host_id, g.host_name)
    try:
        # setup menus
        for text, kb in (
                (HOST_TEXT, HOST_KB),
                (f"👑 <b>HOST:</b> {host}\n{LINE}\n{TFMT_TEXT}\n\nSelect the match mode 👇", TFMT_KB),
                (f"👑 <b>HOST:</b> {host}\n🏏 Normal Mode\n{LINE}\nSelect gameplay mode 👇", TMODE_KB),
                (slots_text(g), SLOTS_KB)):
            await say(ctx, chat, text, kb)
            if not await _dummy_wait(ctx, g):
                return
        # lobby
        await open_team_lobby(ctx, g)
        for i, (uid, p) in enumerate(list(g.players.items())):
            if not await _dummy_wait(ctx, g):
                return
            side = "A" if i % 2 == 0 else "B"
            g.teams[side].append(uid)
            await say(ctx, chat, join_text(uid, p.name, side, len(g.teams[side])))
            await refresh_lobby(ctx, g)
        if not await _dummy_wait(ctx, g):
            return
        await lock_teams(ctx, g)
        # captains
        for side in "AB":
            if not await _dummy_wait(ctx, g):
                return
            await lock_captain(ctx, g, side, g.teams[side][0])
        await after_captains(ctx, g)

        # the match itself
        stuck, last = 0, None
        while await _dummy_wait(ctx, g):
            mark = (g.state, g.innings, g.balls, g.striker, g.non_striker, g.bowler, g.so)
            stuck, last = (stuck + 1 if mark == last else 0), mark
            if stuck > 30:
                await say(ctx, chat, f"⚠️ Test stopped: stuck at <code>{g.state}</code>.")
                cleanup_team(ctx, g)
                return
            if g.state == "overs":
                g.overs = overs
                await say(ctx, chat, f"✅ {host} selected <b>{overs}</b> over{'s' if overs != 1 else ''} a side.")
                await begin_toss(ctx, g)
            elif g.state == "toss_call":
                await toss_flip(ctx, g, random.choice("HT"))
            elif g.state == "toss_choice":
                await toss_decide(ctx, g, random.choice(("bat", "bowl")))
            elif g.state == "pick_bat":
                await assign_batter(ctx, g, random.choice(eligible_batters(g)))
            elif g.state == "pick_bowl":
                await assign_bowler(ctx, g, random.choice(eligible_bowlers(g)))
            elif g.state == "await_bowl":
                val = random.choice([n for n in range(1, 7) if not repeat_blocked(g, g.bowler, n)])
                g.state = "busy"
                g.bowl_value = val
                g.bowl_hist.append((g.bowler, val))
                cancel_jobs(ctx, f"tmove:{chat}")
                await dm_ready(ctx, g.bowler, f"✅ Delivery locked: {val}")
                await call_tbat(ctx, g)
            elif g.state == "await_bat":
                if random.random() < 0.2:
                    shot = g.bowl_value  # wicket
                else:
                    low = 1 if hattrick_ball(g, g.bowler) else 0
                    shot = random.choice([n for n in range(low, 7) if n != g.bowl_value])
                await t_resolve(ctx, g, shot)
    except Exception as e:
        logging.getLogger("cricket").exception("dummy team match failed")
        if tgames.get(chat) is g:
            cleanup_team(ctx, g)
        await say(ctx, chat, f"⚠️ Test failed: <code>{html.escape(repr(e))}</code>")
    finally:
        for uid in [u for u in g.players if u in DUMMY_DM and tgames.get(chat) is None]:
            DUMMY_DM.pop(uid, None)


async def dummyteammatch_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/dummyteammatch [overs 1-5] - the bot plays a 3 v 3 match by itself (owner / sudo only)."""
    msg, user = update.message, update.effective_user
    if not _is_staff(user.id):
        await msg.reply_text("Only the owner or a sudo user can use this.")
        return
    blockers = running_blockers(msg.chat_id)
    if blockers:
        await msg.reply_text(busy_text(blockers), parse_mode=HTML)
        return
    arg = ctx.args[0] if ctx.args else "1"
    overs = min(max(int(arg), 1), 5) if arg.isdigit() else 1
    g = TeamGame(msg.chat_id, host_id=user.id, host_name=user.full_name, spam_free=False,
                 chat_title=msg.chat.title or "")
    g.state = "dummy"
    g.__dict__["dummy"] = True
    for i in range(6):
        uid = -900001 - i
        name = f"Dummy {'A' if i % 2 == 0 else 'B'}{i // 2 + 1}"
        g.players[uid] = Player(uid, name, batted=False, dm_ok=True)
        DUMMY_DM[uid] = user.id
    tgames[msg.chat_id] = g
    note = await msg.reply_text("🧪 Dummy team match starting. /pausetest · /resumetest · /endgame to stop.\n"
                         "The bowler's DMs will come to your DM.")
    note_setup(msg.chat_id, note)
    ctx.application.create_task(_dummy_run(ctx, g, overs))


async def pausetest_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """/pausetest and /resumetest - freeze or continue the dummy match where it is."""
    msg, user = update.message, update.effective_user
    g = tgames.get(msg.chat_id)
    if not g or not g.__dict__.get("dummy"):
        await msg.reply_text("No dummy match is running here.")
        return
    if not _is_staff(user.id):
        await msg.reply_text("Only the owner or a sudo user can use this.")
        return
    if msg.text.lower().startswith("/resumetest"):
        g.__dict__.pop("paused", None)
        await msg.reply_text("▶️ Test resumed.")
    else:
        g.__dict__["paused"] = True
        await msg.reply_text(f"⏸ Test paused at: {g.state} · innings {g.innings} · ball {g.balls}.\n"
                             "Send /resumetest to continue.")


def main():
    logging.basicConfig(level=logging.INFO,
                        format="%(asctime)s %(levelname)s %(name)s: %(message)s")
    restore_assets()  # re-download the /addpng template pictures if the disk was wiped
    install_font()
    app = Application.builder().token(TOKEN).post_stop(_final_flush).build()
    app.add_error_handler(bot_error_handler)
    _BK["jq"] = app.job_queue
    app.job_queue.run_repeating(backup_job, interval=180, first=45)  # saves stats if anything changed
    app.job_queue.run_repeating(board_job, interval=LIVE_REFRESH, first=LIVE_REFRESH)  # live scoreboards
    grp = filters.ChatType.GROUPS
    app.add_handler(TypeHandler(Update, lock_gate), group=-3)  # /lockbot: maintenance mode stops everyone but the owners
    app.add_handler(CommandHandler("lockbot", lockbot_cmd))
    app.add_handler(CommandHandler("unlockbot", unlockbot_cmd))
    app.add_handler(TypeHandler(Update, ban_gate), group=-2)  # banned users are stopped before anything else
    app.add_handler(TypeHandler(Update, track), group=-1)
    app.add_handler(MessageHandler(  # first in group 0, so a typed broadcast button isn't taken by anything else
        filters.ChatType.PRIVATE & filters.TEXT & ~filters.COMMAND & BcWaiting(), bc_button_text))
    app.add_handler(CommandHandler("ban", ban_cmd))
    app.add_handler(CommandHandler("unban", unban_cmd))
    app.add_handler(CommandHandler("banlist", banlist_cmd))
    app.add_handler(CommandHandler("sudoaccess", sudoaccess_cmd))
    app.add_handler(CallbackQueryHandler(sudoaccess_cb, pattern=r"^sx:"))
    app.add_handler(CommandHandler("check", check_cmd))
    app.add_handler(CommandHandler("arenatest", arenatest_cmd))
    if auction_mode:  # registered first so its DM registration conversation wins while active
        auction_mode.BACKUP_SOON = backup_soon  # registrations are pushed to the Telegram backup right away
        before = {h for group in app.handlers.values() for h in group}
        auction_mode.register(app, OWNER_IDS, in_auction,
                              lambda key: random.choice(MEDIA.get("auc_" + key) or [None]))
        AUCTION_HANDLERS.extend(h for group in app.handlers.values() for h in group if h not in before)
    try:  # Tournament mode (tournament_mode.py) - typed answers are claimed before the number handlers
        import tournament_mode
        _restored_live = _restore_live_team_matches()
        tournament_mode.setup(sys.modules[__name__])
        tournament_mode.register(app)
        if _restored_live:
            app.job_queue.run_once(_recover_live_team_matches, 2, name="restore-live-team-matches")
        app.job_queue.run_repeating(_busy_state_watchdog, interval=10, first=10,
                                    name="team-busy-watchdog")
        app.job_queue.run_repeating(_persist_live_team_matches_job, interval=5, first=5,
                                    name="persist-live-team-matches")
    except Exception as e:  # pragma: no cover - the rest of the bot still runs without it
        logging.getLogger("cricket").warning("Tournament mode not loaded: %s", e)
    restored = restore_matches()  # solo, 1v1, /vsbot and friendly team matches
    if restored:
        app.job_queue.run_once(_recover_matches, 3, data=restored, name="restore-matches")
    app.job_queue.run_repeating(_persist_matches_job, interval=2, first=5, name="persist-matches")
    try:  # Club mode (club_mode.py) - 10 clubs, owners, squads, league table; shown in the mini app too
        import club_mode
        club_mode.setup(sys.modules[__name__])
        club_mode.register(app)
    except Exception as e:  # pragma: no cover - the rest of the bot still runs without it
        logging.getLogger("cricket").warning("Club mode not loaded: %s", e)
    try:  # Player profile extras (profile_mode.py): /country and /mytimezone
        import miniapp as profile_mode
        profile_mode.profile_register(app, sys.modules[__name__])
    except Exception as e:  # pragma: no cover - the rest of the bot still runs without it
        logging.getLogger("cricket").warning("Profile mode not loaded: %s", e)
    try:  # Mini app (miniapp.py + index.html) - needs MINIAPP_URL in .env, otherwise it stays off
        import miniapp
        miniapp.register(app, sys.modules[__name__])
    except Exception as e:  # pragma: no cover - the bot works fine without it
        logging.getLogger("cricket").warning("Mini app not loaded: %s", e)
    app.add_handler(CommandHandler("start", start))
    app.add_handler(MessageHandler(filters.StatusUpdate.NEW_CHAT_MEMBERS & grp, welcome_new_member), group=5)
    app.add_handler(ChatMemberHandler(welcome_member_update, ChatMemberHandler.CHAT_MEMBER), group=5)
    app.add_handler(CommandHandler("emojiid", emojiid_cmd))
    app.add_handler(CommandHandler("emojipack", emojipack_cmd))
    app.add_handler(CommandHandler(["setemoji", "setemojie", "setmojie"], setemoji_cmd))
    app.add_handler(CommandHandler("delemoji", delemoji_cmd))
    app.add_handler(CommandHandler("seticon", seticon_cmd))
    app.add_handler(CommandHandler("setplayzone", setplayzone))
    app.add_handler(CommandHandler("setchannel", setchannel))
    app.add_handler(CommandHandler("join", routed(join_cmd, auction_mode.join) if auction_mode else join_cmd,
                                   filters=grp))
    app.add_handler(CommandHandler("leavesolo", leavesolo, filters=grp))
    app.add_handler(CommandHandler("1v1", duel_cmd, filters=grp))
    app.add_handler(CommandHandler("2v2", duo_cmd, filters=grp))
    app.add_handler(CommandHandler("vsbot", aimode_cmd))
    app.add_handler(CallbackQueryHandler(aimode_cb, pattern=r"^vsb:(yes|no):\d+$"))
    app.add_handler(CommandHandler("startlog", startlog_cmd))
    app.add_handler(CommandHandler("stoplog", stoplog_cmd))
    app.add_handler(CallbackQueryHandler(duel_cb, pattern=r"^duel:accept$"))
    app.add_handler(CallbackQueryHandler(solo_lobby_cb, pattern=r"^lob:(join|start|cancel)$"))
    app.add_handler(CallbackQueryHandler(duel_overs_cb, pattern=r"^duel:(overs|ov:(0|2|5|10))$"))
    app.add_handler(CallbackQueryHandler(duel_toss_cb, pattern=r"^duel:toss:[HT]$"))
    app.add_handler(CallbackQueryHandler(duel_opt_cb, pattern=r"^duel:opt:(bat|bowl)$"))
    app.add_handler(CommandHandler(["broadcast", "dummybroadcast"], broadcast))
    app.add_handler(CallbackQueryHandler(jn_cb, pattern=r"^jn:(yes|no):\d+$"))
    app.add_handler(CallbackQueryHandler(bc_cb, pattern=r"^bc:(yes|no|row|same|clear|primary|success|danger|plain)$"))
    app.add_handler(CommandHandler("joingame", joingame, filters=grp))
    app.add_handler(CommandHandler("forcestart", forcestart, filters=grp))
    app.add_handler(CommandHandler("endgame", endgame, filters=grp))
    app.add_handler(CommandHandler("resumematch", resumematch_cmd))
    app.add_handler(CommandHandler("pause", pause_cmd, filters=grp))
    app.add_handler(CommandHandler("resume", resume_cmd, filters=grp))
    app.add_handler(CallbackQueryHandler(endgame_cb, pattern=r"^eg:(yes|no):\d+$"))
    app.add_handler(CallbackQueryHandler(
        menu_cb, pattern=r"^(mode|spell|gm|cancel|back|other|mc|soon|auction|help)(:|$)"))
    app.add_handler(CallbackQueryHandler(again_cb, pattern=r"^again:"))
    app.add_handler(CallbackQueryHandler(noop_cb, pattern=r"^noop$"))
    app.add_handler(CallbackQueryHandler(dm_pick_cb, pattern=r"^dmb:-?\d+:[1-6]$"))
    app.add_handler(CallbackQueryHandler(impact_team_cb, pattern=r"^impact:t(o|y|n):"))
    app.add_handler(CallbackQueryHandler(impact_flow_cb, pattern=r"^impact:(o|i|y|n|b):"))
    app.add_handler(CallbackQueryHandler(impact_cb, pattern=r"^impact:in:"))
    app.add_handler(CallbackQueryHandler(impact_out_cb, pattern=r"^impact:out:"))
    app.add_handler(CommandHandler("impact", impact_cmd, filters=grp))
    app.add_handler(CommandHandler("rebat", rebat_cmd, filters=grp))
    app.add_handler(CallbackQueryHandler(team_cb, pattern=r"^t:"))
    app.add_handler(CommandHandler("add", add_cmd, filters=grp))
    app.add_handler(CommandHandler("remove", remove_cmd, filters=grp))
    app.add_handler(CommandHandler("penalty", penalty_cmd, filters=grp))
    app.add_handler(CommandHandler("shift", shift_cmd, filters=grp))
    app.add_handler(CommandHandler("rejointeams", rejointeams_cmd, filters=grp))
    app.add_handler(CommandHandler("teams", routed(teams_cmd, auction_mode.teams_cmd) if auction_mode else teams_cmd,
                                   filters=grp))
    app.add_handler(CommandHandler("changecap", changecap_cmd, filters=grp))
    app.add_handler(CommandHandler("changehost", changehost_cmd, filters=grp))
    app.add_handler(CommandHandler("votehost", votehost_cmd, filters=grp))
    app.add_handler(CommandHandler("setover", setover_cmd, filters=grp))
    app.add_handler(CommandHandler("changeover", changeover_cmd, filters=grp))
    app.add_handler(CommandHandler("skipdrinkbreak", skipdrinkbreak_cmd, filters=grp))
    app.add_handler(CommandHandler("score", score_cmd, filters=grp))
    app.add_handler(CommandHandler("today", today_cmd))
    app.add_handler(CommandHandler("target", target_cmd, filters=grp))
    app.add_handler(CommandHandler("teamofthemonth", teamofthemonth_cmd))
    app.add_handler(CallbackQueryHandler(board_refresh_cb, pattern=r"^sb:ref$"))
    app.add_handler(CommandHandler("testscore", testscore_cmd))
    app.add_handler(CommandHandler("graph", graph_cmd, filters=grp))
    app.add_handler(CommandHandler("testgraph", testgraph_cmd))
    app.add_handler(CommandHandler("solo_score", solo_score_cmd, filters=grp))
    app.add_handler(CommandHandler("batting", batting_cmd, filters=grp))
    app.add_handler(CommandHandler("bowling", bowling_cmd, filters=grp))
    app.add_handler(CommandHandler("addfile", addfile))
    app.add_handler(MessageHandler(filters.CaptionRegex(r"^/addfile"), addfile))
    app.add_handler(CommandHandler("addpng", addpng))
    app.add_handler(MessageHandler(filters.Document.ALL & filters.CaptionRegex(r"^/addpng"), addpng))
    app.add_handler(CommandHandler("delpng", delpng))
    app.add_handler(CommandHandler(["user_card", "usercard"], user_card))
    app.add_handler(CommandHandler("shop", shop_cmd))
    app.add_handler(CommandHandler("card", card_cmd))
    app.add_handler(CallbackQueryHandler(usercard_cb, pattern=r"^uc:"))
    app.add_handler(CallbackQueryHandler(shop_cb, pattern=r"^sh:"))
    app.add_handler(CommandHandler("jersey", jersey_cmd))
    app.add_handler(CommandHandler("h2h", h2h_cmd))
    app.add_handler(CommandHandler("botstats", botstats_cmd))
    app.add_handler(CallbackQueryHandler(botstats_cb, pattern=r"^bs:"))
    app.add_handler(CommandHandler("bothealth", bothealth_cmd))
    app.add_handler(CommandHandler(["user_ranks", "userranks"], user_ranks_cmd))
    app.add_handler(CommandHandler("cashranking", cashranking_cmd))
    app.add_handler(CommandHandler("testscorecard", testscorecard_cmd))
    app.add_handler(CommandHandler("testnewbowler", testnewbowler_cmd))
    app.add_handler(CommandHandler("testnewbatter", testnewbatter_cmd))
    app.add_handler(CommandHandler("leaderboard", leaderboard_cmd))
    app.add_handler(CommandHandler("gleaderboard", gleaderboard_cmd))
    app.add_handler(CommandHandler(["halloffame", "hof"], halloffame_cmd))
    app.add_handler(CallbackQueryHandler(halloffame_cb, pattern=r"^hof:"))
    app.add_handler(CallbackQueryHandler(leaderboard_cb, pattern=r"^lbrank:[ag]:"))
    app.add_handler(CommandHandler("addcash", addcash_cmd))
    app.add_handler(CommandHandler("give", give_cmd))
    app.add_handler(CommandHandler(["balance", "bal"], balance_cmd))
    app.add_handler(CommandHandler("bet", bet_cmd))
    app.add_handler(CallbackQueryHandler(tbet_cb, pattern=r"^tbet:"))
    app.add_handler(CallbackQueryHandler(innings_skip_cb, pattern=r"^ib:\d+$"))
    app.add_handler(CallbackQueryHandler(tfollow_cb, pattern=r"^tfo:(y|n)$"))
    app.add_handler(CommandHandler("help", help_cmd))
    app.add_handler(CommandHandler("dummyteammatch", dummyteammatch_cmd, filters=grp))
    app.add_handler(CommandHandler(["pausetest", "resumetest"], pausetest_cmd, filters=grp))
    app.add_handler(CommandHandler("delfile", delfile))
    app.add_handler(CommandHandler("showfile", showfile))
    app.add_handler(CommandHandler("files", files_cmd))
    app.add_handler(CommandHandler("backup", backup_cmd))
    app.add_handler(CommandHandler("restore", restore_cmd))
    app.add_handler(MessageHandler(filters.ChatType.PRIVATE & filters.Regex(r"^[1-6]$"), dm_delivery))
    app.add_handler(MessageHandler(grp & ShotFilter(), group_shot))
    app.run_polling(allowed_updates=Update.ALL_TYPES)  # ALL_TYPES also delivers chat_member (rejoin welcome fallback)


if __name__ == "__main__":
    main()
