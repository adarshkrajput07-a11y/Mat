"""profile_mode.py - player profile extras for Matrix Cricket Bot.

  /country [name]      choose your country (flag + name shown on /usercard)
  /mytimezone [place]  see match times in your own time (used by the "My Time" button and match DMs)

Used by bot.py   : register(app, bot_module), country_of(uid)
Used by tournament_mode.py : tz_of(uid), fmt_when(ts, tzname)
Data is saved through the bot's own STORE ("profiles"), like jerseys and cash.
"""
import html
import logging
import re
from datetime import datetime, timedelta, timezone

from telegram import InlineKeyboardButton, InlineKeyboardMarkup, Update
from telegram.constants import ParseMode
from telegram.ext import CallbackQueryHandler, CommandHandler, ContextTypes

try:
    from zoneinfo import ZoneInfo
except Exception:  # pragma: no cover
    ZoneInfo = None

log = logging.getLogger("cricket")
HTML = ParseMode.HTML

_BOT = None            # the bot.py module, set in register()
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
        log.warning("profile_mode: could not save: %s", e)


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
def register(app, bot_module):
    global _BOT, _DATA
    _BOT, _DATA = bot_module, None
    _data()
    app.add_handler(CommandHandler("country", country_cmd))
    app.add_handler(CommandHandler("mytimezone", mytimezone_cmd))
    app.add_handler(CallbackQueryHandler(profile_cb, pattern=r"^pf:"))
