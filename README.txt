MATRIX CRICKET BOT — RELIABILITY UPDATE

PROJECT FILES
- bot_fixed.py
- tournament_mode.py
- auction_mode.py
- club_mode.py
- store.py
- persist.py
- cards.py
- reports.py
- styled_buttons.py
- requirements.txt

RELIABILITY CHANGES
1. Preserved the existing tournament live-match snapshot and restart-recovery flow.
2. Preserved the team-ball duplicate-resolution guard and stale busy-state watchdog.
3. Added atomic JSON writes in store.py. A process restart during a JSON save should no longer leave a truncated settings/tournament/live-match file.
4. Added the owner-only /bothealth command. It checks Telegram API reachability, storage connectivity, loaded modules, backup status, uptime, and live/stale match counts.
5. Preserved the Impact Player wicket-limit logic in bot_fixed.py.
6. Preserved tournament XI selection for saved squad members who have not started the bot in a private chat. Real Telegram interaction still requires a valid Telegram account ID.

RAILWAY DEPLOYMENT
1. Back up the existing project and persistent data before replacing files.
2. Upload/extract all files from this bundle into the same project directory. Keep the filenames exactly as shown above.
3. Set the Railway start command to: python bot_fixed.py
4. Set Railway Variables:
   - BOT_TOKEN = current Telegram bot token
   - OWNER_IDS = comma-separated Telegram owner IDs
   - MONGO_URI = existing MongoDB connection string, if MongoDB is used
   - DATA_DIR = /data when a Railway Volume is mounted at /data
   - BACKUP_CHAT_ID = optional private backup chat ID
   - LOG_CHANNEL_ID = optional private log channel ID
5. Keep the same MongoDB database and/or persistent volume. Do not delete existing stats, tournament, player, or media data.
6. If a Railway Volume is used, mount it at /data and set DATA_DIR=/data.
7. Deploy. In a private chat with the bot, send /start if the owner has not done so before.
8. In a group where the bot is an owner, send /bothealth. Check that Storage and Telegram API show OK and Tournament module shows Loaded.
9. Run a short test match: team selection, toss, bowler DM, batter input, timeout, over transition, innings transition, Impact Player (if enabled), and final scorecard.

SECURITY
A previously shared Railway log export exposed a Telegram bot token in API request URLs. Revoke that token using @BotFather and set a newly generated token in Railway's BOT_TOKEN variable before deploying. Never share BOT_TOKEN in logs, screenshots, or source files.

TEST STATUS
- All Python files passed Python bytecode compilation in the build environment.
- The atomic JSON storage write was tested, including confirming that a failed serialization leaves the previous saved file intact.
- A full bot import/live Telegram test could not be run in this build environment because python-telegram-bot is not installed here. Railway installs dependencies from requirements.txt. This bundle has not been live-tested against your Railway service or Telegram groups.

IMPORTANT
Keep a copy of your previous working project and data until the new deployment has passed the match tests. Do not deploy this over an active match.
