"""Decide how long an agent loop should sleep after a `claude -p` session.

Claude Code's documented behaviour (code.claude.com/docs/en/errors.md):
  * plan limits print e.g. "You've hit your session limit · resets 3:45pm" or
    "You've hit your weekly limit · resets Mon 12:00am", and a `-p` run does not
    wait for the reset;
  * transient 429/529 errors are retried inside Claude Code (we also set
    CLAUDE_CODE_RETRY_WATCHDOG=1 so unattended runs keep retrying them).
The exit code for a limit is undocumented, so detection is by message text,
with a fast-failure back-off as a catch-all so no failure can become a tight loop.

CLI (used by scripts/swarm.sh):
    python3 -m cardgraph.limits OUTPUT_FILE EXIT_CODE DURATION_S PREV_BACKOFF_S
prints "<sleep_seconds> <next_backoff_s> <reason>".
"""

from __future__ import annotations

import os
import re
import sys
from datetime import datetime, timedelta

LIMIT_RE = re.compile(
    r"hit your [\w ]*limit|usage limit reached|limit resets|rate.?limit(ed)? exceeded"
    r"|out of (usage|credits)", re.I)
RESET_CLOCK_RE = re.compile(
    r"resets?\s+(?:at\s+)?(?:(mon|tue|wed|thu|fri|sat|sun)[a-z]*\.?\s+)?"
    r"(\d{1,2})(?::(\d{2}))?\s*([ap]\.?m\.?)", re.I)
RESET_IN_RE = re.compile(r"resets?\s+in\s+(?:(\d+)\s*h(?:ours?)?)?\s*(?:(\d+)\s*m(?:in(?:utes?)?)?)?", re.I)
EPOCH_RE = re.compile(r"limit reached\|(\d{10})")
DAYS = ["mon", "tue", "wed", "thu", "fri", "sat", "sun"]

FAST_FAIL_S = 120          # a failed session shorter than this counts as a crash
MIN_LIMIT_WAIT_S = 60
MAX_UNPARSED_LIMIT_WAIT_S = 3600
MAX_CRASH_BACKOFF_S = 1800


def parse_reset(text: str, now: datetime) -> datetime | None:
    """Reset moment from a limit message, in local time, or None."""
    if m := EPOCH_RE.search(text):
        return datetime.fromtimestamp(int(m.group(1)))
    matches = list(RESET_CLOCK_RE.finditer(text))
    if matches:
        m = matches[-1]
        day, hour, minute, ampm = m.group(1), int(m.group(2)), int(m.group(3) or 0), m.group(4)
        if not 1 <= hour <= 12 or minute > 59:
            return None
        hour = hour % 12 + (12 if ampm.lower().startswith("p") else 0)
        t = now.replace(hour=hour, minute=minute, second=0, microsecond=0)
        if day:
            t += timedelta(days=(DAYS.index(day.lower()[:3]) - now.weekday()) % 7)
            if t <= now:
                t += timedelta(days=7)
        elif t <= now:
            t += timedelta(days=1)
        return t
    matches = [m for m in RESET_IN_RE.finditer(text) if m.group(1) or m.group(2)]
    if matches:
        m = matches[-1]
        return now + timedelta(hours=int(m.group(1) or 0), minutes=int(m.group(2) or 0))
    return None


def decide(output: str, exit_code: int, duration_s: float, prev_backoff_s: float,
           now: datetime | None = None, margin_s: float = 120) -> tuple[int, int, str]:
    """Return (sleep_seconds, next_backoff_seconds, reason)."""
    now = now or datetime.now()
    tail = output[-4000:]
    if LIMIT_RE.search(tail):
        reset = parse_reset(tail, now)
        if reset:
            wait = max(MIN_LIMIT_WAIT_S, int((reset - now).total_seconds() + margin_s))
            return wait, 0, f"usage limit; sleeping until {reset:%a %H:%M} + margin"
        b = int(min(max(prev_backoff_s * 2, 300), MAX_UNPARSED_LIMIT_WAIT_S))
        return b, b, "usage limit (no reset time found); exponential back-off"
    if exit_code != 0 and duration_s < FAST_FAIL_S:
        b = int(min(max(prev_backoff_s * 2, 30), MAX_CRASH_BACKOFF_S))
        return b, b, f"session failed fast (exit {exit_code}); exponential back-off"
    return 0, 0, "ok"


def main(argv: list[str]) -> int:
    path, code, dur, prev = argv
    try:
        with open(path, errors="replace") as fh:
            out = fh.read()
    except FileNotFoundError:
        out = ""
    margin = float(os.environ.get("CG_LIMIT_MARGIN_S", "120"))
    wait, backoff, reason = decide(out, int(code), float(dur), float(prev), margin_s=margin)
    print(wait, backoff, reason)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
