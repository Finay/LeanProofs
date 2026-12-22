"""Plan-usage gate: keep every swarm on this machine under a share of the 5-hour plan window.

Claude Code reports the account's 5-hour utilization only as a `rate_limit_event` in
`--output-format stream-json`, once per session (at its first API response). Long agent sessions
therefore can't be watched from their own output. Instead a tiny probe session (Haiku, no tools)
is run when the cached reading is older than `max_age` seconds; the reading is shared by every run
through one state file, under a lock, so N concurrent runs still probe at most once per window.

    python3 -m cardgraph.plangate wait --cap 0.9   ->  "SECONDS reason"   (0 = go ahead)
    python3 -m cardgraph.plangate over --cap 0.9   ->  exit 0 if at/over the cap, else 1
    python3 -m cardgraph.plangate status           ->  the cached reading (probing if stale)

`swarm.sh` uses `wait` before each session and `over` in its watcher (which then ends running
sessions) when `CG_PLAN_CAP` is set. Tests point `CG_CLAUDE` at a fake and `CG_PLAN_STATE` at a
temp file.
"""

from __future__ import annotations

import argparse
import fcntl
import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

PROBE_PROMPT = "Reply with the single word OK."
PROBE_MODEL = os.environ.get("CG_PLAN_PROBE_MODEL", "claude-haiku-5-5")


def state_path() -> Path:
    return Path(os.environ.get("CG_PLAN_STATE", Path.home() / ".cache" / "cardgraph" / "plan_usage.json"))


def parse_stream(text: str) -> dict | None:
    """The last 5-hour reading in a stream-json transcript: {utilization, resets_at, status}."""
    found = None
    for line in text.splitlines():
        line = line.strip()
        if not line.startswith("{"):
            continue
        try:
            d = json.loads(line)
        except json.JSONDecodeError:
            continue
        if d.get("type") != "rate_limit_event":
            continue
        info = d.get("rate_limit_info") or {}
        win = (info.get("unifiedWindows") or {}).get("five_hour") or {}
        util = win.get("utilization")
        if util is None and info.get("rateLimitType") == "five_hour":
            util = info.get("utilization")
        status = win.get("status") or info.get("status")
        if util is None and status == "rejected":
            util = 1.0
        if util is None:
            continue
        found = {"utilization": float(util), "resets_at": win.get("resetsAt") or info.get("resetsAt"),
                 "status": status}
    return found


def probe(timeout_s: int = 180) -> dict:
    claude = os.environ.get("CG_CLAUDE", "claude")
    with tempfile.TemporaryDirectory(prefix="cg-plan-probe-") as cwd:
        try:
            p = subprocess.run([claude, "-p", PROBE_PROMPT, "--model", PROBE_MODEL, "--tools", "",
                                "--output-format", "stream-json", "--verbose"],
                               cwd=cwd, capture_output=True, text=True, timeout=timeout_s)
            out = p.stdout + p.stderr
        except (subprocess.TimeoutExpired, OSError) as e:
            out = str(e)
    r = parse_stream(out)
    if r is None:
        if "hit your" in out and "limit" in out:      # the probe itself was refused
            r = {"utilization": 1.0, "resets_at": None, "status": "rejected"}
        else:
            r = {"utilization": None, "resets_at": None, "status": "unknown", "error": out[-300:]}
    r["checked_at"] = time.time()
    return r


NEAR_CAP_MAX_AGE_S = 30


def current(max_age: float = 180, cap: float | None = None) -> dict:
    """The cached reading, re-probed (by one caller at a time) when older than max_age, or older
    than NEAR_CAP_MAX_AGE_S once the last reading is within 10 points of the cap (48 agents moved
    usage from 11% to 94% in 25 minutes, so a 3-minute-old reading overshot the cap)."""
    path = state_path()
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(str(path) + ".lock", "w") as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        try:
            st = json.loads(path.read_text())
        except (OSError, json.JSONDecodeError):
            st = {}
        now = time.time()
        reset_passed = st.get("resets_at") and now > float(st["resets_at"])
        age_limit = max_age
        if cap is not None and st.get("utilization") is not None and st["utilization"] >= cap - 0.10:
            age_limit = min(max_age, NEAR_CAP_MAX_AGE_S)
        if not st or now - st.get("checked_at", 0) > age_limit or reset_passed:
            st = probe()
            tmp = path.with_suffix(".tmp")
            tmp.write_text(json.dumps(st))
            tmp.replace(path)
        return st


def decide(st: dict, cap: float, now: float | None = None, margin_s: float = 120) -> tuple[int, str]:
    """(seconds to wait, reason). Unknown readings don't block (the loop's own limit handling
    still catches a hard limit)."""
    now = time.time() if now is None else now
    u = st.get("utilization")
    if u is None or u < cap:
        return 0, f"plan 5h usage {'unknown' if u is None else f'{u:.0%}'} < cap {cap:.0%}"
    ra = st.get("resets_at")
    if ra:
        return max(60, int(float(ra) - now + margin_s)), \
            f"plan 5h usage {u:.0%} >= cap {cap:.0%}; waiting for the window to reset at " \
            f"{time.strftime('%H:%M', time.localtime(float(ra)))}"
    return 600, f"plan 5h usage {u:.0%} >= cap {cap:.0%}; no reset time, checking again in 10 min"


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="cardgraph.plangate")
    ap.add_argument("cmd", choices=["wait", "over", "status"])
    ap.add_argument("--cap", type=float, default=float(os.environ.get("CG_PLAN_CAP", "0.9") or 0.9))
    ap.add_argument("--max-age", type=float, default=float(os.environ.get("CG_PLAN_MAX_AGE_S", "180")))
    a = ap.parse_args(argv)
    st = current(a.max_age, a.cap)
    if a.cmd == "status":
        print(json.dumps(st))
        return 0
    wait, why = decide(st, a.cap)
    if a.cmd == "over":
        return 0 if wait > 0 else 1
    print(wait, why)
    return 0


if __name__ == "__main__":
    sys.exit(main())
