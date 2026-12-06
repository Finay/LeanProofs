"""Usage-limit handling: the back-off decision, and the real swarm.sh loop
driven by a fake `claude` binary (no API calls)."""

from __future__ import annotations

import json
import os
import subprocess
import time
from datetime import datetime
from pathlib import Path

import pytest

from cardgraph import db
from cardgraph.graph import Graph
from cardgraph.lean_project import Config
from cardgraph.limits import decide, parse_reset

REPO = Path(__file__).resolve().parents[1]
NOW = datetime(2026, 12, 7, 14, 0)  # a Monday


@pytest.mark.parametrize("msg,expect", [
    ("You've hit your session limit · resets 3:45pm", datetime(2026, 12, 7, 15, 45)),
    ("You've hit your session limit · resets 1pm", datetime(2026, 12, 8, 13, 0)),   # past → tomorrow
    ("You've hit your weekly limit · resets Mon 12:00am", datetime(2026, 12, 14, 0, 0)),
    ("You've hit your Opus limit · resets Wed 9:30am", datetime(2026, 12, 9, 9, 30)),
    ("Usage limit reached · wrapping up · limit resets 12:15am", datetime(2026, 12, 8, 0, 15)),
    ("Claude AI usage limit reached|1796600000", datetime.fromtimestamp(1796600000)),
    ("limit hit, resets in 2h 5m", datetime(2026, 12, 7, 16, 5)),
])
def test_parse_reset(msg, expect):
    assert parse_reset(msg, NOW) == expect


def test_decide_limit_sleeps_until_reset():
    wait, backoff, reason = decide("…\nYou've hit your session limit · resets 3:45pm\n", 1, 3, 0,
                                   now=NOW, margin_s=120)
    assert wait == 105 * 60 + 120 and backoff == 0 and "usage limit" in reason


def test_decide_limit_without_time_backs_off_exponentially():
    b = 0
    seen = []
    for _ in range(6):
        wait, b, _ = decide("You've hit your session limit", 1, 2, b, now=NOW)
        seen.append(wait)
    assert seen == [300, 600, 1200, 2400, 3600, 3600]


def test_decide_crash_and_ok():
    assert decide("boom", 1, 5, 0, now=NOW)[0] == 30
    assert decide("boom", 1, 5, 30, now=NOW)[0] == 60
    assert decide("boom", 1, 5, 1500, now=NOW)[0] == 1800
    assert decide("long failing session", 1, 900, 0, now=NOW)[0] == 0   # not a crash loop
    assert decide("all done", 0, 30, 600, now=NOW) == (0, 0, "ok")
    # a proof that merely mentions limits mid-output is not a usage limit
    assert decide("the limit of the sequence is 0", 0, 300, 0, now=NOW)[0] == 0


# ----------------------------------------------------- swarm.sh end to end
FAKE_CLAUDE = """#!/usr/bin/env bash
# Fake `claude`: records the call and its flags, claims the card like a real agent would,
# then fails (limit/crash) or "works" and prints a usage JSON line like `--output-format json`.
echo "call $(date +%s) $CG_AGENT watchdog=$CLAUDE_CODE_RETRY_WATCHDOG args=$*" >> "$CG_ROOT/calls.txt"
"{cg}" claim Imo.root >/dev/null
case "$FAKE_MODE" in
  limit) echo "You've hit your session limit · resets in 3h"; exit 1 ;;
  crash) echo "unexpected failure"; exit 1 ;;
  work)  sleep "${FAKE_SLEEP:-0}"
         echo "some stderr noise" >&2
         echo '{"type":"result","subtype":"success","is_error":false,"num_turns":12,"result":"did some work","total_cost_usd":1.25,"usage":{"input_tokens":1000,"cache_creation_input_tokens":20000,"cache_read_input_tokens":500000,"output_tokens":3000}}'
         exit 0 ;;
esac
"""


@pytest.fixture
def project(tmp_path):
    cfg = Config(root=tmp_path, mathlib_rev=None)
    cfg.save()
    g = Graph(db.connect(cfg.db_path))
    g.insert_card(name="Imo.root", preamble="", statement="theorem Imo.root : True := by sorry",
                  nl="root", source="", agent="human", is_root=True)
    fake = tmp_path / "fake-claude"
    fake.write_text(FAKE_CLAUDE.replace("{cg}", str(REPO / "cg")))
    fake.chmod(0o755)
    return tmp_path, g, fake


def run_swarm(project_dir: Path, fake: Path, mode: str, seconds: int, *extra: str,
              foreground: bool = True, **env_extra: str) -> float:
    env = dict(os.environ, CG_ROOT=str(project_dir), CG_CLAUDE=str(fake), FAKE_MODE=mode,
               CG_DEADLINE_SECONDS=str(seconds), **env_extra)
    if foreground:
        env["CG_FOREGROUND"] = "1"
    t0 = time.time()
    subprocess.run([str(REPO / "scripts" / "swarm.sh"), "1", *extra], env=env, check=True,
                   timeout=seconds + 60, capture_output=True)
    return time.time() - t0


def test_swarm_pauses_on_usage_limit(project):
    tmp, g, fake = project
    elapsed = run_swarm(tmp, fake, "limit", 15)
    calls = (tmp / "calls.txt").read_text().splitlines()
    assert len(calls) == 1, calls                  # no retry storm: one session, then sleep
    assert "watchdog=1" in calls[0]
    assert elapsed < 40                             # the sleep is capped by the deadline
    log = (tmp / ".cg" / "logs" / "agent-1.log").read_text()
    assert "pausing" in log and "usage limit" in log
    assert g.q1("SELECT COUNT(*) AS n FROM claims")["n"] == 0   # stranded claim released
    assert any("pausing" in p["body"] for p in g.feed())        # visible to humans/agents


def test_swarm_backs_off_on_fast_crashes(project):
    tmp, g, fake = project
    run_swarm(tmp, fake, "crash", 20)
    calls = (tmp / "calls.txt").read_text().splitlines()
    assert len(calls) == 1, calls                   # 30 s back-off exceeds the 20 s window
    assert "exponential back-off" in (tmp / ".cg" / "logs" / "agent-1.log").read_text()


# ------------------------------------------------------------ token accounting
def test_parse_session_output():
    from cardgraph.usage import parse_session_output, parse_tokens
    raw = ('warning: something on stderr\n'
           '{"type":"result","is_error":false,"num_turns":3,"result":"hi","total_cost_usd":0.5,'
           '"usage":{"input_tokens":2,"cache_creation_input_tokens":10,"cache_read_input_tokens":100,"output_tokens":7}}\n')
    u = parse_session_output(raw)
    assert u.parsed and u.total == 119 and u.output_tokens == 7 and u.result == "hi" and u.cost_usd == 0.5
    crashed = parse_session_output("Segmentation fault")
    assert not crashed.parsed and crashed.total == 0 and crashed.result == "Segmentation fault"
    assert [parse_tokens(x) for x in ("200M", "1.5B", "50k", "0", "123")] == [200_000_000, 1_500_000_000, 50_000, 0, 123]


def test_swarm_token_cap_stops_run_and_attributes_usage(project):
    tmp, g, fake = project
    run_swarm(tmp, fake, "work", 60, "--token-cap", "100k")      # one session reports 524k tokens
    calls = (tmp / "calls.txt").read_text().splitlines()
    assert len(calls) == 1, calls                                # cap checked before the 2nd session
    assert "--output-format json" in calls[0]
    log = (tmp / ".cg" / "logs" / "agent-1.log").read_text()
    assert "did some work" in log and "token cap reached" in log
    from cardgraph import usage
    run = json.loads((tmp / ".cg" / "run.json").read_text())
    assert run["token_cap"] == 100_000 and run["end_reason"] == "token cap" and run["ended"]
    assert usage.run_total(g.conn, run["run"]) == 524_000
    assert usage.by_agent(g.conn, run["run"])[0]["tokens"] == 524_000
    # the session claimed Imo.root, so its tokens count toward that problem
    assert usage.by_root(g.conn) == [{"root": "Imo.root", "tokens": 524_000, "cost": 1.25}]
    assert g.q1("SELECT COUNT(*) AS n FROM claims")["n"] == 0


def test_swarm_detaches_and_survives_its_caller(project):
    tmp, g, fake = project
    elapsed = run_swarm(tmp, fake, "work", 8, "--token-cap", "0", foreground=False, FAKE_SLEEP="2")
    assert elapsed < 6                                           # returned while agents keep working
    run = json.loads((tmp / ".cg" / "run.json").read_text())
    assert run["ended"] is None and (tmp / ".cg" / "swarm.pids").exists()
    deadline = time.time() + 40
    while time.time() < deadline and json.loads((tmp / ".cg" / "run.json").read_text())["ended"] is None:
        time.sleep(0.5)
    run = json.loads((tmp / ".cg" / "run.json").read_text())
    assert run["ended"] and run["end_reason"] == "deadline"
    assert len((tmp / "calls.txt").read_text().splitlines()) >= 1
    assert not (tmp / ".cg" / "swarm.pids").exists()
