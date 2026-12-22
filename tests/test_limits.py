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
if [[ "$2" == "Reply with the single word OK." ]]; then   # the plan-usage probe (cardgraph.plangate)
  u=$(cat "${FAKE_UTIL_FILE:-/dev/null}" 2>/dev/null); u=${u:-0.1}
  printf '{"type":"rate_limit_event","rate_limit_info":{"status":"allowed","unifiedWindows":{"five_hour":{"utilization":%s,"resetsAt":%s,"status":"allowed"}}}}' "$u" "$(( $(date +%s) + 3600 ))"; echo
  exit 0
fi
echo "call $(date +%s) $CG_AGENT watchdog=$CLAUDE_CODE_RETRY_WATCHDOG args=$*" >> "$CG_ROOT/calls.txt"
"{cg}" claim Imo.root >/dev/null
case "$FAKE_MODE" in
  limit) echo "You've hit your session limit · resets in 3h"; exit 1 ;;
  crash) echo "unexpected failure"; exit 1 ;;
  work)  if [[ -n "${CG_TRANSCRIPT_DIR:-}" ]]; then   # a transcript, as Claude Code writes as it goes
           mkdir -p "$CG_TRANSCRIPT_DIR"
           python3 -c 'import json,sys,uuid,datetime; f=open(sys.argv[1]+"/"+str(uuid.uuid4())+".jsonl","w"); ts=datetime.datetime.now(datetime.timezone.utc).isoformat()
f.write(json.dumps({"type":"user","timestamp":ts,"message":{"content":sys.argv[2]}})+"\\n")
f.write(json.dumps({"type":"assistant","timestamp":ts,"message":{"id":"m1","model":"fake","usage":{"input_tokens":7,"output_tokens":5,"cache_read_input_tokens":0,"cache_creation_input_tokens":0}}})+"\\n")' "$CG_TRANSCRIPT_DIR" "$2"
         fi
         sleep "${FAKE_SLEEP:-0}"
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


def test_session_wall_clock_limit_and_no_waiting_tools(project):
    tmp, g, fake = project
    elapsed = run_swarm(tmp, fake, "work", 15, FAKE_SLEEP="300", CG_TRANSCRIPT_DIR=str(tmp / "transcripts"))
    assert elapsed < 60                              # killed at the deadline, not after 300 s
    # the killed session reported nothing; its usage was filled from the transcript at once
    row = g.q1("SELECT input_tokens, output_tokens, transcript FROM sessions")
    assert (row["input_tokens"], row["output_tokens"]) == (7, 5) and row["transcript"]
    calls = (tmp / "calls.txt").read_text().splitlines()
    assert "--disallowedTools Monitor ScheduleWakeup CronCreate" in calls[0]
    log = (tmp / ".cg" / "logs" / "agent-1.log").read_text()
    assert "wall-clock limit" in log
    assert g.q1("SELECT COUNT(*) AS n FROM claims")["n"] == 0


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


def _transcript(path, first_user, t0, responses):
    """Write a minimal Claude Code transcript: one user line, then assistant lines.
    Each response appears twice (two content blocks share an id), as in real transcripts."""
    from datetime import datetime, timezone
    iso = lambda t: datetime.fromtimestamp(t, timezone.utc).isoformat().replace("+00:00", "Z")
    lines = [{"type": "user", "timestamp": iso(t0), "message": {"role": "user", "content": first_user}}]
    for i, (dt, inp, out) in enumerate(responses):
        msg = {"id": f"msg_{i}", "model": "claude-opus-5-5",
               "usage": {"input_tokens": inp, "cache_creation_input_tokens": 0,
                         "cache_read_input_tokens": 1000, "output_tokens": out}}
        lines += [{"type": "assistant", "timestamp": iso(t0 + dt), "message": msg}] * 2
    path.write_text("\n".join(json.dumps(l) for l in lines) + "\n")


def test_import_usage_from_transcripts(project):
    from cardgraph import usage
    tmp, g, fake = project
    tdir = tmp / "transcripts"; tdir.mkdir()
    t0 = time.time() - 3600
    rid = g.card("Imo.root")["id"]
    # agent-1's session (named prompt) and two unnamed early sessions that overlap it
    _transcript(tdir / "s1.jsonl", 'You are agent "agent-1"; ... Read /x/agents/SOLVER.md', t0, [(5, 10, 5), (60, 10, 5)])
    _transcript(tdir / "s2.jsonl", "Read agents/SOLVER.md and follow its loop.", t0 + 1, [(5, 3, 1), (50, 3, 1)])
    _transcript(tdir / "s3.jsonl", "Read agents/SOLVER.md and follow its loop.", t0 + 40, [(2, 1, 1)])
    _transcript(tdir / "other.jsonl", "fix my code", t0, [(1, 1, 1)])         # not a swarm session
    sid = g.new_submission(rid, "agent-2", "prove", "x", "")
    g.conn.execute("UPDATE submissions SET created_at=? WHERE id=?", (t0 + 20, sid))  # agent-2 submitted during s2
    rows = usage.import_transcripts(g, tdir)
    by = {r["session"]: r for r in rows}
    assert set(by) == {"s1", "s2", "s3"}
    assert by["s1"]["input_tokens"] == 20 and by["s1"]["responses"] == 2            # duplicates collapsed
    assert by["s2"]["agent"] == "agent-2" and by["s2"]["agent_inferred"]            # unique submitter
    # s3 overlaps both agent-1's and agent-2's sessions and wrote nothing: ambiguous
    assert by["s3"]["agent"] == "agent-?"
    # had s2 ended before s3 began, agent-2 (the run's only other active agent) would be inferred
    assert by["s2"]["roots"] == ["Imo.root"]
    assert usage.import_transcripts(g, tdir) == []                                  # idempotent
    assert g.q1("SELECT COUNT(*) AS n FROM sessions WHERE transcript IS NOT NULL")["n"] == 3


def test_import_usage_does_not_double_count_recorded_sessions(project):
    from cardgraph import usage
    tmp, g, fake = project
    tdir = tmp / "transcripts"; tdir.mkdir()
    t0 = time.time() - 3600
    prompt = lambda a: f'You are agent "{a}"; ... Read /x/agents/DISCOVERY.md (and /x/agents/SOLVER.md)'
    _transcript(tdir / "sid-a.jsonl", prompt("agent-1"), t0, [(5, 10, 5), (60, 10, 5)])
    _transcript(tdir / "legacy.jsonl", prompt("agent-2"), t0, [(5, 10, 5)])
    _transcript(tdir / "killed.jsonl", prompt("agent-3"), t0, [(5, 7, 1), (90, 7, 1)])
    _transcript(tdir / "new.jsonl", prompt("agent-4"), t0, [(5, 2, 1)])
    ok = lambda sid: json.dumps({"type": "result", "session_id": sid, "total_cost_usd": 1.0,
                                 "usage": {"input_tokens": 999, "output_tokens": 1}})
    usage.record_session(g, run="r", agent="agent-1", start=t0 - 2, end=t0 + 70, exit_code=0, output=ok("sid-a"))
    usage.record_session(g, run="r", agent="agent-2", start=t0 - 2, end=t0 + 70, exit_code=0, output=ok(""))
    usage.record_session(g, run="r", agent="agent-3", start=t0 - 2, end=t0 + 100, exit_code=124, output="")
    rows = {r["session"]: r["action"] for r in usage.import_transcripts(g, tdir)}
    assert rows == {"killed": "filled", "new": "inserted"}       # sid-a and legacy are already counted
    n = lambda q, *a: g.q1(q, *a)["n"]
    assert n("SELECT COUNT(*) AS n FROM sessions") == 4
    assert n("SELECT input_tokens AS n FROM sessions WHERE agent='agent-1'") == 999   # recorded usage kept
    assert n("SELECT input_tokens AS n FROM sessions WHERE agent='agent-3'") == 14    # filled from transcript
    assert n("SELECT COUNT(*) AS n FROM sessions WHERE transcript IS NOT NULL") == 4  # all linked
    assert usage.import_transcripts(g, tdir) == []
    assert usage.remove_imported(g) == 1                         # only the inserted one


def test_import_usage_matches_back_to_back_short_sessions(project):
    from cardgraph import usage
    tmp, g, fake = project
    tdir = tmp / "transcripts"; tdir.mkdir()
    t0 = time.time() - 3600
    prompt = 'You are agent "agent-1"; ... Read /x/agents/SOLVER.md'
    ok = json.dumps({"type": "result", "usage": {"input_tokens": 50}})
    for i in range(3):                      # 30 s sessions, 5 s apart: each fits the others' slack
        s0 = t0 + 35 * i
        _transcript(tdir / f"s{i}.jsonl", prompt, s0 + 1, [(2, 9, 1), (28, 9, 1)])
        usage.record_session(g, run="r", agent="agent-1", start=s0, end=s0 + 30, exit_code=0, output=ok)
    assert usage.import_transcripts(g, tdir) == []          # all three linked, none double-counted
    assert g.q1("SELECT COUNT(*) AS n FROM sessions")["n"] == 3
    assert g.q1("SELECT COUNT(*) AS n FROM sessions WHERE transcript IS NOT NULL")["n"] == 3


def test_running_sessions_end_once_every_root_is_settled(project):
    """Agents check the frontier only between sessions; the run-level watcher ends sessions that
    are still running once nothing is left to do (a solved run used to idle on for hours)."""
    import threading
    tmp, g, fake = project
    def settle():
        time.sleep(4)
        conn = db.connect(tmp / ".cg" / "cards.db")      # sqlite connections are per thread
        conn.execute("UPDATE cards SET status='Proved' WHERE name='Imo.root'")
        conn.commit()
    threading.Thread(target=settle, daemon=True).start()
    elapsed = run_swarm(tmp, fake, "work", 90, FAKE_SLEEP="300", CG_DONE_POLL_S="2")
    assert elapsed < 40, elapsed                     # not the 90 s deadline, not the 300 s session
    log = (tmp / ".cg" / "logs" / "agent-1.log").read_text()
    assert "ended early" in log and "frontier empty" in log
    assert json.loads((tmp / ".cg" / "run.json").read_text())["end_reason"] == "finished"


# ------------------------------------------------------------------ plan-usage gate
def test_plangate_parse_and_decide():
    from cardgraph.plangate import decide, parse_stream
    ev = {"type": "rate_limit_event", "rate_limit_info": {"status": "allowed", "unifiedWindows": {
        "five_hour": {"utilization": 0.42, "resetsAt": 2000, "status": "allowed"}}}}
    st = parse_stream("noise\n" + json.dumps({"type": "system"}) + "\n" + json.dumps(ev) + "\n")
    assert st == {"utilization": 0.42, "resets_at": 2000, "status": "allowed"}
    assert decide(st, 0.9, now=1000)[0] == 0
    wait, why = decide({**st, "utilization": 0.93}, 0.9, now=1000, margin_s=120)
    assert wait == 1120 and "93%" in why
    assert decide({"utilization": None}, 0.9)[0] == 0          # unknown never blocks
    assert decide({"utilization": 1.0, "resets_at": None}, 0.9)[0] == 600


def test_lean_slots_bound_concurrency(tmp_path, monkeypatch):
    import threading
    from cardgraph.lean_project import lean_slot
    monkeypatch.setenv("CG_LEAN_SLOTS", "2")
    monkeypatch.setenv("CG_LEAN_SLOT_DIR", str(tmp_path))
    active, peak, lock = [0], [0], threading.Lock()
    def work():
        with lean_slot():
            with lock:
                active[0] += 1; peak[0] = max(peak[0], active[0])
            time.sleep(0.3)
            with lock:
                active[0] -= 1
    ts = [threading.Thread(target=work) for _ in range(6)]
    [t.start() for t in ts]; [t.join() for t in ts]
    assert peak[0] == 2


def test_swarm_waits_at_the_plan_cap(project):
    """Over the cap, no session starts: the agent waits for the window to reset."""
    tmp, g, fake = project
    (tmp / "util").write_text("0.95")
    run_swarm(tmp, fake, "work", 12, CG_PLAN_CAP="0.9", FAKE_UTIL_FILE=str(tmp / "util"),
              CG_PLAN_STATE=str(tmp / "plan.json"))
    assert not (tmp / "calls.txt").exists()
    log = (tmp / ".cg" / "logs" / "agent-1.log").read_text()
    assert "plan 5h usage 95% >= cap 90%" in log


def test_swarm_ends_running_sessions_at_the_plan_cap(project):
    """A session already running when usage crosses the cap is ended by the watcher."""
    import threading
    tmp, g, fake = project
    (tmp / "util").write_text("0.5")
    def rise():
        time.sleep(5)
        (tmp / "util").write_text("0.92")
    threading.Thread(target=rise, daemon=True).start()
    run_swarm(tmp, fake, "work", 25, FAKE_SLEEP="300", CG_PLAN_CAP="0.9", FAKE_UTIL_FILE=str(tmp / "util"),
              CG_PLAN_STATE=str(tmp / "plan.json"), CG_PLAN_MAX_AGE_S="1", CG_DONE_POLL_S="2")
    calls = (tmp / "calls.txt").read_text().splitlines()
    assert len(calls) == 1, calls                    # no new session after the cap
    log = (tmp / ".cg" / "logs" / "agent-1.log").read_text()
    assert "ended early by the run watcher" in log and "plan 5h usage 92% >= cap 90%" in log
    assert "plan 5h usage at the cap" in (tmp / ".cg" / "swarm.out").read_text()
