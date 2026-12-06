"""Model escalation: necessity rules, usage gating, frontier reservation, and the
real swarm.sh loop running an escalated session with a fake `claude`."""

from __future__ import annotations

import json
import os
import re
import subprocess
import time
from pathlib import Path

import pytest

from cardgraph import db, escalation
from cardgraph.graph import Graph, GraphError
from cardgraph.lean_project import Config
from cardgraph.usage import record_session

from test_cardgraph import FakeRunner, card, env, submit  # noqa: F401  (fixture)

REASON = "tried induction on n and a direct omega proof; the key inequality needs a convexity argument"
REPO = Path(__file__).resolve().parents[1]


def fail(g, mirror, name, n):
    for _ in range(n):
        assert submit(g, mirror, name, body="theorem solution : True := trivial -- FAKE: WA").status == "WA"


def test_request_rules(env):
    cfg, g, mirror = env
    card(g, mirror, "R", root=True)
    with pytest.raises(GraphError, match="shows 0 failed verification"):
        escalation.request(g, cfg, card_name="R", agent="a1", reason=REASON)
    fail(g, mirror, "R", 2)
    with pytest.raises(GraphError, match="shows 2 failed verification"):
        escalation.request(g, cfg, card_name="R", agent="a1", reason=REASON)
    fail(g, mirror, "R", 1)
    with pytest.raises(GraphError, match="real --reason"):
        escalation.request(g, cfg, card_name="R", agent="a1", reason="stuck")
    g.claim("R", "a1", 600)
    eid = escalation.request(g, cfg, card_name="R", agent="a1", reason=REASON)
    assert g.q1("SELECT COUNT(*) AS n FROM claims")["n"] == 0          # reserved, not claimed
    assert g.frontier() == []                                          # off the frontier
    assert g.frontier(include_claimed=True)[0]["escalation"]["id"] == eid
    with pytest.raises(GraphError, match="already has escalation"):
        escalation.request(g, cfg, card_name="R", agent="a2", reason=REASON)
    # once used, the card can't be escalated again (max_per_card = 1)
    e = escalation.take(g, cfg, agent="a2", run="r1", token_cap=0)
    assert e["card"] == "R" and "ESCALATED SESSION" in escalation.prompt_for(e)
    assert escalation.finish(g, eid, "did stuff").startswith("used")
    with pytest.raises(GraphError, match="already had 1 escalated"):
        escalation.request(g, cfg, card_name="R", agent="a1", reason=REASON)
    # humans can force it
    assert escalation.request(g, cfg, card_name="R", agent="human", reason="x", force=True)


def test_proved_card_not_escalated_and_stale_request_cancelled(env):
    cfg, g, mirror = env
    card(g, mirror, "A"); fail(g, mirror, "A", 3)
    escalation.request(g, cfg, card_name="A", agent="a1", reason=REASON)
    # someone proves it before the escalation runs (e.g. a human)
    g.conn.execute("UPDATE cards SET status='Proved' WHERE name='A'")
    assert escalation.take(g, cfg, agent="a2", run="r1", token_cap=0) is None
    assert g.q1("SELECT status FROM escalations")["status"] == "cancelled"
    with pytest.raises(GraphError, match="only open cards"):
        escalation.request(g, cfg, card_name="A", agent="a1", reason=REASON)


def _spend(g, run, tokens):
    out = json.dumps({"type": "result", "usage": {"input_tokens": tokens}})
    record_session(g, run=run, agent="a9", start=time.time(), end=time.time(), exit_code=0, output=out)


def test_take_only_while_usage_remains(env):
    cfg, g, mirror = env
    card(g, mirror, "A"); fail(g, mirror, "A", 3)
    escalation.request(g, cfg, card_name="A", agent="a1", reason=REASON)
    _spend(g, "r1", 800)                         # 80% of a 1000-token cap used; needs 25% left
    assert "needs 25% of the cap left" in escalation.denial(g, cfg, "r1", 1000)
    assert escalation.take(g, cfg, agent="a2", run="r1", token_cap=1000) is None
    assert escalation.take(g, cfg, agent="a2", run="r1", token_cap=10_000) is not None
    # per-run limit
    cfg.escalation_max_per_run = 1
    assert "already used 1 escalations" in escalation.denial(g, cfg, "r1", 10_000)


def test_model_limit_requeues_and_blocks(env):
    cfg, g, mirror = env
    card(g, mirror, "A"); fail(g, mirror, "A", 3)
    eid = escalation.request(g, cfg, card_name="A", agent="a1", reason=REASON)
    escalation.take(g, cfg, agent="a2", run="r1", token_cap=0)
    note = escalation.finish(g, eid, "You've hit your Fable limit · resets in 2h")
    assert note.startswith("model-limit")
    assert g.q1("SELECT status FROM escalations WHERE id=?", eid)["status"] == "pending"
    assert escalation.blocked_until(g) > time.time() + 3600
    assert "usage limit until" in escalation.denial(g, cfg, "r1", 0)
    # while the model is blocked, the waiting card is back on the frontier for default-model agents
    assert [i["card"]["name"] for i in g.frontier(root="A")] == ["A"]
    # an account-wide limit requeues without blocking the model
    g.conn.execute("DELETE FROM meta")
    escalation.take(g, cfg, agent="a2", run="r1", token_cap=0)
    assert escalation.finish(g, eid, "You've hit your session limit · resets 3pm").startswith("requeued")
    assert escalation.blocked_until(g) == 0


# ------------------------------------------------------------- swarm.sh e2e
FAKE = """#!/usr/bin/env bash
echo "call $CG_AGENT args=$*" >> "$CG_ROOT/calls.txt"
model=default; [[ "$*" == *"--model claude-fable-5-2"* ]] && model=claude-fable-5-2
if [[ "$FAKE_MODE" == fablelimit && $model == claude-fable-5-2 ]]; then
  echo "You've hit your Fable limit · resets in 2h"; exit 1
fi
echo '{"type":"result","is_error":false,"num_turns":3,"result":"worked","total_cost_usd":0.5,"modelUsage":{"'$model'":{}},"usage":{"input_tokens":10,"cache_creation_input_tokens":0,"cache_read_input_tokens":1000,"output_tokens":5}}'
"""


@pytest.fixture
def esc_project(tmp_path):
    cfg = Config(root=tmp_path, mathlib_rev=None)
    cfg.save()
    g = Graph(db.connect(cfg.db_path))
    cid = g.insert_card(name="Hard.root", preamble="", statement="theorem Hard.root : True := by sorry",
                        nl="root", source="", agent="human", is_root=True)
    for _ in range(3):
        sid = g.new_submission(cid, "a1", "prove", "x", "")
        g.finish_submission(sid, "WA", "wrong type")
    escalation.request(g, cfg, card_name="Hard.root", agent="a1", reason=REASON)
    fake = tmp_path / "fake-claude"
    fake.write_text(FAKE); fake.chmod(0o755)
    return tmp_path, g, fake


def _run(tmp, fake, mode, seconds):
    env = dict(os.environ, CG_ROOT=str(tmp), CG_CLAUDE=str(fake), FAKE_MODE=mode, CG_FOREGROUND="1",
               CG_DEADLINE_SECONDS=str(seconds))
    subprocess.run([str(REPO / "scripts" / "swarm.sh"), "1", "--token-cap", "10M"], env=env, check=True,
                   timeout=seconds + 60, capture_output=True)
    # one record per call; the escalated prompt itself spans several lines
    return [c for c in re.split(r"^call ", (tmp / "calls.txt").read_text(), flags=re.M) if c.strip()]


def test_swarm_runs_escalated_session(esc_project):
    tmp, g, fake = esc_project
    calls = _run(tmp, fake, "work", 9)
    assert "--model claude-fable-5-2" in calls[0] and "ESCALATED SESSION" in calls[0]
    assert all("--model" not in c for c in calls[1:])            # later sessions use the default model
    assert g.q1("SELECT status FROM escalations")["status"] == "used"
    models = [r["model"] for r in g.q("SELECT model FROM sessions ORDER BY id")]
    assert models[0] == "claude-fable-5-2" and all(m == "default" for m in models[1:])


def test_swarm_falls_back_when_fable_limited(esc_project):
    tmp, g, fake = esc_project
    calls = _run(tmp, fake, "fablelimit", 9)
    assert "--model claude-fable-5-2" in calls[0]
    assert len(calls) >= 2 and "--model" not in calls[1]          # carried on with the default model
    assert g.q1("SELECT status FROM escalations")["status"] == "pending"
    assert escalation.blocked_until(g) > time.time()
    assert "pausing" not in (tmp / ".cg" / "logs" / "agent-1.log").read_text()



def test_stalls_and_failed_checks_make_escalation_reachable(env):
    """Agents rarely submit failing proofs (they iterate with `cg check`), so the other
    two difficulty signals must be able to trigger escalation on their own (R5)."""
    cfg, g, mirror = env
    card(g, mirror, "S", root=True); card(g, mirror, "C", root=True); card(g, mirror, "P", root=True)
    # stalls: two sessions claim S and give it up without progress
    for agent in ("a1", "a2"):
        g.claim("S", agent, 600)
        assert g.release("S", agent) == 1
    assert g.difficulty(g.card("S")["id"])["stalls"] == 2
    assert escalation.eligible(g, cfg, g.card("S")["id"]) == "2 sessions gave it up without progress"
    assert escalation.request(g, cfg, card_name="S", agent="a1", reason=REASON)
    # release_all after a session counts too, but an accepted proof in between does not
    g.claim("P", "a3", 600)
    submit(g, mirror, "P", agent="a3")                     # accepted: claim cleared, no stall
    assert g.release_all("a3") == 0 and g.difficulty(g.card("P")["id"])["stalls"] == 0
    # failed checks
    cid = g.card("C")["id"]
    for _ in range(cfg.escalation_min_check_failures - 1):
        g.record_check(cid, "a1", False)
    g.record_check(cid, "a1", True)
    assert escalation.eligible(g, cfg, cid) is None
    g.record_check(cid, "a1", False)
    assert escalation.eligible(g, cfg, cid) == f"{cfg.escalation_min_check_failures} failed compile checks"


def test_escalated_prompt_offers_planning_and_refereeing():
    p = escalation.prompt_for({"card": "X", "model": "claude-fable-5-2", "requested_by": "a1", "reason": REASON})
    assert "./cg guide X" in p and "split it" in p and "referee it" in p and "disprove" in p


def test_swarm_roles(esc_project):
    tmp, g, fake = esc_project
    g.conn.execute("UPDATE escalations SET status='cancelled'")         # roles only, no escalation
    env = dict(os.environ, CG_ROOT=str(tmp), CG_CLAUDE=str(fake), FAKE_MODE="work", CG_FOREGROUND="1",
               CG_DEADLINE_SECONDS="8")
    subprocess.run([str(REPO / "scripts" / "swarm.sh"), "2", "--roles", "reviewer@claude-fable-5-2,prover",
                    "--token-cap", "0"], env=env, check=True, timeout=70, capture_output=True)
    calls = [c for c in re.split(r"^call ", (tmp / "calls.txt").read_text(), flags=re.M) if c.strip()]
    rev = [c for c in calls if c.startswith("agent-1")]
    prov = [c for c in calls if c.startswith("agent-2")]
    assert rev and all("Your role in this swarm is reviewer" in c and "--model claude-fable-5-2" in c for c in rev)
    assert prov and all("Your role in this swarm is prover" in c and "--model" not in c for c in prov)
    assert json.loads((tmp / ".cg" / "run.json").read_text())["roles"] == ["reviewer@claude-fable-5-2", "prover"]
    bad = subprocess.run([str(REPO / "scripts" / "swarm.sh"), "1", "--roles", "wizard"], env=env,
                         capture_output=True, text=True)
    assert bad.returncode == 2 and "bad --roles" in bad.stdout
