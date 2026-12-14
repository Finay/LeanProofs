"""Discovery layer: notes, blind refereeing, promotion gate, briefs, steering, sandbox."""

from __future__ import annotations

import json
import shutil
import time

import pytest

from cardgraph import discovery as D
from cardgraph.graph import GraphError
from cardgraph.usage import record_session

from test_cardgraph import card, env, submit  # noqa: F401  (fixture)

BODY = "Claim: the filtering step leaves at most m/4 edges. Proof sketch: count heavy edges per round, then sum."
REPORT = "Checked the per-round count against the definition; the sum over rounds is bounded as claimed."


def test_blind_refereeing_quorum_and_revisions(env):
    cfg, g, mirror = env
    nid = D.add_note(g, kind="proof-sketch", title="filtering bound", body=BODY, author="explorer-1")
    with pytest.raises(GraphError, match="own note"):
        D.referee(g, nid, referee="explorer-1", joint="step 1", verdict="pass", body=REPORT)
    assert D.referee(g, nid, referee="ref-1", joint="step 2 sum", verdict="pass", body=REPORT) == "open"
    # ref-2 can't see ref-1's report on this revision until it files its own
    shown, hidden = D.visible_reports(g, nid, "ref-2", "referee")
    assert shown == [] and hidden
    assert D.referee(g, nid, referee="ref-2", joint="step 1 count", verdict="pass", body=REPORT) == "refereed"
    shown, hidden = D.visible_reports(g, nid, "ref-2", "referee")
    assert len(shown) == 2 and not hidden
    with pytest.raises(GraphError, match="already refereed"):
        D.referee(g, nid, referee="ref-2", joint="again", verdict="pass", body=REPORT)
    # an edit starts a new revision: old passes stop counting
    assert D.edit_note(g, nid, body=BODY + " (fixed constant)", author="explorer-1") == 2
    assert D.note(g, nid)["status"] == "open"
    D.referee(g, nid, referee="ref-1", joint="step 2", verdict="pass", body=REPORT)
    assert D.referee(g, nid, referee="ref-3", joint="step 3", verdict="fatal", body=REPORT + " But step 3 fails.") == "open"
    D.referee(g, nid, referee="ref-4", joint="step 1", verdict="pass", body=REPORT)
    assert D.note(g, nid)["status"] == "open"          # a fatal report on the revision blocks it
    assert [n["id"] for n in D.needs_referee(g, "ref-5")] == [nid]
    assert D.needs_referee(g, "ref-1") == []           # already filed on r2


def test_refute_feeds_dead_end_ledger(env):
    cfg, g, mirror = env
    nid = D.add_note(g, kind="conjecture", title="every graph has a light cycle cover", body=BODY, author="e1")
    with pytest.raises(GraphError, match="needs evidence"):
        D.refute(g, nid, "skeptic", "no")
    D.refute(g, nid, "skeptic", "counterexample: K4 with weights 1..6, see experiment #3")
    D.add_note(g, kind="dead-end", title="greedy contraction by degree", body="loops forever on stars", author="e2")
    titles = {n["title"] for n in D.dead_ends(g)}
    assert titles == {"every graph has a light cycle cover", "greedy contraction by degree"}
    with pytest.raises(GraphError, match="refuted"):
        D.edit_note(g, nid, body="x", author="e1")


def test_promotion_gate(env):
    cfg, g, mirror = env
    card(g, mirror, "Risky.step", root=True)
    nid = D.add_note(g, kind="proof-sketch", title="o(m alpha) via filtering", body=BODY, author="e1")
    with pytest.raises(GraphError, match="not refereed"):
        D.promote(g, nid, agent="coord", risky_card="Risky.step")
    D.referee(g, nid, referee="r1", joint="a", verdict="pass", body=REPORT)
    D.referee(g, nid, referee="r2", joint="b", verdict="pass", body=REPORT)
    with pytest.raises(GraphError, match="isn't proved yet"):
        D.promote(g, nid, agent="coord", risky_card="Risky.step")
    submit(g, mirror, "Risky.step")
    D.promote(g, nid, agent="coord", risky_card="Risky.step")
    n = D.note(g, nid)
    assert n["status"] == "promoted" and "risky-card:Risky.step" in D.links(g, nid)


def test_briefs_budget_and_take(env):
    cfg, g, mirror = env
    kw = dict(direction="derandomize the sampling lemma via pessimistic estimators",
              rationale="KKT sampling is the only known linear filter", control="must fail for weights given by an adversary",
              kill="no supported note after the budget", author="coord")
    b1 = D.add_brief(g, title="derandomize", forecast=0.2, token_budget=1000, **kw)
    b2 = D.add_brief(g, title="lower-bound side", forecast=0.05, token_budget=10**9, **kw)
    assert D.take_brief(g, "e1")["id"] == b1                  # highest forecast first
    assert D.take_brief(g, "e1")["id"] == b1                  # keeps its own brief
    assert D.take_brief(g, "e2")["id"] == b2
    # spend past b1's budget: it is retired and e1 gets nothing new (b2 is taken)
    out = json.dumps({"type": "result", "usage": {"input_tokens": 2000}})
    sid, _, _ = record_session(g, run="r", agent="e1", start=time.time(), end=time.time(), exit_code=0, output=out)
    g.conn.execute("UPDATE sessions SET brief_id=? WHERE id=?", (b1, sid))
    assert D.take_brief(g, "e1") is None
    row = g.q1("SELECT status, outcome FROM briefs WHERE id=?", b1)
    assert row["status"] == "retired" and "refereed notes under this brief: none" in row["outcome"]
    with pytest.raises(GraphError, match="probability"):
        D.add_brief(g, title="x", forecast=2, token_budget=1, **kw)


def test_steering(env):
    cfg, g, mirror = env
    s1 = D.steer(g, "Avoid structural graph theory.", "operator")
    D.steer(g, "Prefer deterministic filtering.", "operator")
    g.conn.execute("UPDATE steers SET removed_at=1 WHERE id=?", (s1,))
    assert [r["body"] for r in D.active_steers(g)] == ["Prefer deterministic filtering."]


@pytest.mark.skipif(not shutil.which("bwrap"), reason="bubblewrap not installed")
def test_sandbox_isolation_and_record(env):
    from cardgraph import sandbox
    cfg, g, mirror = env
    nid = D.add_note(g, kind="conjecture", title="c", body=BODY, author="e1")
    eid, r = sandbox.run_experiment(g, agent="e1", note_id=nid, timeout_s=20, mem_mb=512, script=(
        "import os, socket\n"
        "print('home', os.path.exists('/home'))\n"
        "try:\n  socket.create_connection(('1.1.1.1', 80), timeout=2); print('net open')\n"
        "except OSError: print('net blocked')\n"
        "print(sum(range(10)))\n"))
    assert r["exit_code"] == 0 and r["stdout"].split() == ["home", "False", "net", "blocked", "45"]
    assert f"experiment:{eid}" in D.links(g, nid)
    _, r = sandbox.run_experiment(g, agent="e1", timeout_s=3, mem_mb=512, script="while True: pass\n")
    assert r["exit_code"] != 0


def test_swarm_discovery_roles_are_blind(tmp_path):
    """Explorers get their brief, steering reaches the prompt, web tools are removed, deny
    settings are passed, the role reaches cg via CG_ROLE, and brief tokens are recorded."""
    import os, re, subprocess
    from pathlib import Path
    from cardgraph import db
    from cardgraph.graph import Graph
    from cardgraph.lean_project import Config
    repo = Path(__file__).resolve().parents[1]
    cfg = Config(root=tmp_path, mathlib_rev=None); cfg.save()
    g = Graph(db.connect(cfg.db_path))
    g.insert_card(name="Open.root", preamble="", statement="theorem Open.root : True := by sorry",
                  nl="root", source="", agent="human", is_root=True)
    bid = D.add_brief(g, title="try filtering", direction="deterministic filtering of heavy edges",
                      rationale="the randomized version works", control="must fail when weights are adversarial",
                      kill="no supported note after budget", forecast=0.2, token_budget=10**9, author="coord")
    D.steer(g, "Avoid structural graph theory.", "operator")
    fake = tmp_path / "fake-claude"
    fake.write_text('#!/usr/bin/env bash\n'
                    'printf "call %s role=%s args=%s\\n" "$CG_AGENT" "$CG_ROLE" "$*" >> "$CG_ROOT/calls.txt"\n'
                    'echo \'{"type":"result","is_error":false,"result":"ok","usage":{"input_tokens":500}}\'\n')
    fake.chmod(0o755)
    env = dict(os.environ, CG_ROOT=str(tmp_path), CG_CLAUDE=str(fake), CG_FOREGROUND="1", CG_NO_WEB="1",
               CG_DENY_PATHS=str(repo), CG_DEADLINE_SECONDS="6")
    subprocess.run([str(repo / "scripts" / "swarm.sh"), "1", "--roles", "explorer", "--token-cap", "0"],
                   env=env, check=True, timeout=60, capture_output=True)
    calls = [c for c in re.split(r"^call ", (tmp_path / "calls.txt").read_text(), flags=re.M) if c.strip()]
    first = calls[0]
    assert "role=explorer" in first and f"Your brief is #{bid}" in first and "DISCOVERY.md" in first
    assert "Operator steering (follow it): - Avoid structural graph theory." in first
    assert "--disallowedTools Monitor ScheduleWakeup CronCreate WebSearch WebFetch" in first and "WebSearch WebFetch --output" not in first
    assert "--settings" in first and str(repo) in first
    assert g.q1("SELECT COUNT(*) AS n FROM sessions WHERE brief_id=?", bid)["n"] == len(calls)
    assert D.brief_spent(g, bid) == 500 * len(calls)
