"""CLI smoke test through main(), with Lean replaced by the fake runner."""

from __future__ import annotations

import pytest

from cardgraph import cli
from cardgraph.lean_project import Config, Mirror

from test_cardgraph import FakeRunner


@pytest.fixture
def project(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    orig = Mirror.__init__

    def fake_init(self, cfg, runner=None):
        orig(self, cfg, FakeRunner(cfg.mirror))

    monkeypatch.setattr(Mirror, "__init__", fake_init)
    assert cli.main(["init", "--no-mathlib", "--no-lake"]) == 0
    return tmp_path


def run(capsys, *argv):
    code = cli.main(list(argv))
    return code, capsys.readouterr().out


def test_cli_flow(project, capsys):
    (project / "root.lean").write_text("theorem Demo.root (n : Nat) : n = n := by sorry")
    (project / "child.lean").write_text("theorem Demo.child (n : Nat) : n = n := by sorry")
    assert run(capsys, "add-card", "--name", "Demo.root", "--statement-file", "root.lean",
               "--nl", "Reflexivity.", "--root", "--approve")[0] == 0
    assert run(capsys, "--agent", "a2", "add-card", "--name", "Demo.child", "--statement-file",
               "child.lean", "--nl", "Reflexivity again.")[0] == 0
    code, out = run(capsys, "add-card", "--name", "Bad", "--statement", "theorem Bad : True := trivial",
                    "--nl", "x")
    assert code == 1 and "REJECTED" in out

    (project / "sk.lean").write_text("import Theorems.Thm_Demo_child\n\n"
                                     "theorem solution (n : Nat) : n = n := Demo.child n\n")
    code, out = run(capsys, "--agent", "a1", "verify", "Demo.root", "sk.lean")
    assert code == 0 and "SKETCH_ACCEPTED" in out

    code, out = run(capsys, "frontier")
    assert "Demo.child" in out and "Demo.root" not in out
    assert run(capsys, "--agent", "a1", "claim", "Demo.child")[0] == 0
    code, out = run(capsys, "--agent", "a3", "claim", "Demo.child")
    assert code == 1
    assert run(capsys, "--agent", "a1", "review", "Demo.child", "ok", "--comment", "true")[0] == 0
    assert run(capsys, "--agent", "a1", "post", "working", "on", "child", "--card", "Demo.child")[0] == 0
    assert "working on child" in run(capsys, "feed")[1]

    (project / "pf.lean").write_text("theorem solution (n : Nat) : n = n := rfl\n")
    code, out = run(capsys, "--agent", "a1", "verify", "Demo.child", "pf.lean")
    assert code == 0 and "newly PROVED: Demo.child, Demo.root" in out

    code, out = run(capsys, "show", "Demo.root")
    assert "PROVED" in out and "Demo.child[Proved]" in out
    assert "PROVED" in run(capsys, "tree")[1]
    assert "Proved=2" in run(capsys, "status")[1]
    code, out = run(capsys, "assemble", "Demo.root")
    assert code == 0 and "assembled 2 cards" in out
    assert (project / ".cg" / "assembled" / "Demo_root" / "FinalCheck.lean").exists()


def test_cli_refs(project, capsys):
    refs = project / "problems" / "demo" / "refs"
    refs.mkdir(parents=True)
    (refs / "ankeny1957.txt").write_text("Sums of three squares ...")
    (project / "root.lean").write_text("theorem Demo.root (n : Nat) : n = n := by sorry")
    (project / "child.lean").write_text("theorem Demo.child (n : Nat) : n = n := by sorry")
    assert run(capsys, "add-card", "--name", "Demo.root", "--statement-file", "root.lean",
               "--nl", "r", "--root", "--approve", "--refs", "problems/demo/refs")[0] == 0
    assert run(capsys, "add-card", "--name", "Demo.child", "--statement-file", "child.lean", "--nl", "c")[0] == 0
    code, out = run(capsys, "refs", "Demo.child")
    assert "no reference material" in out              # not yet in the root's tree
    (project / "sk.lean").write_text("import Theorems.Thm_Demo_child\n\ntheorem solution (n : Nat) : n = n := Demo.child n\n")
    run(capsys, "verify", "Demo.root", "sk.lean")
    code, out = run(capsys, "refs", "Demo.child")
    assert "problems/demo/refs/  (attached to Demo.root)" in out and "ankeny1957.txt" in out
    assert "references: problems/demo/refs/ (for Demo.root)" in run(capsys, "show", "Demo.child")[1]
    assert run(capsys, "add-card", "--name", "Bad.x", "--statement", "theorem Bad.x : True := by sorry",
               "--nl", "x", "--refs", "no/such/dir")[0] == 1
    assert run(capsys, "set-refs", "Demo.root")[0] == 0   # clear
    assert "no reference material" in run(capsys, "refs", "Demo.child")[1]



def test_cli_check_logs_per_card_and_release_notes(project, capsys):
    (project / "c.lean").write_text("theorem Demo.c (n : Nat) : n = n := by sorry")
    run(capsys, "add-card", "--name", "Demo.c", "--statement-file", "c.lean", "--nl", "c", "--root", "--approve")
    draft = project / "Demo_c.lean"                       # drafts are named after the card's slug
    draft.write_text("theorem solution (n : Nat) : n = n := rfl -- FAKE: CE")
    cli.main(["--agent", "a1", "check", str(draft)])      # FakeRunner.run_file has no CE path; just logs
    from cardgraph.graph import Graph
    from cardgraph import db
    from cardgraph.lean_project import Config
    g = Graph(db.connect(Config.load().db_path))
    assert g.q1("SELECT COUNT(*) AS n FROM checks")["n"] == 1
    run(capsys, "--agent", "a1", "claim", "Demo.c")
    code, out = run(capsys, "--agent", "a1", "release", "Demo.c", "--tried", "induction", "--failed",
                    "base case", "--next", "strong induction")
    assert "recorded as a stall" in out
    assert "tried: induction | failed at: base case | next idea: strong induction" in run(capsys, "feed")[1]
    assert "difficulty: 0 failed verifications, 1 stalled sessions" in run(capsys, "show", "Demo.c")[1]
    run(capsys, "--agent", "a2", "guide", "Demo.c", "--text", "Don't use induction on n.")
    assert "Don't use induction on n." in run(capsys, "refs", "Demo.c")[1]



def test_cli_readback_with_fake_claude(project, capsys, monkeypatch):
    fake = project / "fake-claude"
    fake.write_text("#!/usr/bin/env bash\n"
                    "[[ \"$*\" == *'--tools '* && \"$PWD\" != *LeanProofs* ]] || { echo bad-invocation; exit 1; }\n"
                    "echo '{\"type\":\"result\",\"is_error\":false,\"result\":\"For every natural n, n = n.\",\"usage\":{}}'\n")
    fake.chmod(0o755)
    monkeypatch.setenv("CG_CLAUDE", str(fake))
    (project / "r.lean").write_text("theorem Demo.r (n : Nat) : n = n := by sorry")
    run(capsys, "add-card", "--name", "Demo.r", "--statement-file", "r.lean", "--nl", "reflexivity", "--root")
    code, out = run(capsys, "readback", "Demo.r")
    assert code == 0 and "For every natural n, n = n." in out and "./cg approve Demo.r" in out
    assert "awaiting approval" not in run(capsys, "approve", "Demo.r")[1]
