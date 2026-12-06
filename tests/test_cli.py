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
               "--nl", "Reflexivity.", "--root")[0] == 0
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
               "--nl", "r", "--root", "--refs", "problems/demo/refs")[0] == 0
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
