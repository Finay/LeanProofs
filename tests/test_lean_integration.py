"""Real-Lean integration test: core Lean only (no Mathlib), so it runs in a
minute once elan is installed. Skipped when `lake` is unavailable."""

from __future__ import annotations

import shutil
from pathlib import Path

import pytest

from cardgraph import db
from cardgraph.assemble import assemble, build_assembled
from cardgraph.graph import Graph
from cardgraph.lean_project import Config, Mirror
from cardgraph.verify import publish_card, publish_definition, verify_submission

HAVE_LAKE = shutil.which("lake") or (Path.home() / ".elan" / "bin" / "lake").exists()
pytestmark = pytest.mark.skipif(not HAVE_LAKE, reason="lake not installed")


@pytest.fixture(scope="module")
def env(tmp_path_factory):
    root = tmp_path_factory.mktemp("cg")
    cfg = Config(root=root, mathlib_rev=None, timeout_s=600)
    cfg.save()
    mirror = Mirror(cfg)
    assert mirror.setup(log=lambda *_: None), "mirror setup failed"
    return cfg, Graph(db.connect(cfg.db_path)), mirror


def pub(g, mirror, name, stmt, preamble=""):
    publish_card(g, mirror, name=name, preamble=preamble, statement=stmt, nl=name,
                 source="test", agent="alice", is_root=(name == "Demo.root"), trivial_ok=True)


def sub(g, mirror, name, src, kind="prove"):
    return verify_submission(g, mirror, card_name=name, source=src, agent="bob", kind=kind)


def test_full_pipeline(env, tmp_path):
    cfg, g, mirror = env
    publish_definition(g, mirror, name="Demo.double", agent="alice", nl="n ↦ 2n",
                       code="def Demo.double (n : Nat) : Nat := n + n\n")
    pub(g, mirror, "Demo.root",
        "theorem Demo.root (n : Nat) : Demo.double n = 2 * n := by sorry",
        preamble="import Definitions.Def_Demo_double")
    pub(g, mirror, "Demo.two_mul", "theorem Demo.two_mul (n : Nat) : 2 * n = n + n := by sorry")
    pub(g, mirror, "Demo.false_lemma", "theorem Demo.false_lemma (n : Nat) : n + 1 = n := by sorry")

    # wrong type -> WA; sorry -> SORRY; compile error -> CE; own target -> FAILED
    assert sub(g, mirror, "Demo.two_mul", "theorem solution (n : Nat) : n = n := rfl").status == "WA"
    assert sub(g, mirror, "Demo.two_mul",
               "theorem solution (n : Nat) : 2 * n = n + n := by sorry").status == "SORRY"
    assert sub(g, mirror, "Demo.two_mul",
               "theorem solution (n : Nat) : 2 * n = n + n := by exact nope").status == "CE"
    assert sub(g, mirror, "Demo.two_mul", "namespace X\ntheorem solution (n : Nat) : "
               "2 * n = n + n := by omega\nend X").status == "FAILED"

    # sketch: root reduces to two_mul (Open)
    sketch = ("import Definitions.Def_Demo_double\nimport Theorems.Thm_Demo_two_mul\n\n"
              "theorem solution (n : Nat) : Demo.double n = 2 * n := by\n"
              "  rw [Demo.two_mul n]; rfl\n")
    v = sub(g, mirror, "Demo.root", sketch)
    assert v.status == "SKETCH_ACCEPTED", v.message

    # disproof of a false card
    v = sub(g, mirror, "Demo.false_lemma",
            "theorem solution : ¬ (∀ n : Nat, n + 1 = n) := fun h => by have := h 0; omega",
            kind="disprove")
    assert v.status == "ACCEPTED", v.message

    v = sub(g, mirror, "Demo.two_mul", "theorem solution (n : Nat) : 2 * n = n + n := by omega")
    assert v.status == "ACCEPTED", v.message
    assert v.newly_proved == ["Demo.two_mul", "Demo.root"]

    out = tmp_path / "assembled"
    assemble(g, cfg, "Demo.root", out)
    assert build_assembled(cfg, out, log=print)


def test_assembled_build_catches_extra_axiom(env, tmp_path):
    """The final gate must fail if the assembled tree uses a non-standard axiom,
    even though the per-card verifier never saw it (simulated by editing a file)."""
    cfg, g, mirror = env
    out = tmp_path / "assembled"
    assemble(g, cfg, "Demo.root", out)
    s = out / "Solutions" / "S_Demo_two_mul.lean"
    s.write_text(s.read_text().replace(
        "theorem solution", "axiom cheat : ∀ n : Nat, 2 * n = n + n\ntheorem solution")
        .replace("by omega", "cheat n"))
    assert not build_assembled(cfg, out, log=print)


def test_sorry_via_warning_path_on_real_lean(env, tmp_path):
    """Lean 4.33's sorry warning (with backticks) is recognised by check_draft."""
    cfg, g, mirror = env
    from cardgraph.verify import check_draft
    f = tmp_path / "d.lean"
    f.write_text("theorem x : 1 = 2 := by sorry\n")
    ok, out = check_draft(mirror, str(f))
    assert not ok, out



def test_gates_on_real_lean(env):
    """R4 triviality probe and R3 restatement gate, with the real Lean toolchain."""
    from cardgraph.verify import PublishError
    cfg, g, mirror = env
    with pytest.raises(PublishError, match="carries no content"):
        publish_card(g, mirror, name="Gate.triv", preamble="", statement=
                     "theorem Gate.triv (n : Nat) : n + 0 = n := by sorry", nl="t", source="", agent="a")
    # not closed by the tactic battery (needs an induction), so it is accepted
    publish_card(g, mirror, name="Gate.parent", preamble="", statement=
                 "theorem Gate.parent (l : List Nat) : (l ++ []).reverse.reverse = l := by sorry",
                 nl="p", source="", agent="a", trivial_ok=True)
    publish_card(g, mirror, name="Gate.copy", preamble="", statement=
                 "theorem Gate.copy (l : List Nat) : (l ++ []).reverse.reverse = l := by sorry",
                 nl="c", source="", agent="a", trivial_ok=True)
    v = sub(g, mirror, "Gate.parent", "import Theorems.Thm_Gate_copy\n\n"
            "theorem solution (l : List Nat) : (l ++ []).reverse.reverse = l := Gate.copy l\n")
    assert v.status == "FAILED" and "restates" in v.message, v.message


def test_assembled_disproof(env, tmp_path):
    """A Disproved root assembles from its disproof and the proved cards it imports. The gate
    checks the disproof negates the published statement and uses only the standard axioms."""
    cfg, g, mirror = env
    pub(g, mirror, "Demo.succ_ne", "theorem Demo.succ_ne (n : Nat) : n + 1 ≠ n := by sorry")
    pub(g, mirror, "Demo.false_all", "theorem Demo.false_all : ∀ n : Nat, n + 1 = n := by sorry")
    assert sub(g, mirror, "Demo.succ_ne", "theorem solution (n : Nat) : n + 1 ≠ n := by omega").status == "ACCEPTED"
    v = sub(g, mirror, "Demo.false_all",
            "import Theorems.Thm_Demo_succ_ne\n\n"
            "theorem solution : ¬ (∀ n : Nat, n + 1 = n) := fun h => Demo.succ_ne 0 (h 0)", kind="disprove")
    assert v.status == "ACCEPTED", v.message
    out = tmp_path / "assembled_disproof"
    m = assemble(g, cfg, "Demo.false_all", out)
    assert set(m["cards"]) == {"Demo.false_all", "Demo.succ_ne"} and m["disproof"]
    assert not (out / "Theorems" / "Thm_Demo_false_all.lean").exists()
    assert build_assembled(cfg, out, log=print)

    # an extra axiom in the disproof fails the gate
    s = out / "Solutions" / "S_Demo_false_all.lean"
    good = s.read_text()
    s.write_text(good.replace("theorem CGSol", "axiom cheat : False\ntheorem CGSol")
                 .replace("fun h => Demo.succ_ne 0 (h 0)", "cheat.elim"))
    assert not build_assembled(cfg, out, log=print)
    # so does a disproof of a different statement
    s.write_text(good.replace("n + 1 = n", "n + 2 = n").replace("Demo.succ_ne 0 (h 0)", "by have := h 0; omega"))
    assert not build_assembled(cfg, out, log=print)
