"""Unit tests for the card graph. Lean is replaced by FakeRunner, which reads
`-- FAKE: <directive>` comments in the files it is asked to build:

    CE           build fails with a compile error
    SORRYWARN    build succeeds with a "declaration uses 'sorry'" warning
    WA           the type check fails
    NOSOL        no top-level `solution`
    AXIOMS a,b   #print axioms reports exactly these
"""

from __future__ import annotations

import re
from pathlib import Path

import pytest

from cardgraph import db, text
from cardgraph.assemble import assemble
from cardgraph.graph import Graph, GraphError
from cardgraph.lean_project import Config, Mirror
from cardgraph.verify import PublishError, publish_card, publish_definition, verify_submission


class FakeRunner:
    def __init__(self, project: Path):
        self.project = project
        self.built: list[str] = []

    @staticmethod
    def directives(src: str) -> dict[str, str]:
        return {m.group(1): (m.group(2) or "").strip()
                for m in re.finditer(r"-- FAKE: (\w+)(.*)", src)}

    def build(self, module):
        self.built.append(module)
        src = (self.project / (module.replace(".", "/") + ".lean")).read_text()
        d = self.directives(src)
        if "CE" in d:
            return False, f"error: {module}.lean:3:2: unknown identifier 'foo'"
        if "SORRYWARN" in d:
            return True, f"warning: {module.replace('.', '/')}.lean:2:8: declaration uses `sorry`"
        return True, "Build completed successfully."

    def run_file(self, path):
        if "Probes/" in str(path):                       # triviality probe / witness
            src = (self.project / path).read_text()
            if "cg_triviality_probe" in src:
                return ("FAKE: TRIVIAL" in src), ""
            return ("FAKE: BADWITNESS" not in src), ("error: bad witness" if "FAKE: BADWITNESS" in src else "")
        if "Checks/" not in str(path):                  # a draft compiled by `cg check`
            d = self.directives(Path(path).read_text() if Path(path).is_absolute() else (self.project / path).read_text())
            return ("CE" not in d), ("error: unknown identifier 'foo'" if "CE" in d else "")
        chk = (self.project / path).read_text()
        sub = re.search(r"import (Solutions\.Sub_\d+)", chk).group(1)
        src = (self.project / (sub.replace(".", "/") + ".lean")).read_text()
        d = self.directives(src)
        if "NOSOL" in d:
            return False, "Chk.lean:5:0: error: CG_NO_SOLUTION: no top-level constant `solution`"
        if "WA" in d:
            return False, "Chk.lean:5:0: error: CG_TYPE_MISMATCH\n  solution : True\n  expected : False"
        if "RESTATE" in d:
            return False, "Chk.lean:6:0: error: CG_RESTATEMENT: `L.a` states exactly `R`"
        if "AXIOMS" in d:
            axioms = d["AXIOMS"]
        else:
            axioms = "propext" + (", sorryAx" if "import Theorems." in src else "")
        ax = f"'solution' depends on axioms: [{axioms}]" if axioms else \
            "'solution' does not depend on any axioms"
        return True, f"Chk.lean:5:0: info: CG_TYPE_EQ\nChk.lean:6:0: info: {ax}"

    def raw(self, *args):
        return True, ""


@pytest.fixture
def env(tmp_path):
    cfg = Config(root=tmp_path, mathlib_rev=None)
    cfg.save()
    mirror = Mirror(cfg)
    mirror.runner = FakeRunner(mirror.dir)
    mirror.scaffold()
    g = Graph(db.connect(cfg.db_path))
    return cfg, g, mirror


def card(g, mirror, name, *, stmt=None, preamble="import Mathlib.Data.Nat.Basic", root=False,
         agent="alice"):
    stmt = stmt or f"theorem {name} (n : Nat) : n + 0 = n := by sorry"
    publish_card(g, mirror, name=name, preamble=preamble, statement=stmt,
                 nl=f"Statement {name}.", source="test", agent=agent, is_root=root)


def submit(g, mirror, name, body="theorem solution (n : Nat) : n + 0 = n := rfl",
           imports=(), kind="prove", agent="bob"):
    src = "".join(f"import {m}\n" for m in imports) + "\n" + body + "\n"
    return verify_submission(g, mirror, card_name=name, source=src, agent=agent, kind=kind)


# ------------------------------------------------------------------- text
def test_strip_comments_keeps_lines_and_hides_tokens():
    src = 'import A\n-- sorry axiom\n/- nested /- sorry -/ still -/\ndef x := "-- not comment"\n'
    s = text.strip_comments(src)
    assert s.count("\n") == src.count("\n")
    assert "sorry" not in s and "axiom" not in s
    assert not text.has_sorry(src) and not text.banned_tokens(src)


def test_parse_header_and_wrap():
    src = "-- hdr\nimport A.B\nimport C\n\nopen X\ntheorem solution : True := trivial\n"
    h = text.parse_header(src)
    assert h.imports == ["A.B", "C"] and h.end_line == 3
    wrapped = text.wrap_in_namespace(src, "CGSol.S_x")
    assert wrapped.index("import C") < wrapped.index("namespace CGSol.S_x") < wrapped.index("open X")
    assert wrapped.rstrip().endswith("end CGSol.S_x")


@pytest.mark.parametrize("stmt,ok", [
    ("theorem foo.bar (n : Nat) : n = n := by sorry", True),
    ("theorem foo.bar (n : Nat) : n = n := by\n  sorry", True),
    ("theorem foo.barx : True := by sorry", False),          # wrong name
    ("theorem foo.bar : True := trivial", False),            # no sorry
    ("theorem foo.bar : True := by sorry\ndef y := 1", False),
    ("theorem foo.bar (h : sorry) : True := by sorry", False),
])
def test_validate_statement(stmt, ok):
    assert (text.validate_statement("foo.bar", stmt) is None) == ok


def test_validate_name_reserved():
    assert text.validate_name("solution")
    assert text.validate_name("CGSol.x")
    assert text.validate_name("1bad")
    assert text.validate_name("Good.name_1'") is None


# --------------------------------------------------------------- publish
def test_publish_card_and_reject_duplicates(env):
    cfg, g, mirror = env
    card(g, mirror, "T.a")
    assert (mirror.dir / "Theorems" / "Thm_T_a.lean").exists()
    with pytest.raises(PublishError, match="collides"):
        card(g, mirror, "T.a")
    with pytest.raises(PublishError, match="collides"):  # slug collision T_a vs T.a
        card(g, mirror, "T_a")


def test_publish_card_rejections(env):
    cfg, g, mirror = env
    with pytest.raises(PublishError, match="may not declare"):
        card(g, mirror, "T.b", preamble="import Mathlib\ndef helper := 1")
    with pytest.raises(PublishError, match="unknown import"):
        card(g, mirror, "T.b", preamble="import Definitions.Def_nope")
    with pytest.raises(PublishError, match="not allowed"):
        card(g, mirror, "T.b", preamble="import Lean.Elab")
    with pytest.raises(PublishError, match="failed to elaborate"):
        card(g, mirror, "T.b", stmt="theorem T.b : True := by sorry -- FAKE: CE")
    assert not (mirror.dir / "Theorems" / "Thm_T_b.lean").exists()
    assert g.q1("SELECT COUNT(*) AS n FROM cards")["n"] == 0


def test_publish_definition(env):
    cfg, g, mirror = env
    code = "import Mathlib.Data.Nat.Basic\n\ndef MyDefs.double (n : Nat) : Nat := 2 * n\n"
    publish_definition(g, mirror, name="MyDefs.double", code=code, nl="Doubling.", agent="a")
    card(g, mirror, "T.d", preamble="import Definitions.Def_MyDefs_double",
         stmt="theorem T.d (n : Nat) : MyDefs.double n = 2 * n := by sorry")
    with pytest.raises(PublishError, match="sorry"):
        publish_definition(g, mirror, name="X.y", code="def X.y : Nat := sorry", nl="x", agent="a")
    with pytest.raises(PublishError, match="banned"):
        publish_definition(g, mirror, name="X.z", code="axiom X.z : False", nl="x", agent="a")


# ---------------------------------------------------------------- verify
def test_direct_proof_accepted(env):
    cfg, g, mirror = env
    card(g, mirror, "T.a", root=True)
    v = submit(g, mirror, "T.a")
    assert v.status == "ACCEPTED" and v.newly_proved == ["T.a"]
    assert g.card("T.a")["status"] == "Proved"
    # submission files are cleaned out of the mirror
    assert not list((mirror.dir / "Solutions").glob("Sub_*"))
    assert not list((mirror.dir / "Checks").glob("Chk_*"))


@pytest.mark.parametrize("body,status", [
    ("theorem solution (n : Nat) : n + 0 = n := by sorry", "SORRY"),
    ("theorem solution (n : Nat) : n + 0 = n := by native_decide", "FAILED"),
    ("set_option debug.skipKernelTC true\ntheorem solution : True := trivial", "FAILED"),
    ("theorem solution : True := trivial -- FAKE: CE", "CE"),
    ("theorem solution : True := trivial -- FAKE: SORRYWARN", "SORRY"),
    ("theorem solution : True := trivial -- FAKE: WA", "WA"),
    ("namespace X\ntheorem solution : True := trivial\nend X -- FAKE: NOSOL", "FAILED"),
    ("theorem solution : True := trivial -- FAKE: AXIOMS propext, myAxiom", "FAILED"),
    ("theorem solution : True := trivial -- FAKE: AXIOMS sorryAx", "SORRY"),
    ("theorem solution : True := trivial -- FAKE: AXIOMS", "ACCEPTED"),
])
def test_verdicts(env, body, status):
    cfg, g, mirror = env
    card(g, mirror, "T.a")
    v = submit(g, mirror, "T.a", body=body)
    assert v.status == status, v.message
    assert g.card("T.a")["status"] == ("Proved" if status == "ACCEPTED" else "Open")


def test_import_rules(env):
    cfg, g, mirror = env
    card(g, mirror, "T.a")
    assert submit(g, mirror, "T.a", imports=["Theorems.Thm_T_a"]).status == "FAILED"
    assert "unknown import" in submit(g, mirror, "T.a", imports=["Theorems.Thm_nope"]).message
    assert submit(g, mirror, "T.a", imports=["Lean"]).status == "FAILED"
    assert submit(g, mirror, "T.a", imports=["Mathlib.Tactic"]).status == "ACCEPTED"


def test_sketch_and_propagation(env):
    cfg, g, mirror = env
    card(g, mirror, "R", root=True)
    card(g, mirror, "L.a")
    card(g, mirror, "L.b")
    v = submit(g, mirror, "R", imports=["Theorems.Thm_L_a", "Theorems.Thm_L_b"])
    assert v.status == "SKETCH_ACCEPTED"
    assert {i["card"]["name"] for i in g.frontier()} == {"L.a", "L.b"}
    assert submit(g, mirror, "L.a").newly_proved == ["L.a"]
    assert g.card("R")["status"] == "Open"
    v = submit(g, mirror, "L.b")
    assert v.newly_proved == ["L.b", "R"]
    assert g.frontier() == []


def test_deep_propagation_and_reuse(env):
    cfg, g, mirror = env
    for n in ("R", "M", "L"):
        card(g, mirror, n, root=(n == "R"))
    submit(g, mirror, "R", imports=["Theorems.Thm_M"])
    submit(g, mirror, "M", imports=["Theorems.Thm_L"])
    v = submit(g, mirror, "L")
    assert v.newly_proved == ["L", "M", "R"]
    # a sketch whose children are already proved is ACCEPTED outright
    card(g, mirror, "S")
    assert submit(g, mirror, "S", imports=["Theorems.Thm_L"]).status == "ACCEPTED"


def test_cycle_rejected(env):
    cfg, g, mirror = env
    card(g, mirror, "A"); card(g, mirror, "B"); card(g, mirror, "C")
    assert submit(g, mirror, "A", imports=["Theorems.Thm_B"]).status == "SKETCH_ACCEPTED"
    assert submit(g, mirror, "B", imports=["Theorems.Thm_C"]).status == "SKETCH_ACCEPTED"
    v = submit(g, mirror, "C", imports=["Theorems.Thm_A"])
    assert v.status == "FAILED" and "cycle" in v.message


def test_disproof_kills_sketch(env):
    cfg, g, mirror = env
    card(g, mirror, "R", root=True); card(g, mirror, "Bad"); card(g, mirror, "Good")
    submit(g, mirror, "R", imports=["Theorems.Thm_Bad"])
    assert submit(g, mirror, "Bad", kind="disprove",
                  body="theorem solution : ¬ (∀ n : Nat, n + 0 = n) := sorry_free").status == "ACCEPTED"
    assert g.card("Bad")["status"] == "Disproved"
    # R's only sketch is dead, so R itself is back on the frontier
    assert [i["card"]["name"] for i in g.frontier()] == ["R"]
    assert "Disproved" in submit(g, mirror, "R", imports=["Theorems.Thm_Bad"]).message
    # a disproof may not rest on an unproved card
    v = submit(g, mirror, "Good", kind="disprove", imports=["Theorems.Thm_R"])
    assert v.status == "FAILED" and "only Proved cards" in v.message


def test_disproof_may_import_proved_cards(env):
    cfg, g, mirror = env
    card(g, mirror, "Conj", root=True); card(g, mirror, "Lem"); card(g, mirror, "Open1")
    # an open lemma can't carry a disproof, even though its sorry'd statement type-checks
    v = submit(g, mirror, "Conj", kind="disprove", imports=["Theorems.Thm_Open1"],
               body="theorem solution : ¬ (∀ n : Nat, n + 0 = n) := sorry_free")
    assert v.status == "FAILED" and "Open1" in v.message and g.card("Conj")["status"] == "Open"
    submit(g, mirror, "Lem")
    assert g.card("Lem")["status"] == "Proved"
    v = submit(g, mirror, "Conj", kind="disprove", imports=["Theorems.Thm_Lem"],
               body="theorem solution : ¬ (∀ n : Nat, n + 0 = n) := sorry_free")
    assert v.status == "ACCEPTED" and "Lem" in v.message and g.card("Conj")["status"] == "Disproved"


def test_conflict_detected(env):
    cfg, g, mirror = env
    card(g, mirror, "X")
    submit(g, mirror, "X")
    submit(g, mirror, "X", kind="disprove")
    assert g.card("X")["status"] == "Conflict"
    assert any("CONFLICT" in p["body"] for p in g.feed())


def test_deprecated_cannot_be_imported(env):
    cfg, g, mirror = env
    card(g, mirror, "R"); card(g, mirror, "Old")
    g.deprecate("Old", "unfaithful to source")
    assert "deprecated" in submit(g, mirror, "R", imports=["Theorems.Thm_Old"]).message
    assert submit(g, mirror, "Old").status == "FAILED"


def test_claims_and_reviews_shape_frontier(env):
    cfg, g, mirror = env
    card(g, mirror, "R", root=True)
    card(g, mirror, "L.a"); card(g, mirror, "L.b"); card(g, mirror, "L.c")
    submit(g, mirror, "R", imports=["Theorems.Thm_L_a", "Theorems.Thm_L_b", "Theorems.Thm_L_c"])
    g.claim("L.a", "carol", ttl=600)
    with pytest.raises(GraphError, match="claimed by carol"):
        g.claim("L.a", "dave", ttl=600)
    g.review("L.b", "dave", "flag", "false for n = 0")
    with pytest.raises(GraphError, match="self-review"):
        g.review("L.c", "alice", "ok", "")
    g.review("L.c", "dave", "ok", "checked")
    names = [i["card"]["name"] for i in g.frontier()]
    assert names == ["L.c"]
    assert {i["card"]["name"] for i in g.frontier(include_flagged=True, include_claimed=True)} == \
        {"L.a", "L.b", "L.c"}
    # a later ok from the same reviewer overrides their flag
    g.review("L.b", "dave", "ok", "misread; it is fine")
    assert "L.b" in [i["card"]["name"] for i in g.frontier()]
    # an accepted proof releases the claim
    submit(g, mirror, "L.a", agent="carol")
    assert g.q1("SELECT COUNT(*) AS n FROM claims")["n"] == 0


def test_search(env):
    cfg, g, mirror = env
    card(g, mirror, "Frey.semistable")
    card(g, mirror, "Other.thing")
    cards, _ = g.search("frey")
    assert [c["name"] for c in cards] == ["Frey.semistable"]


# -------------------------------------------------------------- assemble
def test_assemble_layout(env, tmp_path):
    cfg, g, mirror = env
    publish_definition(g, mirror, name="D.f", code="def D.f (n : Nat) : Nat := n\n",
                       nl="Identity.", agent="a")
    card(g, mirror, "R", root=True, preamble="import Definitions.Def_D_f")
    card(g, mirror, "L.a"); card(g, mirror, "Unused")
    submit(g, mirror, "R", imports=["Theorems.Thm_L_a"],
           body="open Foo in\ntheorem solution (n : Nat) : n + 0 = n := L.a n")
    submit(g, mirror, "L.a")
    out = tmp_path / "assembled"
    m = assemble(g, cfg, "R", out)
    assert set(m["cards"]) == {"R", "L.a"}
    thm = (out / "Theorems" / "Thm_R.lean").read_text()
    lines = thm.splitlines()
    assert lines[:3] == ["import Definitions.Def_D_f", "import CG.Util", "import Solutions.S_R"]
    assert "cg_exact_reverting @_root_.CGSol.S_R.solution" in thm
    assert "sorry" not in thm
    sol = (out / "Solutions" / "S_R.lean").read_text()
    # only `solution` is renamed; the rest of the verified file is untouched (no namespace wrap)
    assert sol.startswith("import Theorems.Thm_L_a") and "theorem CGSol.S_R.solution" in sol
    assert "namespace CGSol" not in sol and "open Foo in" in sol
    assert "#cg_assert_axioms R" in (out / "FinalCheck.lean").read_text()
    assert "default_target" in (out / "lakefile.lean").read_text()
    assert not (out / "Theorems" / "Thm_Unused.lean").exists()


def test_assemble_requires_proved(env, tmp_path):
    cfg, g, mirror = env
    card(g, mirror, "R")
    with pytest.raises(GraphError, match="not Proved"):
        assemble(g, cfg, "R", tmp_path / "x")


def test_release_all_and_stale_pending(env):
    cfg, g, mirror = env
    card(g, mirror, "A", root=True); card(g, mirror, "B", root=True)
    g.claim("A", "x", 600); g.claim("B", "x", 600); g.claim("A", "y", 600, force=True)
    assert g.release_all("x") == 1           # A was taken over by y
    assert g.q1("SELECT agent FROM claims")["agent"] == "y"
    # a verifier that died leaves a PENDING row and files in the mirror
    sid = g.new_submission(g.card("A")["id"], "x", "prove", "src", "")
    g.conn.execute("UPDATE submissions SET created_at=created_at-100000 WHERE id=?", (sid,))
    (mirror.dir / "Solutions" / f"Sub_{sid}.lean").write_text("junk")
    assert submit(g, mirror, "B").status == "ACCEPTED"
    row = g.q1("SELECT status, message FROM submissions WHERE id=?", sid)
    assert row["status"] == "ERROR" and "abandoned" in row["message"]
    assert not (mirror.dir / "Solutions" / f"Sub_{sid}.lean").exists()


def test_dashboard_state(env):
    from cardgraph.dashboard import card_detail, state
    cfg, g, mirror = env
    card(g, mirror, "R", root=True); card(g, mirror, "L.a"); card(g, mirror, "L.b")
    submit(g, mirror, "R", imports=["Theorems.Thm_L_a", "Theorems.Thm_L_b"])
    submit(g, mirror, "L.a")
    g.claim("L.b", "carol", 600)
    (cfg.state / "logs").mkdir(parents=True)
    (cfg.state / "logs" / "agent-1.log").write_text(
        "[2026-12-07T04:00:00+09:00] session start\n[2026-12-07T04:01:00+09:00] session end (exit 1, 3s)\n"
        "[2026-12-07T04:01:01+09:00] pausing 99999999s: usage limit; sleeping until Mon 00:00 + margin\n")
    s = state(cfg)
    root = s["roots"][0]
    assert root["name"] == "R" and root["counts"]["total"] == 3 and root["counts"]["Proved"] == 1
    kids = root["tree"]["sketches"][0]["children"]
    assert [k["name"] for k in kids] == ["L.a", "L.b"]
    assert kids[1]["claim"]["agent"] == "carol" and root["counts"]["claimed"] == 1
    assert s["agents"][0]["state"] == "paused"
    d = card_detail(cfg, "L.a")
    assert d["parents"] == ["R"] and d["submissions"][0]["status"] == "ACCEPTED"
    assert card_detail(cfg, "nope") is None


def test_refs_inherited_down_the_tree(env):
    cfg, g, mirror = env
    card(g, mirror, "R", root=True); card(g, mirror, "M"); card(g, mirror, "L"); card(g, mirror, "X")
    g.set_refs("R", "problems/r/refs")
    g.set_refs("M", "problems/r/refs/ch2")
    submit(g, mirror, "R", imports=["Theorems.Thm_M"])
    submit(g, mirror, "M", imports=["Theorems.Thm_L"])
    # nearest first: the card's own refs, then its ancestors'
    assert g.refs_for("L") == [("M", "problems/r/refs/ch2"), ("R", "problems/r/refs")]
    assert g.refs_for("M") == [("M", "problems/r/refs/ch2"), ("R", "problems/r/refs")]
    assert g.refs_for("X") == []          # not connected to R's tree


def test_migration_adds_refs_column(tmp_path):
    import sqlite3
    old = tmp_path / "old.db"
    c = sqlite3.connect(old)
    c.executescript("CREATE TABLE cards (id INTEGER PRIMARY KEY, name TEXT UNIQUE NOT NULL,"
                    " slug TEXT UNIQUE NOT NULL, preamble TEXT NOT NULL, statement TEXT NOT NULL,"
                    " nl TEXT NOT NULL, source TEXT NOT NULL DEFAULT '', status TEXT NOT NULL DEFAULT 'Open',"
                    " is_root INTEGER NOT NULL DEFAULT 0, priority INTEGER NOT NULL DEFAULT 0,"
                    " created_by TEXT NOT NULL, created_at REAL NOT NULL, proved_at REAL,"
                    " deprecated_at REAL, deprecated_reason TEXT, replaced_by INTEGER);"
                    "INSERT INTO cards(name, slug, preamble, statement, nl, created_by, created_at)"
                    " VALUES ('A','A','','theorem A : True := by sorry','a','h',0);")
    c.commit(); c.close()
    conn = db.connect(old)
    db.connect(old)  # idempotent
    assert conn.execute("SELECT refs FROM cards WHERE name='A'").fetchone()["refs"] == ""


@pytest.mark.parametrize("warning", ["declaration uses 'sorry'", "declaration uses `sorry`"])
def test_sorry_warning_both_quote_styles(warning):
    from cardgraph.verify import _sorry_warning
    assert _sorry_warning(f"warning: Foo.lean:3:8: {warning}")
    assert not _sorry_warning("Build completed successfully.")
    # only the submission's own file counts; replayed warnings from imported cards don't
    out = (f"⚠ [1/2] Replayed Theorems.Thm_A\nwarning: Theorems/Thm_A.lean:3:8: {warning}\n"
           "✔ [2/2] Built Solutions.Sub_7 (1.2s)")
    assert _sorry_warning(out) and not _sorry_warning(out, "Solutions/Sub_7.lean")
    assert _sorry_warning(out + f"\nwarning: Solutions/Sub_7.lean:2:8: {warning}", "Solutions/Sub_7.lean")


def test_already_proved_refused_without_record(env):
    cfg, g, mirror = env
    card(g, mirror, "T.a")
    assert submit(g, mirror, "T.a").status == "ACCEPTED"
    n = g.q1("SELECT COUNT(*) AS n FROM submissions")["n"]
    v = submit(g, mirror, "T.a", agent="carol")
    assert v.status == "FAILED" and "already Proved" in v.message and v.submission_id is None
    assert g.q1("SELECT COUNT(*) AS n FROM submissions")["n"] == n          # nothing recorded
    v = verify_submission(g, mirror, card_name="T.a", agent="carol", allow_proved=True,
                          source="theorem solution (n : Nat) : n + 0 = n := rfl\n")
    assert v.status == "ACCEPTED"
    # disproofs are still checked: they are how a Conflict gets exposed
    assert submit(g, mirror, "T.a", kind="disprove").status == "ACCEPTED"
    assert g.card("T.a")["status"] == "Conflict"


def test_already_proved_rechecked_under_lock(env, monkeypatch):
    """Two agents submit the same card; the second waits for the lock while the first
    proves it, and must then be refused rather than accepted again."""
    cfg, g, mirror = env
    card(g, mirror, "T.a")
    real_lock = mirror.lock

    def lock_after_other_agent_proved():
        g.conn.execute("UPDATE cards SET status='Proved' WHERE name='T.a'")   # the other agent won
        return real_lock()
    monkeypatch.setattr(mirror, "lock", lock_after_other_agent_proved)
    v = submit(g, mirror, "T.a", agent="carol")
    assert v.status == "FAILED" and "already Proved" in v.message


def test_author_credit(env):
    from cardgraph.dashboard import card_detail, state
    cfg, g, mirror = env
    card(g, mirror, "T.a", root=True)
    v = verify_submission(g, mirror, card_name="T.a", agent="agent-1", author="agent-2",
                          source="theorem solution (n : Nat) : n + 0 = n := rfl\n")
    assert v.status == "ACCEPTED"
    row = g.q1("SELECT agent, author FROM submissions WHERE id=?", v.submission_id)
    assert (row["agent"], row["author"]) == ("agent-1", "agent-2")
    # author equal to the submitter is stored as NULL (self-authored)
    card(g, mirror, "T.b")
    v = verify_submission(g, mirror, card_name="T.b", agent="agent-1", author="agent-1",
                          source="theorem solution (n : Nat) : n + 0 = n := rfl\n")
    assert g.q1("SELECT author FROM submissions WHERE id=?", v.submission_id)["author"] is None
    (cfg.state / "logs").mkdir(parents=True)
    for a in ("agent-1", "agent-2"):
        (cfg.state / "logs" / f"{a}.log").write_text("")
    agents = {a["name"]: a for a in state(cfg)["agents"]}
    assert agents["agent-2"]["accepted"] == 1 and agents["agent-1"]["accepted"] == 1
    assert card_detail(cfg, "T.a")["submissions"][0]["author"] == "agent-2"



def test_ladder_stages_open_in_order_with_history(env):
    from cardgraph import ladder
    cfg, g, mirror = env
    card(g, mirror, "Stage1", root=True)
    publish_card(g, mirror, name="Stage2", preamble="", statement="theorem Stage2 (n : Nat) : n + 0 = n := by sorry",
                 nl="Stage 2.", source="", agent="human", after_root="Stage1")
    assert g.root_state(g.card("Stage2")) == "locked until Stage1 is proved"
    assert [i["card"]["name"] for i in g.frontier()] == ["Stage1"]
    v = submit(g, mirror, "Stage1")
    assert v.status == "ACCEPTED"
    files = ladder.write_history(g, cfg, "Stage1")
    assert len(files) == 1 and files[0].name == "history_Stage1.md"
    assert "theorem solution" in files[0].read_text()
    refs = g.refs_for("Stage2")
    assert refs and refs[0][0] == "Stage2"
    assert [i["card"]["name"] for i in g.frontier()] == ["Stage2"]   # stage 2 is open now


def test_roots_need_approval(env):
    cfg, g, mirror = env
    publish_card(g, mirror, name="R", preamble="", statement="theorem R (n : Nat) : n + 0 = n := by sorry",
                 nl="r", source="", agent="human", is_root=True, approved=False)
    assert g.frontier() == [] and g.root_state(g.card("R")) == "awaiting approval"
    g.approve("R")
    assert [i["card"]["name"] for i in g.frontier()] == ["R"]


def test_milestones_on_frontier_and_required_in_proof(env):
    cfg, g, mirror = env
    card(g, mirror, "R", root=True)
    publish_card(g, mirror, name="M1", preamble="", statement="theorem M1 (n : Nat) : n + 0 = n := by sorry",
                 nl="m1", source="", agent="human", milestone_of="R")
    # the milestone is workable before any sketch exists, alongside the root itself
    assert {i["card"]["name"] for i in g.frontier()} == {"R", "M1"}
    v = submit(g, mirror, "R")                       # direct proof ignoring the milestone
    assert v.status == "FAILED" and "milestones (M1)" in v.message
    assert submit(g, mirror, "R", imports=["Theorems.Thm_M1"]).status == "SKETCH_ACCEPTED"
    v = verify_submission(g, mirror, card_name="R", agent="human", skip_milestones=True, allow_proved=True,
                          source="theorem solution (n : Nat) : n + 0 = n := rfl\n")
    assert v.status == "ACCEPTED"


def test_unneeded_cards_cannot_be_claimed(env):
    """R8: once a root is proved another way, its pending sketch children are dead weight."""
    cfg, g, mirror = env
    card(g, mirror, "R", root=True); card(g, mirror, "L.a")
    assert submit(g, mirror, "R", imports=["Theorems.Thm_L_a"]).status == "SKETCH_ACCEPTED"
    assert g.card("L.a")["id"] in g.needed_ids()
    g.claim("L.a", "a1", 600); g.release("L.a", "a1")
    assert submit(g, mirror, "R").status == "ACCEPTED"          # R proved directly after all
    assert g.card("L.a")["id"] not in g.needed_ids()
    with pytest.raises(GraphError, match="not needed by any open root"):
        g.claim("L.a", "a2", 600)
    g.claim("L.a", "human", 600, force=True)                    # humans can still force it


def test_solution_module_keeps_verified_text():
    """Assembly must not change how a proof's own namespace/open lines resolve: wrapping a
    file in `namespace CGSol.S_x` made `open MSTUB` inside it open `CGSol.S_x.MSTUB`."""
    from cardgraph.assemble import solution_module
    src = "import Mathlib\nnamespace MSTUB.Aux\nopen MSTUB\ntheorem helper : True := trivial\nend MSTUB.Aux\n\ntheorem solution : True := trivial\n"
    out = solution_module(src, "X")
    assert out == src.replace("theorem solution", "theorem CGSol.S_X.solution")
    assert "namespace CGSol.S_X" in solution_module(src, "X", wrap=True)      # clash fallback


def test_import_clash_detected_for_namespace_wrap():
    from cardgraph.assemble import IMPORT_CLASH_RE
    out = ("error: Solutions/S_SUN_bridge_K3.lean:1:0: import Solutions.S_SUN_mhs_M4 failed, environment "
           "already contains 'SUNb2.mhs_I.match_1_1' from Solutions.S_SUN_mhs_M3")
    assert IMPORT_CLASH_RE.findall(out) == [("SUN_mhs_M4", "SUN_mhs_M3")]


def test_dashboard_serves_several_projects(env, tmp_path):
    """One dashboard serves every project under a scan dir; ?project= picks one; live runs sort first."""
    import json as _json
    import os
    import shutil
    import threading
    import urllib.error
    import urllib.request
    from http.server import ThreadingHTTPServer
    from cardgraph.dashboard import Projects, make_handler
    cfg, g, mirror = env
    card(g, mirror, "R", root=True)
    runs = tmp_path / "runs"
    runs.mkdir()
    for name, ended in (("old", 1.0), ("live", None)):
        d = runs / name
        shutil.copytree(cfg.root / ".cg", d / ".cg", ignore=shutil.ignore_patterns("mirror"))
        shutil.copy(cfg.root / "cg.json", d / "cg.json")
        (d / ".cg" / "run.json").write_text(_json.dumps(
            {"run": name, "started": 2.0 if name == "live" else 1.0, "deadline": 9e9, "ended": ended,
             "agents": 1}))
        if name == "live":   # this process stands in for a live agent loop
            (d / ".cg" / "swarm.pids").write_text(str(os.getpid()))
    (runs / "not-a-project").mkdir()
    srv = ThreadingHTTPServer(("127.0.0.1", 0), make_handler(Projects([], [runs])))
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    base = f"http://127.0.0.1:{srv.server_address[1]}"
    try:
        s = _json.load(urllib.request.urlopen(f"{base}/api/state"))
        assert [p["id"] for p in s["projects"]] == ["live", "old"]
        assert s["project"] == "live" and s["projects"][0]["live"] and not s["projects"][1]["live"]
        assert s["projects"][0]["roots"] == [{"name": "R", "status": "Open"}]
        s = _json.load(urllib.request.urlopen(f"{base}/api/state?project=old"))
        assert s["project"] == "old" and s["roots"][0]["name"] == "R"
        assert all(a["state"] in ("stopped", "done") for a in s["agents"])
        d = _json.load(urllib.request.urlopen(f"{base}/api/card?project=old&name=R"))
        assert d["name"] == "R"
        with pytest.raises(urllib.error.HTTPError) as e:
            urllib.request.urlopen(f"{base}/api/state?project=nope")
        assert e.value.code == 404
        # a project added while serving shows up without a restart
        shutil.copytree(runs / "old", runs / "new")
        s = _json.load(urllib.request.urlopen(f"{base}/api/state"))
        assert "new" in [p["id"] for p in s["projects"]]
    finally:
        srv.shutdown()
