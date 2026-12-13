"""Publishing and verification: the only code paths that mark anything true.

Verdicts (as on Prove2Me):
  ACCEPTED         proof type-checks against the card and every imported card is Proved
  SKETCH_ACCEPTED  proof type-checks but imports Open cards; they become its children
  CE               compile error
  WA               compiles, but `solution` does not have the card's type
  SORRY            sorry/admit in the submission itself
  FAILED           rule violation: banned token, bad/unknown import, own target, cycle
  ERROR            infrastructure problem (timeout, crash)
"""

from __future__ import annotations

import re
import traceback
from dataclasses import dataclass, field

from . import text
from .graph import Graph, GraphError
from .lean_project import Mirror

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# Lean has printed this warning with 'sorry' (older) and `sorry` (4.33); match both.
SORRY_WARNING_RE = re.compile(r"declaration uses ['`]sorry['`]")


def _sorry_warning(out: str, file: str | None = None) -> bool:
    """Does Lean report a `sorry`? With `file`, count only warnings located in that
    file: `lake build` also replays warnings from imported modules, and imported
    card statements end in `sorry` by design."""
    if file is None:
        return bool(SORRY_WARNING_RE.search(out))
    loc = re.compile(re.escape(file) + r":\d+:\d+: " + SORRY_WARNING_RE.pattern)
    return bool(loc.search(out))
AXIOMS_RE = re.compile(r"'solution' depends on axioms: \[([^\]]*)\]")
NO_AXIOMS = "'solution' does not depend on any axioms"
MAX_MSG = 6000


@dataclass
class Verdict:
    status: str
    message: str = ""
    children: list[int] = field(default_factory=list)
    submission_id: int | None = None
    newly_proved: list[str] = field(default_factory=list)


class PublishError(Exception):
    pass


def _trim(out: str) -> str:
    out = out.strip()
    return out if len(out) <= MAX_MSG else out[:MAX_MSG // 2] + "\n…\n" + out[-MAX_MSG // 2:]


def _has_error(out: str) -> bool:
    return bool(re.search(r"(^|\s)error(:|\b)", out))


def _check_imports(g: Graph, mirror: Mirror, imports: list[str], *, allow_theorems: bool,
                   own_slug: str | None = None) -> tuple[list[int], str | None]:
    """Validate imports. Returns (child card ids, error message)."""
    children: list[int] = []
    for m in imports:
        if m.startswith("Theorems.Thm_"):
            slug = m[len("Theorems.Thm_"):]
            if own_slug is not None and slug == own_slug:
                return [], f"importing your own target {m} is forbidden"
            if not allow_theorems:
                return [], f"{m}: theorem imports are not allowed here"
            card = g.card_by_slug(slug)
            if card is None:
                return [], f"unknown import {m}: publish that card first with `cg add-card`"
            if card["deprecated_at"]:
                return [], f"{m} is deprecated ({card['deprecated_reason']})"
            if card["status"] in ("Disproved", "Conflict"):
                return [], f"{m} is {card['status']}; it cannot be used as a lemma"
            children.append(card["id"])
        elif m.startswith("Definitions.Def_"):
            d = g.definition_by_slug(m[len("Definitions.Def_"):])
            if d is None:
                return [], f"unknown import {m}: publish it first with `cg add-def`"
        elif m == "CG.Util":
            continue
        elif not text.module_allowed(m, mirror.cfg.allowed_import_prefixes):
            return [], f"import {m} is not allowed (allowed: {mirror.cfg.allowed_import_prefixes}," \
                       " Definitions.Def_*, Theorems.Thm_*)"
    return children, None


# --------------------------------------------------------------- publishing
def publish_definition(g: Graph, mirror: Mirror, *, name: str, code: str, nl: str,
                       agent: str) -> int:
    if err := text.validate_name(name):
        raise PublishError(err)
    if not nl.strip():
        raise PublishError("a natural-language description (--nl) is required")
    if bad := text.banned_tokens(code):
        raise PublishError(f"banned tokens: {', '.join(bad)}")
    if text.has_sorry(code):
        raise PublishError("definitions may not contain sorry")
    _, err = _check_imports(g, mirror, text.parse_header(code).imports, allow_theorems=False)
    if err:
        raise PublishError(err)
    slug = text.slug(name)
    module = f"Definitions.Def_{slug}"
    with mirror.lock():
        if err := g.name_taken(name):
            raise PublishError(err)
        mirror.write(mirror.def_path(slug), code)
        ok, out = mirror.runner.build(module)
        if not ok or _sorry_warning(out, f"Definitions/Def_{slug}.lean"):
            mirror.remove_module(module)
            raise PublishError("definition failed to build:\n" + _trim(out))
        try:
            return g.insert_definition(name=name, code=code, nl=nl, agent=agent)
        except GraphError as e:
            mirror.remove_module(module)
            raise PublishError(str(e))


LAST_PUBLISH_WARNINGS: list[str] = []
TRIVIAL_TACTICS_CORE = "first | decide | omega | simp_all"
TRIVIAL_TACTICS_MATHLIB = "first | decide | omega | simp_all | tauto | norm_num"


def _compile_probe(mirror: Mirror, stem: str, src: str) -> tuple[bool, str]:
    """Compile a throwaway file against the mirror (no lock needed: nothing is built)."""
    d = mirror.dir / "Probes"
    d.mkdir(parents=True, exist_ok=True)
    f = d / f"{stem}.lean"
    f.write_text(src)
    try:
        ok, out = mirror.runner.run_file(f"Probes/{stem}.lean")
    finally:
        f.unlink(missing_ok=True)
    return ok and not _has_error(out) and not _sorry_warning(out), out


def _is_trivial(mirror: Mirror, slug: str, preamble: str, statement: str, name: str) -> bool:
    """R4 triviality probe: does a fixed tactic battery close the statement by itself?"""
    head = text.statement_head(statement)
    head = re.sub(rf"^(\s*theorem\s+){re.escape(name)}", r"\1cg_triviality_probe", head, count=1)
    tactics = TRIVIAL_TACTICS_MATHLIB if mirror.cfg.mathlib_rev else TRIVIAL_TACTICS_CORE
    src = (preamble.rstrip() + "\n\nset_option maxHeartbeats 200000 in\n" + head +
           f" := by\n  {tactics}\n")
    if mirror.cfg.mathlib_rev:
        src = text.insert_imports(src, ["Mathlib.Tactic"])
    ok, _ = _compile_probe(mirror, f"Probe_{slug}", src)
    return ok


def card_module_text(preamble: str, statement: str) -> str:
    return preamble.rstrip() + "\n\n" + statement.strip() + "\n"


def publish_card(g: Graph, mirror: Mirror, *, name: str, preamble: str, statement: str,
                 nl: str, source: str, agent: str, is_root=False, priority=0, refs: str = "",
                 after_root: str | None = None, milestone_of: str | None = None,
                 approved: bool = True, witness: str = "", trivial_ok: bool = False) -> int:
    if err := text.validate_name(name):
        raise PublishError(err)
    if err := text.validate_statement(name, statement):
        raise PublishError(err)
    if err := text.validate_preamble(preamble):
        raise PublishError(err)
    if not nl.strip():
        raise PublishError("a natural-language statement (--nl) is required")
    if bad := text.banned_tokens(preamble + "\n" + statement):
        raise PublishError(f"banned tokens: {', '.join(bad)}")
    _, err = _check_imports(g, mirror, text.parse_header(preamble).imports, allow_theorems=False)
    if err:
        raise PublishError(err)
    slug = text.slug(name)
    module = f"Theorems.Thm_{slug}"
    with mirror.lock():
        if err := g.name_taken(name):
            raise PublishError(err)
        mirror.write(mirror.thm_path(slug), card_module_text(preamble, statement))
        ok, out = mirror.runner.build(module)
        if not ok:
            mirror.remove_module(module)
            raise PublishError("statement failed to elaborate:\n" + _trim(out))
        LAST_PUBLISH_WARNINGS.clear()
        if not trivial_ok and _is_trivial(mirror, slug, preamble, statement, name):
            mirror.remove_module(module)
            raise PublishError(
                "standard tactics (decide/omega/simp_all/tauto/norm_num) prove this statement outright, so "
                "as a card it carries no content: inline it in your proof, or check the statement says what "
                "you meant (a vacuous hypothesis?). Pass --allow-trivial if it really should be a card.")
        if witness.strip():
            wok, wout = _compile_probe(mirror, f"Witness_{slug}", witness)
            if not wok:
                mirror.remove_module(module)
                raise PublishError("the --witness-file does not compile without sorry:\n" + _trim(wout))
        elif re.search(r"\(h[\w']*\s*:", statement):
            LAST_PUBLISH_WARNINGS.append(
                "this card has hypotheses but no --witness-file showing they can hold together; "
                "a statement with unsatisfiable hypotheses is vacuously true")
        try:
            return g.insert_card(name=name, preamble=preamble, statement=statement, nl=nl,
                                 source=source, agent=agent, is_root=is_root, priority=priority,
                                 refs=refs, after_root=after_root, milestone_of=milestone_of,
                                 approved=approved, witness=witness)
        except GraphError as e:
            mirror.remove_module(module)
            raise PublishError(str(e))


# ------------------------------------------------------------- verification
ALREADY_PROVED = ("{name} is already Proved, so another proof adds nothing; nothing was recorded. "
                  "Pick an open card (./cg frontier). Use --allow-proved only for a deliberately "
                  "different proof, e.g. a shorter or more general one.")


def _judge(g: Graph, mirror: Mirror, card, kind: str, source: str, sid: int,
           allow_proved: bool = False, skip_milestones: bool = False) -> Verdict:
    if bad := text.banned_tokens(source):
        return Verdict("FAILED", f"banned tokens: {', '.join(bad)}")
    if text.has_sorry(source):
        return Verdict("SORRY", "sorry/admit found in the submission")
    imports = text.parse_header(source).imports
    children, err = _check_imports(g, mirror, imports, allow_theorems=True, own_slug=card["slug"])
    if err:
        return Verdict("FAILED", err)
    if kind == "disprove":
        # A disproof may rest on lemmas only once they are proved: an Open card is a sorry'd
        # statement in the mirror, and a disproof is final (it is not a sketch with children).
        unproved = [g.card_by_id(c)["name"] for c in children if g.card_by_id(c)["status"] != "Proved"]
        if unproved:
            return Verdict("FAILED", "a disproof may import only Proved cards; not yet proved: "
                                     + ", ".join(unproved) + ". Prove them first (they can be milestones "
                                     "of this card), then submit the disproof.")
    for c in children:
        if g.reaches(c, card["id"]):
            return Verdict("FAILED", f"cycle: {g.card_by_id(c)['name']} already depends on "
                                     f"{card['name']}")
    if kind == "prove" and not skip_milestones:
        ms = {m["id"]: m["name"] for m in g.milestones(card["id"])}
        if ms and not ms.keys() & set(children):
            return Verdict("FAILED", f"{card['name']} has blueprint milestones ({', '.join(ms.values())}); "
                                     "prove it with a sketch that imports them (see its refs), not in one file.")

    sub_mod, chk_mod = f"Solutions.Sub_{sid}", f"Checks.Chk_{sid}"
    with mirror.lock():
        # Re-check under the lock: another agent may have proved the card while we waited.
        if kind == "prove" and not allow_proved and g.card_by_id(card["id"])["status"] == "Proved":
            return Verdict("FAILED", ALREADY_PROVED.format(name=card["name"]))
        try:
            mirror.write(mirror.dir / "Solutions" / f"Sub_{sid}.lean", source)
            ok, out = mirror.runner.build(sub_mod)
            if out.startswith("TIMEOUT"):
                return Verdict("ERROR", out)
            if not ok:
                return Verdict("CE", _trim(out))
            if _sorry_warning(out, f"Solutions/Sub_{sid}.lean"):
                return Verdict("SORRY", _trim(out))
            # R3: no child may restate the card or one of its ancestors (offloading the goal)
            ancestors = [card] + [g.card_by_id(a) for a in g.ancestors(card["id"])]
            anc_imports = "".join(f"import Theorems.Thm_{a['slug']}\n" for a in ancestors[1:])
            restate = "".join(f"#cg_not_restatement {g.card_by_id(c)['name']} {a['name']}\n"
                              for c in children for a in ancestors)
            check = (f"import CG.Util\nimport {sub_mod}\nimport Theorems.Thm_{card['slug']}\n{anc_imports}\n"
                     f"#cg_check solution {card['name']} {kind}\n{restate}#print axioms solution\n")
            mirror.write(mirror.dir / "Checks" / f"Chk_{sid}.lean", check)
            ok, out = mirror.runner.run_file(f"Checks/Chk_{sid}.lean")
        finally:
            mirror.remove_module(sub_mod)
            mirror.remove_module(chk_mod)
    if out.startswith("TIMEOUT"):
        return Verdict("ERROR", out)
    if "CG_NO_SOLUTION" in out:
        return Verdict("FAILED", "no top-level `theorem solution` (do not wrap it in a namespace)")
    if "CG_TYPE_MISMATCH" in out or "CG_BAD_KIND" in out:
        return Verdict("WA", _trim(out))
    if "CG_RESTATEMENT" in out:
        line = next((l for l in out.splitlines() if "CG_RESTATEMENT" in l), "CG_RESTATEMENT")
        return Verdict("FAILED", "a child card restates its parent or an ancestor, so the sketch makes no "
                                 "progress: " + line.split("CG_RESTATEMENT:", 1)[-1].strip() +
                                 ". Split the difficulty into genuinely easier lemmas.")
    if not ok or _has_error(out) or "CG_TYPE_EQ" not in out:
        # e.g. the submission redeclares the target's name, so both imports clash
        return Verdict("FAILED", "check step failed:\n" + _trim(out))
    m = AXIOMS_RE.search(out)
    axioms = {a.strip() for a in m.group(1).split(",")} if m else set()
    if not m and NO_AXIOMS not in out:
        return Verdict("ERROR", "could not read axioms:\n" + _trim(out))
    extra = axioms - ALLOWED_AXIOMS - {"sorryAx"}
    if extra:
        return Verdict("FAILED", f"uses disallowed axioms: {sorted(extra)}")
    if "sorryAx" in axioms and not children:
        return Verdict("SORRY", "depends on sorryAx without importing any card")
    if kind == "disprove":
        uses = ", ".join(g.card_by_id(c)["name"] for c in children)
        return Verdict("ACCEPTED", "disproof verified" + (f" (uses proved cards: {uses})" if uses else ""))
    open_kids = [c for c in children if g.card_by_id(c)["status"] != "Proved"]
    if open_kids:
        names = ", ".join(g.card_by_id(c)["name"] for c in open_kids)
        return Verdict("SKETCH_ACCEPTED", f"reduction accepted; open children: {names}", children)
    return Verdict("ACCEPTED", "proof verified", children)


def verify_submission(g: Graph, mirror: Mirror, *, card_name: str, source: str, agent: str,
                      kind: str = "prove", explanation: str = "", author: str | None = None,
                      allow_proved: bool = False, skip_milestones: bool = False) -> Verdict:
    """Verify a proof or disproof. `author` credits the agent who wrote the proof when
    someone else submits it. A proof of an already-Proved card is refused without being
    recorded unless `allow_proved` (disproofs are always checked: one would expose a Conflict)."""
    if kind not in ("prove", "disprove"):
        raise ValueError("kind must be prove or disprove")
    card = g.card(card_name)
    if card["deprecated_at"]:
        return Verdict("FAILED", f"{card['name']} is deprecated: {card['deprecated_reason']}")
    if kind == "prove" and not allow_proved and card["status"] == "Proved":
        return Verdict("FAILED", ALREADY_PROVED.format(name=card["name"]))
    # A verifier killed mid-run (e.g. its agent session hit a usage limit) leaves a
    # PENDING row and maybe files in the mirror; a verdict can never take longer
    # than two lake timeouts, so anything older is dead.
    for stale in g.abandon_stale_pending(2 * mirror.cfg.timeout_s + 600):
        mirror.remove_module(f"Solutions.Sub_{stale}")
        mirror.remove_module(f"Checks.Chk_{stale}")
    sid = g.new_submission(card["id"], agent, kind, source, explanation, author)
    try:
        v = _judge(g, mirror, card, kind, source, sid, allow_proved, skip_milestones)
    except Exception:
        v = Verdict("ERROR", traceback.format_exc()[-MAX_MSG:])
    v.submission_id = sid
    v.newly_proved = g.finish_submission(sid, v.status, v.message, v.children)
    return v


def check_draft(mirror: Mirror, path: str) -> tuple[bool, str]:
    """Compile a draft against the mirror without recording anything."""
    ok, out = mirror.runner.run_file(path)
    return ok and not _sorry_warning(out), out
