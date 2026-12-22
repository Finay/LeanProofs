"""End-to-end assembly, as in the FLT release.

A Proved root on the graph is only a claim: each card was checked separately,
against sorry'd statements of its children. Assembly writes the whole proof
tree as one lake project in which every statement is closed by its chosen
proof, then a full `lake build` of FinalCheck.lean fails unless the root rests
on exactly propext, Classical.choice and Quot.sound.

A Disproved root is assembled the same way from its accepted disproof and the
proved cards that disproof imports. FinalCheck then checks that the disproof's
type is the negation of the published statement (kept, sorry'd, in
Targets/Tgt_<slug>.lean for that comparison only) and asserts the disproof's axioms.

Layout produced (mirrors anthropics/fermats-last-theorem):
    Definitions/Def_<slug>.lean
    Theorems/Thm_<slug>.lean   statement := by cg_exact_reverting @_root_.CGSol.S_<slug>.solution
    Solutions/S_<slug>.lean    the accepted submission, wrapped in namespace CGSol.S_<slug>
    CG/Util.lean, FinalCheck.lean, lakefile.lean, lean-toolchain
    MANIFEST.json, PROOF-TREE.md
"""

from __future__ import annotations

import json
import re
import shutil
from pathlib import Path

from . import text
from .graph import Graph, GraphError
from .lean_project import UTIL_SRC, Config, LakeRunner, lakefile


def disproof_entry(g: Graph, root) -> dict:
    """The accepted disproof of a Disproved card, in the shape of a sketch: the submission plus
    the (Proved) cards it imports as children."""
    sub = g.q1("SELECT * FROM submissions WHERE card_id=? AND kind='disprove' AND status='ACCEPTED'"
               " ORDER BY id LIMIT 1", root["id"])
    if sub is None:
        raise GraphError(f"{root['name']} is Disproved but has no accepted disproof")
    children = []
    for mod in text.parse_header(sub["source"]).imports:
        if mod.startswith("Theorems.Thm_"):
            child = g.card_by_slug(mod[len("Theorems.Thm_"):])
            if child is None or child["status"] != "Proved":
                raise GraphError(f"the disproof of {root['name']} imports {mod}, which is not a Proved card")
            children.append(child)
    return {"submission": sub, "children": children}


def choose_proofs(g: Graph, root_name: str) -> dict[int, dict]:
    """For every card in the root's proof closure pick one accepted proof whose
    children are all Proved (fewest children, then earliest). A Disproved root
    contributes its accepted disproof, whose imported cards are its children."""
    root = g.card(root_name)
    if root["status"] not in ("Proved", "Disproved"):
        raise GraphError(f"{root['name']} is {root['status']}, not Proved or Disproved")
    chosen: dict[int, dict] = {}
    if root["status"] == "Disproved":
        chosen[root["id"]] = disproof_entry(g, root)
    stack = [k["id"] for k in chosen[root["id"]]["children"]] if chosen else [root["id"]]
    while stack:
        cid = stack.pop()
        if cid in chosen:
            continue
        best = None
        for s in g.sketches(cid):
            if all(k["status"] == "Proved" for k in s["children"]):
                key = (len(s["children"]), s["submission"]["id"])
                if best is None or key < best[0]:
                    best = (key, s)
        if best is None:
            raise GraphError(f"{g.card_by_id(cid)['name']} is marked Proved but has no "
                             "fully-proved submission")
        chosen[cid] = best[1]
        stack.extend(k["id"] for k in best[1]["children"])
    return chosen


def thm_module(card, preamble_extra: list[str]) -> str:
    slug = card["slug"]
    head = text.statement_head(card["statement"])
    src = card["preamble"].rstrip() + "\n\n" + head + \
        f" := by\n  cg_exact_reverting @_root_.CGSol.S_{slug}.solution\n"
    return text.insert_imports(src, preamble_extra)


SOLUTION_DECL_RE = re.compile(r"(\btheorem\s+)solution\b")


def solution_module(source: str, slug: str, wrap: bool = False) -> str:
    """The accepted submission as an assembled module. Only `theorem solution` is renamed to
    the unique `CGSol.S_<slug>.solution`; every other line stays exactly as verified, because
    wrapping a file in a namespace changes how its own `namespace`/`open` lines resolve. Files
    whose helper names clash with another file's are wrapped (`wrap`) as a fallback."""
    if wrap:
        return text.wrap_in_namespace(source, f"CGSol.S_{slug}")
    out, n = SOLUTION_DECL_RE.subn(rf"\1CGSol.S_{slug}.solution", source, count=1)
    if n != 1:
        raise GraphError(f"submission for {slug} has no top-level `theorem solution`")
    return out


def _patch(src: str, attrs: tuple[list[str], list[str]] | None) -> str:
    """Insert `attribute [-instance]/[-simp]` lines right after the import block."""
    if not attrs or not (attrs[0] or attrs[1]):
        return src
    extra = []
    if attrs[0]:
        extra.append("attribute [-instance] " + " ".join(attrs[0]))
    if attrs[1]:
        extra.append("attribute [-simp] " + " ".join(attrs[1]))
    lines = src.split("\n")
    end = text.parse_header(src).end_line
    return "\n".join(lines[:end] + ["", "-- cg assemble: switch off what this file did not see when verified"]
                     + extra + lines[end:])


def assemble(g: Graph, cfg: Config, root_name: str, out: Path, wrap: set[str] = frozenset(),
             patches: dict | None = None) -> dict:
    chosen = choose_proofs(g, root_name)
    root = g.card(root_name)
    if out.exists():
        shutil.rmtree(out)
    for d in ("CG", "Definitions", "Theorems", "Solutions"):
        (out / d).mkdir(parents=True)
    (out / "lean-toolchain").write_text(cfg.toolchain + "\n")
    disproved = root["status"] == "Disproved"
    lf = lakefile(cfg).replace("package cgmirror", "package cgassembled")
    if disproved:   # the root's statement, sorry'd, used only as the type the disproof must negate
        lf += "lean_lib Targets where\n  globs := #[.submodules `Targets]\n"
        (out / "Targets").mkdir()
    lf += "\n@[default_target]\nlean_lib FinalCheck where\n"
    (out / "lakefile.lean").write_text(lf)
    (out / "CG" / "Util.lean").write_text(UTIL_SRC.read_text())

    # Definitions are immutable and small; copy them all so imports resolve.
    for d in g.q("SELECT * FROM definitions"):
        (out / "Definitions" / f"Def_{d['slug']}.lean").write_text(d["code"])

    manifest = {"root": root["name"], "cards": {}}
    for cid, sk in chosen.items():
        card = g.card_by_id(cid)
        slug = card["slug"]
        sub = sk["submission"]
        patches = patches or {}
        if not (disproved and cid == root["id"]):   # a disproved root has no theorem to close
            (out / "Theorems" / f"Thm_{slug}.lean").write_text(
                _patch(thm_module(card, ["CG.Util", f"Solutions.S_{slug}"]), patches.get(f"Theorems.Thm_{slug}")))
        (out / "Solutions" / f"S_{slug}.lean").write_text(
            _patch(solution_module(sub["source"], slug, wrap=slug in wrap), patches.get(f"Solutions.S_{slug}")))
        manifest["cards"][card["name"]] = {
            "submission": sub["id"], "agent": sub["agent"],
            "children": [k["name"] for k in sk["children"]]}

    rn = root["name"]
    if disproved:
        rs = root["slug"]
        (out / "Targets" / f"Tgt_{rs}.lean").write_text(
            "-- The disproved statement, exactly as published. It is sorry'd and used only as the type\n"
            "-- that FinalCheck requires the disproof to negate; nothing imports it but FinalCheck.\n"
            + text.insert_imports(root["preamble"].rstrip() + "\n\n" + root["statement"].rstrip() + "\n", []))
        sol = f"CGSol.S_{rs}.solution"
        manifest["disproof"] = chosen[root["id"]]["submission"]["id"]
        (out / "FinalCheck.lean").write_text(
            f"import CG.Util\nimport Targets.Tgt_{rs}\nimport Solutions.S_{rs}\n\n"
            f"-- the disproof's type is exactly the negation of the published statement of {rn}\n"
            f"#cg_check {sol} {rn} disprove\n"
            f"#print axioms {sol}\n#cg_assert_axioms {sol}\n")
    else:
        (out / "FinalCheck.lean").write_text(
            f"import CG.Util\nimport Theorems.Thm_{root['slug']}\n\n"
            f"#print axioms {rn}\n#cg_assert_axioms {rn}\n")
    (out / "MANIFEST.json").write_text(json.dumps(manifest, indent=2) + "\n")
    (out / "PROOF-TREE.md").write_text(proof_tree_md(g, root, chosen))
    return manifest


def proof_tree_md(g: Graph, root, chosen: dict[int, dict]) -> str:
    lines = [f"# Proof tree for `{root['name']}`", "",
             "Each card lists the natural-language statement it was published with. "
             "Lean checks only that the tree proves the root; whether each card means "
             "what its description says is for the reader to judge.", ""]
    seen: set[int] = set()

    def walk(cid: int, depth: int):
        card = g.card_by_id(cid)
        pad = "  " * depth
        mark = " (see above)" if cid in seen else ""
        lines.append(f"{pad}- **`{card['name']}`**{mark}: {card['nl'].strip().splitlines()[0]}")
        if cid in seen:
            return
        seen.add(cid)
        for k in chosen[cid]["children"]:
            walk(k["id"], depth + 1)

    walk(root["id"], 0)
    return "\n".join(lines) + "\n"


def _reuse_mirror_packages(cfg: Config, out: Path) -> bool:
    """Point the assembled project at the mirror's already-fetched, already-built
    dependencies (same pinned commits), so no clone or cache download is needed."""
    pkgs = cfg.mirror / ".lake" / "packages"
    manifest = cfg.mirror / "lake-manifest.json"
    if not (pkgs.is_dir() and manifest.exists()):
        return False
    (out / ".lake").mkdir(exist_ok=True)
    link = out / ".lake" / "packages"
    if link.is_symlink() or link.exists():
        link.unlink()
    link.symlink_to(pkgs.resolve(), target_is_directory=True)
    data = json.loads(manifest.read_text())
    data["name"] = "cgassembled"
    (out / "lake-manifest.json").write_text(json.dumps(data, indent=1) + "\n")
    return True


# lake prints `error: Solutions/S_x.lean:12:3: <message>` (Lean alone: `path:12:3: error: <message>`)
DUPLICATE_RE = re.compile(r"Solutions/S_([A-Za-z0-9_']+)\.lean:\d+:\d+:(?: error:)? .*(already been declared|already declared)")

# Two proof files defining the same helper surface only when a third file imports both:
# `S_c.lean:1:0: import Solutions.S_a failed, environment already contains 'H' from Solutions.S_b`
# (seen with auxiliary `match_1_1` declarations). Wrapping S_a in a namespace resolves it.
IMPORT_CLASH_RE = re.compile(r"import Solutions\.S_([A-Za-z0-9_']+) failed, environment already contains "
                             r"'[^']*' from Solutions\.S_([A-Za-z0-9_']+)")


FAILED_MODULE_RE = re.compile(r"(?:error: (Solutions/S_|Theorems/Thm_)([A-Za-z0-9_']+)\.lean:\d+:\d+:"
                              r"|(Solutions/S_|Theorems/Thm_)([A-Za-z0-9_']+)\.lean:\d+:\d+: error)")
# info messages from `lean` carry no file:line prefix; lists may wrap over several lines
ATTR_RE = re.compile(r"CG_(INSTANCES|SIMPS) \[(.*?)\]", re.S)


def _local_imports(src: str) -> list[str]:
    return [m for m in text.parse_header(src).imports
            if m.startswith(("Definitions.", "Theorems.", "Solutions."))]


def _closures(g: Graph, chosen: dict[int, dict], module: str) -> tuple[set[str], set[str]]:
    """(modules the file saw when verified, modules it sees in the assembled tree)."""
    by_slug = {g.card_by_id(cid)["slug"]: (g.card_by_id(cid), sk["submission"]) for cid, sk in chosen.items()}
    defs = {d["slug"]: d["code"] for d in g.q("SELECT slug, code FROM definitions")}

    def deps(mod: str, assembled: bool) -> list[str]:
        if mod.startswith("Definitions.Def_"):
            return _local_imports(defs.get(mod[len("Definitions.Def_"):], ""))
        if mod.startswith("Theorems.Thm_"):
            slug = mod[len("Theorems.Thm_"):]
            card = by_slug[slug][0] if slug in by_slug else g.card_by_slug(slug)
            base = _local_imports(card["preamble"]) if card else []
            return base + ([f"Solutions.S_{slug}"] if assembled and slug in by_slug else [])
        if mod.startswith("Solutions.S_"):
            slug = mod[len("Solutions.S_"):]
            return _local_imports(by_slug[slug][1]["source"]) if slug in by_slug else []
        return []

    def closure(start: list[str], assembled: bool) -> set[str]:
        seen, stack = set(), list(start)
        while stack:
            mod = stack.pop()
            if mod not in seen:
                seen.add(mod)
                stack.extend(deps(mod, assembled))
        return seen

    if module.startswith("Solutions.S_"):
        start = deps(module, True)
        return closure(start, False), closure(start, True)
    slug = module[len("Theorems.Thm_"):]
    card = by_slug[slug][0]
    pre = _local_imports(card["preamble"])
    return closure(pre, False), closure(pre + [f"Solutions.S_{slug}"], True)


def _module_attrs(cfg: Config, out: Path, modules: list[str]) -> tuple[list[str], list[str]]:
    """Instances and simp lemmas declared in `modules` (which must already be built)."""
    if not modules:
        return [], []
    probe = out / "CGProbe.lean"
    probe.write_text("import CG.Util\n" + "".join(f"import {m}\n" for m in modules) + "\n"
                     + "".join(f"#cg_module_attrs {m}\n" for m in modules))
    runner = LakeRunner(out, timeout_s=cfg.timeout_s)
    try:
        ok, output = runner.run_file("CGProbe.lean")
    finally:
        probe.unlink(missing_ok=True)
    insts, simps = [], []
    for kind, names in ATTR_RE.findall(output):
        names = [x.strip() for x in names.replace("\n", " ").split(",") if x.strip()]
        names = [x for x in names if "_private" not in x and "«" not in x]
        (insts if kind == "INSTANCES" else simps).extend(names)
    return insts, simps


def assemble_and_build(g: Graph, cfg: Config, root_name: str, out: Path, log=print) -> bool:
    """Assemble and build the proved tree as one project.

    In the verifier each proof was checked against its children's *statements*; in one
    project it also sees their proof files and everything those import, so instances and
    simp lemmas can leak in and change elaboration (e.g. an ambiguous `bind`). A file that
    fails gets `attribute [-instance]/[-simp]` for the modules it newly sees (as in the FLT
    release), and helper-name clashes get the namespace-wrap fallback; then rebuild."""
    chosen = choose_proofs(g, root_name)
    wrap: set[str] = set()
    patches: dict[str, tuple[list[str], list[str]]] = {}
    for attempt in range(10):
        assemble(g, cfg, root_name, out, wrap=wrap, patches=patches)
        ok, output = _build(cfg, out, log)
        if ok:
            if patches or wrap:
                log(f"assembled with environment patches for {sorted(patches)} and wrapped {sorted(wrap)}")
            return True
        clashing = ({slug for slug, _ in DUPLICATE_RE.findall(output)}
                    | {a for a, _ in IMPORT_CLASH_RE.findall(output)}) - wrap
        if clashing:
            log(f"name clash in {sorted(clashing)}; wrapping those files in a namespace")
            wrap |= clashing
            continue
        failed = {("Solutions.S_" if (d1 or d2) == "Solutions/S_" else "Theorems.Thm_") + (s1 or s2)
                  for d1, s1, d2, s2 in FAILED_MODULE_RE.findall(output)} - set(patches)
        if not failed:
            return False
        for mod in sorted(failed):
            verified, assembled = _closures(g, chosen, mod)
            leaked = sorted(x for x in assembled - verified if x.startswith(("Definitions.", "Solutions.")))
            patches[mod] = _module_attrs(cfg, out, leaked)
            log(f"{mod}: sees {len(leaked)} module(s) it did not see when verified; switching off "
                f"{len(patches[mod][0])} instance(s) and {len(patches[mod][1])} simp lemma(s) there")
    return False


def build_assembled(cfg: Config, out: Path, log=print) -> bool:
    return _build(cfg, out, log)[0]


def _build(cfg: Config, out: Path, log=print) -> tuple[bool, str]:
    runner = LakeRunner(out, timeout_s=max(cfg.timeout_s, 6 * 3600))
    steps = [("build",)]
    if cfg.mathlib_rev and not _reuse_mirror_packages(cfg, out):
        steps = [("update",), ("exe", "cache", "get")] + steps
    for step in steps:
        log(f"$ lake {' '.join(step)}  (in {out})")
        ok, output = runner.raw(*step)
        if not ok:
            log(output[-6000:])
            return False, output
    # #cg_assert_axioms raises an error on any extra axiom (sorryAx included),
    # so a successful build is the pass condition.
    log(output[-3000:])
    return True, output
