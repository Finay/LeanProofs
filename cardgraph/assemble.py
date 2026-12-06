"""End-to-end assembly, as in the FLT release.

A Proved root on the graph is only a claim: each card was checked separately,
against sorry'd statements of its children. Assembly writes the whole proof
tree as one lake project in which every statement is closed by its chosen
proof, then a full `lake build` of FinalCheck.lean fails unless the root rests
on exactly propext, Classical.choice and Quot.sound.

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


def choose_proofs(g: Graph, root_name: str) -> dict[int, dict]:
    """For every card in the root's proof closure pick one accepted proof whose
    children are all Proved (fewest children, then earliest)."""
    root = g.card(root_name)
    if root["status"] != "Proved":
        raise GraphError(f"{root['name']} is {root['status']}, not Proved")
    chosen: dict[int, dict] = {}
    stack = [root["id"]]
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


def assemble(g: Graph, cfg: Config, root_name: str, out: Path, wrap: set[str] = frozenset()) -> dict:
    chosen = choose_proofs(g, root_name)
    root = g.card(root_name)
    if out.exists():
        shutil.rmtree(out)
    for d in ("CG", "Definitions", "Theorems", "Solutions"):
        (out / d).mkdir(parents=True)
    (out / "lean-toolchain").write_text(cfg.toolchain + "\n")
    lf = lakefile(cfg).replace("package cgmirror", "package cgassembled") + \
        "\n@[default_target]\nlean_lib FinalCheck where\n"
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
        (out / "Theorems" / f"Thm_{slug}.lean").write_text(
            thm_module(card, ["CG.Util", f"Solutions.S_{slug}"]))
        (out / "Solutions" / f"S_{slug}.lean").write_text(
            solution_module(sub["source"], slug, wrap=slug in wrap))
        manifest["cards"][card["name"]] = {
            "submission": sub["id"], "agent": sub["agent"],
            "children": [k["name"] for k in sk["children"]]}

    rn = root["name"]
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


DUPLICATE_RE = re.compile(r"Solutions/S_([A-Za-z0-9_']+)\.lean:\d+:\d+: error: .*(already been declared|already declared)")


def assemble_and_build(g: Graph, cfg: Config, root_name: str, out: Path, log=print) -> bool:
    """Assemble and build; if helper names clash between solution files, wrap just those
    files in a namespace and retry (a few times)."""
    wrap: set[str] = set()
    for attempt in range(4):
        assemble(g, cfg, root_name, out, wrap=wrap)
        ok, output = _build(cfg, out, log)
        if ok:
            return True
        clashing = {slug for slug, _ in DUPLICATE_RE.findall(output)} - wrap
        if not clashing:
            return False
        log(f"name clash in {sorted(clashing)}; retrying with those files wrapped in a namespace")
        wrap |= clashing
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
