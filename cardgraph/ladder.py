"""Ladders of roots (R1 in research/ai_assisted_proofs/report.md).

A hard target is staged as a sequence of roots, e.g. special case -> weaker bound
-> main statement. A stage is published with `cg add-card ... --after PREVIOUS_ROOT`
and stays off the frontier until PREVIOUS_ROOT is Proved. When that happens, the
proved stage's history (its proof tree, the accepted explanations and the Lean
source of the chosen proofs) is written into the next stage's refs, so the next
stage starts from a worked, verified template. This mirrors the MST paper's final
batch, which "used the entire history of developed algorithms".
"""

from __future__ import annotations

from pathlib import Path

from .assemble import choose_proofs
from .graph import Graph
from .lean_project import Config


def history_markdown(g: Graph, root_name: str) -> str:
    root = g.card(root_name)
    chosen = choose_proofs(g, root_name)
    lines = [f"# History: how `{root['name']}` was proved",
             "",
             "This stage of the ladder is Proved and passed through the verifier. Its cards, "
             "the explanations agents wrote, and the Lean source of each chosen proof follow. "
             "Reuse the ideas, lemmas (import them: `import Theorems.Thm_<slug>`) and structure "
             "for the next stage.",
             "",
             f"**Statement.** {root['nl'].strip()}",
             ""]
    order: list[int] = []

    def walk(cid: int):
        if cid in order:
            return
        order.append(cid)
        for k in chosen[cid]["children"]:
            walk(k["id"])

    walk(root["id"])
    for cid in order:
        c = g.card_by_id(cid)
        sub = chosen[cid]["submission"]
        kids = [k["name"] for k in chosen[cid]["children"]]
        lines += [f"## `{c['name']}`", "", c["nl"].strip(), "",
                  f"Proof: submission #{sub['id']} by {sub['author'] or sub['agent']}"
                  + (f", reduced to {', '.join(f'`{k}`' for k in kids)}" if kids else ", direct") + ".", ""]
        if sub["explanation"].strip():
            lines += ["**Explanation.**", "", sub["explanation"].strip(), ""]
        lines += ["```lean", sub["source"].rstrip(), "```", ""]
    return "\n".join(lines)


def write_history(g: Graph, cfg: Config, root_name: str) -> list[Path]:
    """Write `root_name`'s history into the refs of every ladder stage that follows it.
    A successor without a refs directory gets one under .cg/refs/. Returns the files written."""
    root = g.card(root_name)
    written = []
    for succ in g.successors(root["id"]):
        rel = succ["refs"]
        if not rel:
            rel = str((cfg.state / "refs" / succ["slug"]).relative_to(cfg.root))
            g.set_refs(succ["name"], rel)
        d = cfg.root / rel
        d.mkdir(parents=True, exist_ok=True)
        f = d / f"history_{root['slug']}.md"
        f.write_text(history_markdown(g, root_name))
        g._post("cardgraph", succ["id"], f"ladder: {root['name']} is proved; its history is in {f.relative_to(cfg.root)}"
                                         f" and this stage is now open")
        written.append(f)
    return written
