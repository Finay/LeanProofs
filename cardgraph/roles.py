"""Agent roles for the swarm (R7 in research/ai_assisted_proofs/report.md).

Identical agents on one card mostly duplicate work; useful breadth is *different*
work: proving, refuting, reviewing statements and splits, and planning
decompositions. A role spec is "role[@model][:count],..." for example
"prover:5,skeptic,reviewer,planner@claude-fable-5-2". The role text agents follow
lives in agents/SOLVER.md ("Role: ..." sections).

CLI: python3 -m cardgraph.roles N [SPEC]  ->  one role token per line, N lines.
"""

from __future__ import annotations

import sys

ROLES = ("prover", "reviewer", "skeptic", "planner",
         # discovery roles (docs/discovery-mode.md, agents/DISCOVERY.md)
         "explorer", "referee", "coordinator", "literature")
DISCOVERY_ROLES = ("explorer", "referee", "coordinator", "literature")


def default_roles(n: int) -> list[str]:
    """Mostly provers; add a reviewer from 4 agents, a skeptic from 6, a planner from 8."""
    extra = [r for r, at in (("reviewer", 4), ("skeptic", 6), ("planner", 8)) if n >= at]
    return ["prover"] * (n - len(extra)) + extra


def parse(spec: str, n: int) -> list[str]:
    out: list[str] = []
    for part in filter(None, (p.strip() for p in spec.split(","))):
        token, _, count = part.partition(":")
        role = token.split("@", 1)[0]
        if role not in ROLES:
            raise ValueError(f"unknown role {role!r} (roles: {', '.join(ROLES)})")
        out += [token] * (int(count) if count else 1)
    if len(out) > n:
        raise ValueError(f"role spec names {len(out)} agents but the swarm has {n}")
    return out + ["prover"] * (n - len(out))


if __name__ == "__main__":
    n = int(sys.argv[1])
    try:
        roles = parse(sys.argv[2], n) if len(sys.argv) > 2 and sys.argv[2] else default_roles(n)
    except ValueError as e:
        print(f"error: {e}", file=sys.stderr)
        sys.exit(2)
    print("\n".join(roles))
