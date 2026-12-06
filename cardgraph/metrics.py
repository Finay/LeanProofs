"""Per-root run metrics (R10): the numbers needed to tell whether a change to the
prompts or setup actually helps, in the spirit of AutoformBot's ablations.
"""

from __future__ import annotations

import time
from collections import deque

from .graph import Graph


def tree_cards(g: Graph, root_id: int) -> dict[int, int]:
    """Every card below the root (through any accepted sketch or milestone), with its depth."""
    depth = {root_id: 0}
    queue = deque([root_id])
    while queue:
        cid = queue.popleft()
        kids = set(g.children_of(cid)) | {m["id"] for m in g.milestones(cid)}
        for k in kids:
            if k not in depth:
                depth[k] = depth[cid] + 1
                queue.append(k)
    return depth


def root_metrics(g: Graph, name: str) -> dict:
    root = g.card(name)
    depth = tree_cards(g, root["id"])
    ids = list(depth)
    marks = ",".join("?" * len(ids))
    count = lambda sql: g.q1(sql.format(m=marks), *ids)["n"]
    proved = [i for i in ids if g.card_by_id(i)["status"] == "Proved"]
    wasted = None
    if root["status"] == "Proved":
        from .assemble import choose_proofs
        used = set(choose_proofs(g, root["name"]))
        wasted = sorted(g.card_by_id(i)["name"] for i in proved if i not in used)
    tokens = g.q1("SELECT COALESCE(SUM((s.input_tokens + s.cache_creation_tokens + s.cache_read_tokens"
                  " + s.output_tokens) * sr.share), 0) AS n FROM session_roots sr JOIN sessions s"
                  " ON s.id = sr.session_id WHERE sr.root_id=?", root["id"])["n"]
    accepted = count("SELECT COUNT(*) AS n FROM submissions WHERE card_id IN ({m})"
                     " AND status IN ('ACCEPTED','SKETCH_ACCEPTED')")
    end = root["proved_at"] or time.time()
    return {
        "root": root["name"], "status": root["status"], "state": g.root_state(root),
        "time_to_proved_s": (root["proved_at"] - root["created_at"]) if root["proved_at"] else None,
        "elapsed_s": end - root["created_at"],
        "cards": len(ids), "proved_cards": len(proved), "depth": max(depth.values()),
        "sketches": count("SELECT COUNT(DISTINCT s.id) AS n FROM submissions s JOIN sub_children sc"
                          " ON sc.submission_id = s.id WHERE s.card_id IN ({m})"
                          " AND s.status IN ('ACCEPTED','SKETCH_ACCEPTED')"),
        "accepted_submissions": accepted,
        "failed_verifications": count("SELECT COUNT(*) AS n FROM submissions WHERE card_id IN ({m})"
                                      " AND status IN ('CE','WA','SORRY','FAILED')"),
        "failed_checks": count("SELECT COUNT(*) AS n FROM checks WHERE card_id IN ({m}) AND ok=0"),
        "stalls": count("SELECT COUNT(*) AS n FROM stalls WHERE card_id IN ({m})"),
        "escalations": count("SELECT COUNT(*) AS n FROM escalations WHERE card_id IN ({m})"
                             " AND status IN ('running','used')"),
        "tokens": int(tokens),
        "tokens_per_accepted": int(tokens / accepted) if accepted else None,
        "wasted_proofs": wasted,
    }
