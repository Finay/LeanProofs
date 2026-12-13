"""Discovery layer: informal notes, blind refereeing, briefs, operator steering and the
promotion gate into the formal card graph. Design: docs/discovery-mode.md.

The formal layer (cards, Lean verification, assembly) is unchanged. Discovery happens in
notes, which may be wrong; a note reaches the cards only through `promote`, which needs:
  * status `refereed`: at least `referee_quorum` `pass` reports on the current revision from
    distinct referees other than the author, and no `fatal` report on it;
  * a test-formalized risky step: a linked card (`risky-card`) that is Proved.
Editing a note starts a new revision, so earlier referee reports no longer count.
"""

from __future__ import annotations

import time

from .graph import Graph, GraphError

NOTE_KINDS = ("idea", "conjecture", "lemma-sketch", "proof-sketch", "counterexample", "dead-end", "survey",
              "scope")   # scope: "barrier note N covers brief B because ...", refereed before B is retired
VERDICTS = ("pass", "gap", "fatal")
DEFAULT_QUORUM = 2


# ------------------------------------------------------------------ notes
def add_note(g: Graph, *, kind: str, title: str, body: str, author: str,
             parents: list[int] = (), brief_id: int | None = None) -> int:
    if kind not in NOTE_KINDS:
        raise GraphError(f"kind must be one of {', '.join(NOTE_KINDS)}")
    if not title.strip() or not body.strip():
        raise GraphError("a note needs a title and a body")
    now = time.time()
    with g.tx():
        cur = g.conn.execute("INSERT INTO notes(kind, title, body, author, brief_id, created_at, updated_at)"
                             " VALUES (?,?,?,?,?,?,?)", (kind, title.strip(), body, author, brief_id, now, now))
        nid = cur.lastrowid
        for p in parents:
            note(g, p)
            g.conn.execute("INSERT OR IGNORE INTO note_links VALUES (?,?,?)", (nid, "parent", str(p)))
    return nid


def note(g: Graph, nid: int):
    row = g.q1("SELECT * FROM notes WHERE id=?", nid)
    if row is None:
        raise GraphError(f"no note #{nid}")
    return row


def edit_note(g: Graph, nid: int, *, body: str, author: str, title: str | None = None) -> int:
    """New revision. Referee reports on earlier revisions stop counting."""
    n = note(g, nid)
    if n["status"] in ("refuted", "superseded", "promoted"):
        raise GraphError(f"note #{nid} is {n['status']}; start a new note (with --parent {nid}) instead")
    with g.tx():
        g.conn.execute("INSERT INTO note_history VALUES (?,?,?,?,?,?)",
                       (nid, n["revision"], n["title"], n["body"], n["author"], n["updated_at"]))
        g.conn.execute("UPDATE notes SET body=?, title=?, revision=revision+1, updated_at=?,"
                       " status=CASE WHEN status='refereed' THEN 'open' ELSE status END WHERE id=?",
                       (body, title or n["title"], time.time(), nid))
    g._post(author, None, f"note #{nid} revised to r{n['revision'] + 1}: {title or n['title']}")
    return n["revision"] + 1


def link(g: Graph, nid: int, kind: str, target: str):
    note(g, nid)
    if kind == "card" or kind == "risky-card":
        g.card(target)
    elif kind == "experiment":
        if not g.q1("SELECT 1 FROM experiments WHERE id=?", int(target)):
            raise GraphError(f"no experiment #{target}")
    elif kind == "parent":
        note(g, int(target))
    else:
        raise GraphError("link kind must be parent, card, risky-card or experiment")
    g.conn.execute("INSERT OR IGNORE INTO note_links VALUES (?,?,?)", (nid, kind, str(target)))


def links(g: Graph, nid: int, kind: str | None = None) -> list[str]:
    if kind:
        return [r["target"] for r in g.q("SELECT target FROM note_links WHERE note_id=? AND kind=?", nid, kind)]
    return [f"{r['kind']}:{r['target']}" for r in g.q("SELECT * FROM note_links WHERE note_id=?", nid)]


def support(g: Graph, nid: int, agent: str, experiment_id: int):
    """Attach computational evidence; an open note becomes `supported`."""
    link(g, nid, "experiment", str(experiment_id))
    g.conn.execute("UPDATE notes SET status='supported' WHERE id=? AND status='open'", (nid,))


def refute(g: Graph, nid: int, agent: str, evidence: str):
    """Mark a note refuted. It stays visible as a dead end, so nobody repeats it."""
    if len(evidence.strip()) < 20:
        raise GraphError("a refutation needs evidence: a counterexample, an experiment id or the failing step")
    note(g, nid)
    g.conn.execute("UPDATE notes SET status='refuted', status_reason=?, updated_at=? WHERE id=?",
                   (f"refuted by {agent}: {evidence.strip()}", time.time(), nid))
    g._post(agent, None, f"refuted note #{nid}: {evidence.strip()[:300]}")


def supersede(g: Graph, nid: int, by: int, agent: str):
    note(g, by)
    g.conn.execute("UPDATE notes SET status='superseded', status_reason=?, updated_at=? WHERE id=?",
                   (f"superseded by #{by} ({agent})", time.time(), nid))
    link(g, by, "parent", str(nid))


# --------------------------------------------------------------- referees
def referee(g: Graph, nid: int, *, referee: str, joint: str, verdict: str, body: str,
            quorum: int = DEFAULT_QUORUM) -> str:
    """File a blind report on the note's current revision. Returns the note's new status."""
    n = note(g, nid)
    if verdict not in VERDICTS:
        raise GraphError(f"verdict must be one of {', '.join(VERDICTS)}")
    if referee == n["author"]:
        raise GraphError("you can't referee your own note")
    if n["status"] in ("refuted", "superseded", "promoted"):
        raise GraphError(f"note #{nid} is {n['status']}")
    if not joint.strip() or len(body.strip()) < 40:
        raise GraphError("name the step you attacked (--joint) and give a real report (at least 40 characters)")
    if g.q1("SELECT 1 FROM referee_reports WHERE note_id=? AND revision=? AND referee=?", nid, n["revision"], referee):
        raise GraphError(f"you already refereed revision r{n['revision']} of note #{nid}")
    with g.tx():
        g.conn.execute("INSERT INTO referee_reports(note_id, revision, referee, joint, verdict, body, created_at)"
                       " VALUES (?,?,?,?,?,?,?)", (nid, n["revision"], referee, joint.strip(), verdict, body, time.time()))
        status = _referee_status(g, nid, quorum)
    g._post(referee, None, f"refereed note #{nid} r{n['revision']} ({joint.strip()[:80]}): {verdict}")
    return status


def _referee_status(g: Graph, nid: int, quorum: int) -> str:
    n = note(g, nid)
    reps = g.q("SELECT referee, verdict FROM referee_reports WHERE note_id=? AND revision=?", nid, n["revision"])
    passes = {r["referee"] for r in reps if r["verdict"] == "pass"}
    fatal = any(r["verdict"] == "fatal" for r in reps)
    if n["status"] in ("open", "supported", "refereed"):
        new = "refereed" if len(passes) >= quorum and not fatal else ("open" if n["status"] == "refereed" else n["status"])
        g.conn.execute("UPDATE notes SET status=? WHERE id=?", (new, nid))
        return new
    return n["status"]


def visible_reports(g: Graph, nid: int, viewer: str, role: str):
    """Blind refereeing: on the current revision, other referees' reports are hidden from a
    referee until it has filed its own. Authors, coordinators and the operator see all."""
    n = note(g, nid)
    reps = g.q("SELECT * FROM referee_reports WHERE note_id=? ORDER BY id", nid)
    if viewer == n["author"] or role in ("coordinator", "operator"):
        return reps, False
    filed = g.q1("SELECT 1 FROM referee_reports WHERE note_id=? AND revision=? AND referee=?",
                 nid, n["revision"], viewer)
    if filed:
        return reps, False
    shown = [r for r in reps if r["revision"] != n["revision"]]
    return shown, len(reps) > len(shown)


def needs_referee(g: Graph, viewer: str, quorum: int = DEFAULT_QUORUM):
    """Sketches awaiting reports on their current revision that `viewer` may still file."""
    out = []
    for n in g.q("SELECT * FROM notes WHERE kind IN ('proof-sketch','lemma-sketch','conjecture','counterexample','scope')"
                 " AND status IN ('open','supported') ORDER BY id"):
        if n["author"] == viewer:
            continue
        if g.q1("SELECT 1 FROM referee_reports WHERE note_id=? AND revision=? AND referee=?",
                n["id"], n["revision"], viewer):
            continue
        out.append(n)
    return out


# --------------------------------------------------------------- promotion
def promote(g: Graph, nid: int, *, agent: str, risky_card: str, quorum: int = DEFAULT_QUORUM):
    """Promote a refereed proof sketch into the formal layer. Its riskiest step must already be
    a Proved card (test-formalized), so a wrong informal argument is caught by Lean before the
    swarm builds a whole milestone tree on it."""
    n = note(g, nid)
    if n["kind"] not in ("proof-sketch", "lemma-sketch"):
        raise GraphError("only proof or lemma sketches can be promoted")
    if _referee_status(g, nid, quorum) != "refereed":
        raise GraphError(f"note #{nid} is not refereed: it needs {quorum} passing blind reports on revision "
                         f"r{n['revision']} and no fatal one")
    card = g.card(risky_card)
    if card["status"] != "Proved":
        raise GraphError(f"the risky step {card['name']} isn't proved yet; test-formalize it first")
    link(g, nid, "risky-card", card["name"])
    g.conn.execute("UPDATE notes SET status='promoted', status_reason=?, updated_at=? WHERE id=?",
                   (f"promoted by {agent}; risky step {card['name']} proved", time.time(), nid))
    g._post(agent, card["id"], f"promoted note #{nid} ('{n['title']}') into the formal layer; publish its "
                               "milestones as cards with --milestone-of the target")


# ----------------------------------------------------------------- briefs
def add_brief(g: Graph, *, title, direction, rationale, control, kill, forecast: float,
              token_budget: int, author: str) -> int:
    if not 0 <= forecast <= 1:
        raise GraphError("forecast is a probability in [0, 1]")
    for k, v in (("direction", direction), ("rationale", rationale), ("control", control), ("kill", kill)):
        if len(v.strip()) < 15:
            raise GraphError(f"a brief needs a real --{k}")
    cur = g.conn.execute("INSERT INTO briefs(title, direction, rationale, control, kill, forecast, token_budget,"
                         " author, created_at) VALUES (?,?,?,?,?,?,?,?,?)",
                         (title, direction, rationale, control, kill, forecast, token_budget, author, time.time()))
    return cur.lastrowid


def brief_spent(g: Graph, bid: int) -> int:
    return g.q1("SELECT COALESCE(SUM(input_tokens + cache_creation_tokens + cache_read_tokens + output_tokens),0)"
                " AS n FROM sessions WHERE brief_id=?", bid)["n"]


def take_brief(g: Graph, agent: str) -> dict | None:
    """The brief this explorer continues (its own taken brief), else the best open one.
    Briefs past their token budget are retired first."""
    for b in g.q("SELECT * FROM briefs WHERE status IN ('open','taken')"):
        if b["token_budget"] and brief_spent(g, b["id"]) >= b["token_budget"]:
            done = [r["id"] for r in g.q("SELECT id FROM notes WHERE brief_id=? AND status IN ('refereed','promoted')"
                                         " ORDER BY id", b["id"])]
            close_brief(g, b["id"], "retired", "token budget exhausted; refereed notes under this brief: "
                        + (", ".join(f"#{i}" for i in done) if done else "none")
                        + ". The coordinator should record the brief's real outcome with brief close.", "cardgraph")
    with g.tx():
        b = g.q1("SELECT * FROM briefs WHERE status='taken' AND taken_by=? ORDER BY id LIMIT 1", agent) or \
            g.q1("SELECT * FROM briefs WHERE status='open' ORDER BY forecast DESC, id LIMIT 1")
        if not b:
            return None
        g.conn.execute("UPDATE briefs SET status='taken', taken_by=? WHERE id=?", (agent, b["id"]))
    return dict(g.q1("SELECT * FROM briefs WHERE id=?", b["id"]))


def close_brief(g: Graph, bid: int, status: str, outcome: str, agent: str):
    if status not in ("succeeded", "retired", "open"):
        raise GraphError("status must be succeeded, retired or open (to release it)")
    g.conn.execute("UPDATE briefs SET status=?, outcome=?, closed_at=?, taken_by=CASE WHEN ?='open' THEN NULL"
                   " ELSE taken_by END WHERE id=?",
                   (status, outcome, time.time() if status != "open" else None, status, bid))
    g._post(agent, None, f"brief #{bid} {status}: {outcome[:200]}")


# ---------------------------------------------------------------- steering
def steer(g: Graph, body: str, author: str) -> int:
    return g.conn.execute("INSERT INTO steers(body, author, created_at) VALUES (?,?,?)",
                          (body.strip(), author, time.time())).lastrowid


def active_steers(g: Graph):
    return g.q("SELECT * FROM steers WHERE removed_at IS NULL ORDER BY id")


def dead_ends(g: Graph, limit: int = 60):
    return g.q("SELECT * FROM notes WHERE kind='dead-end' OR status='refuted' ORDER BY updated_at DESC LIMIT ?", limit)
