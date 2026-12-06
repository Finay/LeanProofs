"""The card graph: cards, definitions, submissions and the derived DAG.

A card is Proved when it has an accepted `prove` submission all of whose
imported child cards are Proved. Sketch submissions (accepted while some
child is Open) form the DAG edges; acceptance of a leaf propagates upward.
"""

from __future__ import annotations

import sqlite3
import time
from collections import deque
from contextlib import contextmanager

from . import text

ACCEPTED = ("ACCEPTED", "SKETCH_ACCEPTED")


class GraphError(Exception):
    pass


class Graph:
    def __init__(self, conn: sqlite3.Connection):
        self.conn = conn

    # ------------------------------------------------------------------ util
    @contextmanager
    def tx(self):
        self.conn.execute("BEGIN IMMEDIATE")
        try:
            yield
        except BaseException:
            self.conn.execute("ROLLBACK")
            raise
        else:
            self.conn.execute("COMMIT")

    def q(self, sql, *args):
        return self.conn.execute(sql, args).fetchall()

    def q1(self, sql, *args):
        return self.conn.execute(sql, args).fetchone()

    # ----------------------------------------------------------------- cards
    def card(self, name: str) -> sqlite3.Row:
        row = self.q1("SELECT * FROM cards WHERE name=?", name)
        if row is None:
            row = self.q1("SELECT * FROM cards WHERE slug=?", name)
        if row is None:
            raise GraphError(f"no card named {name!r}")
        return row

    def card_by_id(self, cid: int) -> sqlite3.Row:
        return self.q1("SELECT * FROM cards WHERE id=?", cid)

    def card_by_slug(self, slug: str):
        return self.q1("SELECT * FROM cards WHERE slug=?", slug)

    def name_taken(self, name: str) -> str | None:
        s = text.slug(name)
        for table in ("cards", "definitions"):
            row = self.q1(f"SELECT name FROM {table} WHERE name=? OR slug=?", name, s)
            if row:
                return f"{name!r} collides with existing {table[:-1]} {row['name']!r}"
        return None

    def insert_card(self, *, name, preamble, statement, nl, source, agent,
                    is_root=False, priority=0, refs="", after_root=None, milestone_of=None,
                    approved=True, witness="") -> int:
        """`after_root`: ladder stage, opens once that root is Proved (R1).
        `milestone_of`: blueprint milestone of that card (R2). `approved`: a root
        reaches the frontier only once approved (R4); see `cg approve`."""
        after_id = self.card(after_root)["id"] if after_root else None
        ms_id = self.card(milestone_of)["id"] if milestone_of else None
        with self.tx():
            if err := self.name_taken(name):
                raise GraphError(err)
            now = time.time()
            cur = self.conn.execute(
                "INSERT INTO cards(name, slug, preamble, statement, nl, source, is_root,"
                " priority, created_by, created_at, refs, after_root, milestone_of, approved_at, witness)"
                " VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                (name, text.slug(name), preamble, statement, nl, source,
                 int(is_root or bool(after_id)), priority, agent, now, refs, after_id, ms_id,
                 now if approved else None, witness))
            return cur.lastrowid

    def approve(self, name: str):
        self.conn.execute("UPDATE cards SET approved_at=? WHERE id=?", (time.time(), self.card(name)["id"]))

    def milestones(self, card_id: int) -> list[sqlite3.Row]:
        return self.q("SELECT * FROM cards WHERE milestone_of=? AND deprecated_at IS NULL ORDER BY id", card_id)

    def successors(self, root_id: int) -> list[sqlite3.Row]:
        return self.q("SELECT * FROM cards WHERE after_root=? AND deprecated_at IS NULL ORDER BY id", root_id)

    def root_state(self, card) -> str:
        """'live', 'awaiting approval' or 'locked (after X)' for a root card."""
        if card["approved_at"] is None:
            return "awaiting approval"
        if card["after_root"]:
            prev = self.card_by_id(card["after_root"])
            if prev["status"] != "Proved":
                return f"locked until {prev['name']} is proved"
        return "live"

    def insert_definition(self, *, name, code, nl, agent) -> int:
        with self.tx():
            if err := self.name_taken(name):
                raise GraphError(err)
            cur = self.conn.execute(
                "INSERT INTO definitions(name, slug, code, nl, created_by, created_at)"
                " VALUES (?,?,?,?,?,?)",
                (name, text.slug(name), code, nl, agent, time.time()))
            return cur.lastrowid

    def definition_by_slug(self, slug: str):
        return self.q1("SELECT * FROM definitions WHERE slug=?", slug)

    def definition(self, name: str):
        row = self.q1("SELECT * FROM definitions WHERE name=? OR slug=?", name, name)
        if row is None:
            raise GraphError(f"no definition named {name!r}")
        return row

    def deprecate(self, name: str, reason: str, replaced_by: str | None = None):
        card = self.card(name)
        rep = self.card(replaced_by)["id"] if replaced_by else None
        self.conn.execute(
            "UPDATE cards SET deprecated_at=?, deprecated_reason=?, replaced_by=? WHERE id=?",
            (time.time(), reason, rep, card["id"]))

    def set_priority(self, name: str, priority: int):
        self.conn.execute("UPDATE cards SET priority=? WHERE id=?", (priority, self.card(name)["id"]))

    def set_refs(self, name: str, refs: str):
        self.conn.execute("UPDATE cards SET refs=? WHERE id=?", (refs, self.card(name)["id"]))

    def ancestors(self, card_id: int) -> list[int]:
        """Cards whose accepted sketches (transitively) import this one, nearest first."""
        seen, order, queue = {card_id}, [], deque([card_id])
        while queue:
            cid = queue.popleft()
            for r in self.q("SELECT DISTINCT s.card_id FROM sub_children sc JOIN submissions s"
                            " ON s.id=sc.submission_id WHERE sc.card_id=? AND s.kind='prove'"
                            " AND s.status IN ('ACCEPTED','SKETCH_ACCEPTED')", cid):
                if r["card_id"] not in seen:
                    seen.add(r["card_id"]); order.append(r["card_id"]); queue.append(r["card_id"])
        return order

    def refs_for(self, name: str) -> list[tuple[str, str]]:
        """(card name, refs dir) for the card and every ancestor that has references."""
        card = self.card(name)
        out = []
        for cid in [card["id"], *self.ancestors(card["id"])]:
            c = self.card_by_id(cid)
            if c["refs"]:
                out.append((c["name"], c["refs"]))
        return out

    def set_root(self, name: str, is_root: bool = True):
        self.conn.execute("UPDATE cards SET is_root=? WHERE id=?", (int(is_root), self.card(name)["id"]))

    # ----------------------------------------------------------- submissions
    def new_submission(self, card_id, agent, kind, source, explanation, author=None) -> int:
        """`author` is who wrote the proof, when that isn't the submitting agent."""
        author = author if author and author != agent else None
        cur = self.conn.execute(
            "INSERT INTO submissions(card_id, agent, kind, source, explanation, created_at, author)"
            " VALUES (?,?,?,?,?,?,?)", (card_id, agent, kind, source, explanation, time.time(), author))
        return cur.lastrowid

    def finish_submission(self, sid: int, status: str, message: str,
                          children: list[int] = ()) -> list[str]:
        """Record a verdict. On acceptance, store DAG edges and propagate
        Proved/Disproved status. Returns names of cards that became Proved."""
        with self.tx():
            self.conn.execute(
                "UPDATE submissions SET status=?, message=?, finished_at=? WHERE id=?",
                (status, message, time.time(), sid))
            if status not in ACCEPTED:
                return []
            for c in children:
                self.conn.execute("INSERT OR IGNORE INTO sub_children VALUES (?,?)", (sid, c))
            sub = self.q1("SELECT * FROM submissions WHERE id=?", sid)
            card = self.card_by_id(sub["card_id"])
            self.conn.execute("DELETE FROM claims WHERE card_id=?", (card["id"],))
            if sub["kind"] == "disprove":
                new = "Conflict" if card["status"] == "Proved" else "Disproved"
                self.conn.execute("UPDATE cards SET status=? WHERE id=?", (new, card["id"]))
                if new == "Conflict":
                    self._post("cardgraph", card["id"],
                               f"CONFLICT: {card['name']} is both proved and disproved. "
                               "Lean or a definition is inconsistent; stop and investigate.")
                return []
            return self._propagate([card["id"]])

    def _resolved(self, card_id: int) -> bool:
        """True if some accepted proof of the card has all children Proved."""
        for sub in self.q("SELECT id FROM submissions WHERE card_id=? AND kind='prove'"
                          " AND status IN ('ACCEPTED','SKETCH_ACCEPTED')", card_id):
            open_children = self.q1(
                "SELECT COUNT(*) AS n FROM sub_children sc JOIN cards c ON c.id=sc.card_id"
                " WHERE sc.submission_id=? AND c.status!='Proved'", sub["id"])["n"]
            if open_children == 0:
                return True
        return False

    def _propagate(self, start: list[int]) -> list[str]:
        newly: list[str] = []
        queue = deque(start)
        while queue:
            cid = queue.popleft()
            card = self.card_by_id(cid)
            if card["status"] != "Open" or not self._resolved(cid):
                continue
            self.conn.execute("UPDATE cards SET status='Proved', proved_at=? WHERE id=?",
                              (time.time(), cid))
            newly.append(card["name"])
            for p in self.q("SELECT DISTINCT s.card_id FROM sub_children sc"
                            " JOIN submissions s ON s.id=sc.submission_id"
                            " WHERE sc.card_id=? AND s.status IN ('ACCEPTED','SKETCH_ACCEPTED')"
                            " AND s.kind='prove'", cid):
                queue.append(p["card_id"])
        return newly

    def children_of(self, card_id: int) -> list[int]:
        """Child cards across all accepted sketches of a card."""
        return [r["card_id"] for r in self.q(
            "SELECT DISTINCT sc.card_id FROM sub_children sc JOIN submissions s"
            " ON s.id=sc.submission_id WHERE s.card_id=? AND s.kind='prove'"
            " AND s.status IN ('ACCEPTED','SKETCH_ACCEPTED')", card_id)]

    def reaches(self, start: int, target: int) -> bool:
        """Is `target` reachable from `start` along sketch edges?"""
        seen, queue = {start}, deque([start])
        while queue:
            cid = queue.popleft()
            if cid == target:
                return True
            for ch in self.children_of(cid):
                if ch not in seen:
                    seen.add(ch); queue.append(ch)
        return False

    def sketches(self, card_id: int) -> list[dict]:
        out = []
        for s in self.q("SELECT * FROM submissions WHERE card_id=? AND kind='prove'"
                        " AND status IN ('ACCEPTED','SKETCH_ACCEPTED') ORDER BY id", card_id):
            kids = self.q("SELECT c.* FROM sub_children sc JOIN cards c ON c.id=sc.card_id"
                          " WHERE sc.submission_id=? ORDER BY c.name", s["id"])
            dead = any(k["status"] in ("Disproved", "Conflict") or k["deprecated_at"] for k in kids)
            out.append({"submission": s, "children": kids, "dead": dead})
        return out

    # -------------------------------------------------------------- frontier
    def roots(self, include_inactive=False) -> list[sqlite3.Row]:
        """Root cards agents may work toward: approved, and not a ladder stage whose
        predecessor is still unproved. include_inactive=True lists all of them."""
        rows = self.q("SELECT * FROM cards WHERE is_root=1 AND deprecated_at IS NULL"
                      " ORDER BY priority DESC, id")
        return rows if include_inactive else [r for r in rows if self.root_state(r) == "live"]

    def frontier(self, root: str | None = None, include_flagged=False,
                 include_claimed=False) -> list[dict]:
        """Open leaves under the root(s): Open cards with no live sketch."""
        starts = [self.card(root)] if root else self.roots()
        now = time.time()
        seen: set[int] = set()
        out: list[dict] = []
        queue = deque((c["id"], 0) for c in starts)
        while queue:
            cid, depth = queue.popleft()
            if cid in seen:
                continue
            seen.add(cid)
            card = self.card_by_id(cid)
            if card["status"] != "Open" or card["deprecated_at"]:
                continue
            # Milestones are workable from the start, in parallel, before any sketch exists (R2).
            for m in self.milestones(cid):
                queue.append((m["id"], depth + 1))
            live = [s for s in self.sketches(cid) if not s["dead"]]
            if live:
                for s in live:
                    for k in s["children"]:
                        queue.append((k["id"], depth + 1))
                continue
            claim = self.q1("SELECT * FROM claims WHERE card_id=? AND expires_at>?", cid, now)
            # A pending escalation reserves its card, except while the escalation model is
            # at its usage limit: then default-model agents may keep working on the card.
            esc = self.q1("SELECT id, status FROM escalations WHERE card_id=? AND (status='running'"
                          " OR (status='pending' AND COALESCE((SELECT CAST(value AS REAL) FROM meta"
                          " WHERE key='escalation_blocked_until'), 0) <= ?))", cid, now)
            ok, flag = self.review_counts(cid)
            if flag and not include_flagged:
                continue
            if (claim or esc) and not include_claimed:   # an escalated card is reserved
                continue
            out.append({"card": card, "depth": depth, "claim": claim, "escalation": esc,
                        "reviews_ok": ok, "reviews_flag": flag,
                        "attempts": self.q1("SELECT COUNT(*) AS n FROM submissions"
                                            " WHERE card_id=?", cid)["n"]})
        out.sort(key=lambda d: (-d["card"]["priority"], d["reviews_ok"] == 0, d["depth"]))
        return out

    def needed_ids(self) -> set[int]:
        """Open cards some live root still needs: reachable from a live Open root through
        Open cards, along live sketches and milestones (R8). Work on anything else is wasted."""
        seen: set[int] = set()
        queue = deque(r["id"] for r in self.roots() if r["status"] == "Open")
        while queue:
            cid = queue.popleft()
            if cid in seen:
                continue
            card = self.card_by_id(cid)
            if card["status"] != "Open" or card["deprecated_at"]:
                continue
            seen.add(cid)
            queue.extend(m["id"] for m in self.milestones(cid))
            for sk in self.sketches(cid):
                if not sk["dead"]:
                    queue.extend(k["id"] for k in sk["children"])
        return seen

    # ------------------------------------------------------- claims/reviews
    def claim(self, name: str, agent: str, ttl: float, force=False):
        card = self.card(name)
        now = time.time()
        if not force and card["id"] not in self.needed_ids():
            raise GraphError(f"{card['name']} is not needed by any open root (it is {card['status']}, or every "
                             "path to a root runs through a card that is already proved); pick another card")
        with self.tx():
            cur = self.q1("SELECT * FROM claims WHERE card_id=? AND expires_at>?", card["id"], now)
            if cur and cur["agent"] != agent and not force:
                left = int(cur["expires_at"] - now)
                raise GraphError(f"{name} is claimed by {cur['agent']} for another {left}s")
            # re-claiming your own card extends it without resetting when work started
            since = cur["claimed_at"] if cur and cur["agent"] == agent and cur["claimed_at"] else now
            self.conn.execute("INSERT OR REPLACE INTO claims(card_id, agent, expires_at, claimed_at)"
                              " VALUES (?,?,?,?)", (card["id"], agent, now + ttl, since))

    def _record_stalls(self, rows) -> int:
        """A claim given up while the card is still Open, with no accepted proof since it
        was taken, is a stall: evidence the card is hard (R5). Returns how many."""
        n, now = 0, time.time()
        for r in rows:
            card = self.card_by_id(r["card_id"])
            if card["status"] != "Open" or card["deprecated_at"]:
                continue
            since = r["claimed_at"] or 0
            progressed = self.q1("SELECT 1 FROM submissions WHERE card_id=? AND created_at>=? AND status IN"
                                 " ('ACCEPTED','SKETCH_ACCEPTED')", r["card_id"], since)
            if not progressed:
                self.conn.execute("INSERT INTO stalls(card_id, agent, claimed_at, released_at) VALUES (?,?,?,?)",
                                  (r["card_id"], r["agent"], r["claimed_at"], now))
                n += 1
        return n

    def release(self, name: str, agent: str) -> int:
        cid = self.card(name)["id"]
        rows = self.q("SELECT * FROM claims WHERE card_id=? AND agent=?", cid, agent)
        stalls = self._record_stalls(rows)
        self.conn.execute("DELETE FROM claims WHERE card_id=? AND agent=?", (cid, agent))
        return stalls

    def release_all(self, agent: str) -> int:
        """Drop every claim an agent holds (the launcher calls this after each
        session, so a session killed by a usage limit never strands a lease).
        Claims given up without progress are recorded as stalls."""
        rows = self.q("SELECT * FROM claims WHERE agent=?", agent)
        self._record_stalls(rows)
        return self.conn.execute("DELETE FROM claims WHERE agent=?", (agent,)).rowcount

    def record_check(self, card_id: int, agent: str, ok: bool):
        self.conn.execute("INSERT INTO checks(card_id, agent, ok, created_at) VALUES (?,?,?,?)",
                          (card_id, agent, int(ok), time.time()))

    def difficulty(self, card_id: int) -> dict:
        """Evidence that a card is hard: failed verifications, stalled claims, failed checks."""
        one = lambda sql: self.q1(sql, card_id)["n"]
        return {
            "failed_verifications": one("SELECT COUNT(*) AS n FROM submissions WHERE card_id=? AND status IN"
                                        " ('CE','WA','SORRY','FAILED')"),
            "stalls": one("SELECT COUNT(*) AS n FROM stalls WHERE card_id=?"),
            "failed_checks": one("SELECT COUNT(*) AS n FROM checks WHERE card_id=? AND ok=0"),
        }

    def set_guide(self, name: str, guide: str):
        self.conn.execute("UPDATE cards SET guide=? WHERE id=?", (guide, self.card(name)["id"]))

    def abandon_stale_pending(self, older_than_s: float) -> list[int]:
        """Mark PENDING submissions whose verifier process died as ERROR."""
        cutoff = time.time() - older_than_s
        ids = [r["id"] for r in self.q("SELECT id FROM submissions WHERE status='PENDING'"
                                       " AND created_at<?", cutoff)]
        for sid in ids:
            self.conn.execute("UPDATE submissions SET status='ERROR', message=?, finished_at=?"
                              " WHERE id=?", ("abandoned: verifier process died before a verdict",
                                              time.time(), sid))
        return ids

    def review(self, name: str, agent: str, verdict: str, comment: str):
        if verdict not in ("ok", "flag"):
            raise GraphError("verdict must be ok or flag")
        card = self.card(name)
        if card["created_by"] == agent:
            raise GraphError("review someone else's card; self-review does not count")
        self.conn.execute("INSERT INTO reviews(card_id, agent, verdict, comment, created_at)"
                          " VALUES (?,?,?,?,?)", (card["id"], agent, verdict, comment, time.time()))

    def review_counts(self, card_id: int) -> tuple[int, int]:
        """Latest verdict per reviewer, counted."""
        rows = self.q("SELECT verdict FROM reviews r WHERE card_id=? AND id ="
                      " (SELECT MAX(id) FROM reviews WHERE card_id=r.card_id AND agent=r.agent)",
                      card_id)
        return (sum(r["verdict"] == "ok" for r in rows), sum(r["verdict"] == "flag" for r in rows))

    # --------------------------------------------------------------- posts
    def _post(self, agent, card_id, body):
        self.conn.execute("INSERT INTO posts(agent, card_id, body, created_at) VALUES (?,?,?,?)",
                          (agent, card_id, body, time.time()))

    def post(self, agent: str, body: str, card: str | None = None):
        self._post(agent, self.card(card)["id"] if card else None, body)

    def feed(self, since_id=0, limit=50, card: str | None = None):
        if card:
            return self.q("SELECT p.*, c.name AS card FROM posts p LEFT JOIN cards c ON c.id=p.card_id"
                          " WHERE p.id>? AND p.card_id=? ORDER BY p.id DESC LIMIT ?",
                          since_id, self.card(card)["id"], limit)[::-1]
        return self.q("SELECT p.*, c.name AS card FROM posts p LEFT JOIN cards c ON c.id=p.card_id"
                      " WHERE p.id>? ORDER BY p.id DESC LIMIT ?", since_id, limit)[::-1]

    # -------------------------------------------------------------- search
    def search(self, query: str, limit=30, include_deprecated=False):
        terms = query.split()
        where = " AND ".join("(name LIKE ? OR nl LIKE ? OR statement LIKE ?)" for _ in terms) or "1"
        args = [f"%{t}%" for t in terms for _ in range(3)]
        dep = "" if include_deprecated else " AND deprecated_at IS NULL"
        cards = self.q(f"SELECT * FROM cards WHERE {where}{dep} ORDER BY status='Proved' DESC,"
                       " id LIMIT ?", *args, limit)
        where_d = " AND ".join("(name LIKE ? OR nl LIKE ? OR code LIKE ?)" for _ in terms) or "1"
        defs = self.q(f"SELECT * FROM definitions WHERE {where_d}{dep} LIMIT ?", *args, limit)
        return cards, defs

    def stats(self) -> dict:
        r = {row["status"]: row["n"] for row in self.q(
            "SELECT status, COUNT(*) AS n FROM cards WHERE deprecated_at IS NULL GROUP BY status")}
        r["definitions"] = self.q1("SELECT COUNT(*) AS n FROM definitions")["n"]
        r["submissions"] = self.q1("SELECT COUNT(*) AS n FROM submissions")["n"]
        r["accepted"] = self.q1("SELECT COUNT(*) AS n FROM submissions WHERE status IN"
                                " ('ACCEPTED','SKETCH_ACCEPTED')")["n"]
        return r
