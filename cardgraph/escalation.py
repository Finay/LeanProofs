"""Model escalation: run one session on a stronger model (default Fable) for a card
that the default model is stuck on.

Escalation is meant to be rare, so the rules are enforced here, not left to the agent:

request (an agent, `cg escalate CARD --reason ...`):
  * the card is Open and not deprecated;
  * it shows real difficulty: `escalation_min_failures` failed verifications, or
    `escalation_min_stalls` sessions that claimed and released it without progress, or
    `escalation_min_check_failures` failed `cg check` compiles of drafts for it;
  * no pending or running escalation for it, and fewer than `escalation_max_per_card`
    escalations so far;
  * a written reason saying what was tried and why it is stuck.
  An accepted request reserves the card: it leaves the frontier, so default-model
  agents stop spending tokens on it while it waits.

take (the swarm loop, before starting a session):
  granted only while usage remains, i.e. the run has used less than
  (1 - escalation_min_budget_frac) of its token cap, fewer than
  `escalation_max_per_run` escalations ran this run, and the escalation model is
  not blocked by its own usage limit.

finish (after the session): `used`, or back to `pending` if the session hit the
escalation model's own limit (the model is then blocked until the printed reset).
"""

from __future__ import annotations

import re
import time
from datetime import datetime

from .graph import Graph, GraphError
from .lean_project import Config
from .limits import LIMIT_RE, parse_reset
from .usage import run_total

FAILED_STATUSES = ("CE", "WA", "SORRY", "FAILED")
# e.g. "You've hit your Fable limit · resets 3:45pm" (model-specific, unlike the session limit)
MODEL_LIMIT_RE = re.compile(r"hit your (?:fable|opus|sonnet|haiku)[\w .-]* limit", re.I)
MIN_REASON_CHARS = 40


def failures(g: Graph, card_id: int) -> int:
    return g.q1(f"SELECT COUNT(*) AS n FROM submissions WHERE card_id=? AND status IN"
                f" ({','.join('?' * len(FAILED_STATUSES))})", card_id, *FAILED_STATUSES)["n"]


def eligible(g: Graph, cfg: Config, card_id: int) -> str | None:
    """Which difficulty signal (if any) makes this card eligible for escalation.
    Agents compile drafts with `cg check` and rarely submit failing proofs, so failed
    verifications alone almost never accumulate; stalls and failed checks do (R5)."""
    d = g.difficulty(card_id)
    if d["failed_verifications"] >= cfg.escalation_min_failures:
        return f"{d['failed_verifications']} failed verifications"
    if d["stalls"] >= cfg.escalation_min_stalls:
        return f"{d['stalls']} sessions gave it up without progress"
    if d["failed_checks"] >= cfg.escalation_min_check_failures:
        return f"{d['failed_checks']} failed compile checks"
    return None


def request(g: Graph, cfg: Config, *, card_name: str, agent: str, reason: str,
            force: bool = False) -> int:
    card = g.card(card_name)
    if card["status"] != "Open" or card["deprecated_at"]:
        raise GraphError(f"{card['name']} is {card['status']}{' and deprecated' if card['deprecated_at'] else ''};"
                         " only open cards can be escalated")
    if len(reason.strip()) < MIN_REASON_CHARS and not force:
        raise GraphError("give a real --reason: what you tried, where it fails, and why a stronger "
                         f"model would help (at least {MIN_REASON_CHARS} characters)")
    with g.tx():
        live = g.q1("SELECT id FROM escalations WHERE card_id=? AND status IN ('pending','running')",
                    card["id"])
        if live:
            raise GraphError(f"{card['name']} already has escalation #{live['id']} waiting or running")
        if not force:
            why = eligible(g, cfg, card["id"])
            if not why:
                d = g.difficulty(card["id"])
                raise GraphError(
                    f"not escalated: {card['name']} shows {d['failed_verifications']} failed verification(s), "
                    f"{d['stalls']} stalled session(s) and {d['failed_checks']} failed check(s); escalation needs "
                    f"{cfg.escalation_min_failures} failed verifications, {cfg.escalation_min_stalls} stalled "
                    f"sessions or {cfg.escalation_min_check_failures} failed checks. Keep working with the "
                    "default model, or split the card with a sketch, which is usually the better move.")
            done = g.q1("SELECT COUNT(*) AS n FROM escalations WHERE card_id=? AND status='used'",
                        card["id"])["n"]
            if done >= cfg.escalation_max_per_card:
                raise GraphError(f"not escalated: {card['name']} already had {done} escalated session(s). "
                                 "Split it into smaller cards with a sketch instead.")
        cur = g.conn.execute(
            "INSERT INTO escalations(card_id, requested_by, reason, model, created_at) VALUES (?,?,?,?,?)",
            (card["id"], agent, reason.strip(), cfg.escalation_model, time.time()))
        g.conn.execute("DELETE FROM claims WHERE card_id=?", (card["id"],))  # reserved for the escalation
    g._post(agent, card["id"], f"requested escalation to {cfg.escalation_model}: {reason.strip()}")
    return cur.lastrowid


def _get_meta(g: Graph, key: str) -> str | None:
    r = g.q1("SELECT value FROM meta WHERE key=?", key)
    return r["value"] if r else None


def _set_meta(g: Graph, key: str, value: str):
    g.conn.execute("INSERT OR REPLACE INTO meta VALUES (?,?)", (key, value))


def blocked_until(g: Graph) -> float:
    v = _get_meta(g, "escalation_blocked_until")
    return float(v) if v else 0.0


def denial(g: Graph, cfg: Config, run: str, token_cap: int) -> str | None:
    """Why no escalation may start now, or None if one may."""
    if blocked_until(g) > time.time():
        return f"{cfg.escalation_model} is at its usage limit until " \
               f"{datetime.fromtimestamp(blocked_until(g)):%a %H:%M}"
    if token_cap:
        used = run_total(g.conn, run)
        if used >= token_cap * (1 - cfg.escalation_min_budget_frac):
            return f"run has used {used:,} of {token_cap:,} tokens; escalation needs " \
                   f"{int(cfg.escalation_min_budget_frac * 100)}% of the cap left"
    n = g.q1("SELECT COUNT(*) AS n FROM escalations WHERE run=? AND status IN ('running','used')", run)["n"]
    if n >= cfg.escalation_max_per_run:
        return f"run already used {n} escalations (limit {cfg.escalation_max_per_run})"
    return None


def take(g: Graph, cfg: Config, *, agent: str, run: str, token_cap: int) -> dict | None:
    """Hand the oldest pending escalation to `agent`, if usage allows."""
    if denial(g, cfg, run, token_cap):
        return None
    with g.tx():
        e = g.q1("SELECT e.*, c.name AS card, c.status AS card_status, c.deprecated_at FROM escalations e"
                 " JOIN cards c ON c.id=e.card_id WHERE e.status='pending' ORDER BY e.id LIMIT 1")
        if not e:
            return None
        if e["card_status"] != "Open" or e["deprecated_at"]:
            g.conn.execute("UPDATE escalations SET status='cancelled', outcome=?, finished_at=? WHERE id=?",
                           (f"card became {e['card_status']} before it ran", time.time(), e["id"]))
            return None
        g.conn.execute("UPDATE escalations SET status='running', run=?, taken_by=?, taken_at=? WHERE id=?",
                       (run, agent, time.time(), e["id"]))
        g.conn.execute("INSERT OR REPLACE INTO claims(card_id, agent, expires_at, claimed_at) VALUES (?,?,?,?)",
                       (e["card_id"], agent, time.time() + 6 * 3600, time.time()))
    return {"id": e["id"], "card": e["card"], "reason": e["reason"], "model": e["model"],
            "requested_by": e["requested_by"]}


def finish(g: Graph, esc_id: int, output: str) -> str:
    """Close a running escalation after its session. Returns what happened."""
    e = g.q1("SELECT e.*, c.name AS card, c.status AS card_status FROM escalations e JOIN cards c"
             " ON c.id=e.card_id WHERE e.id=?", esc_id)
    if not e or e["status"] != "running":
        return "not running"
    tail = output[-4000:]
    if MODEL_LIMIT_RE.search(tail):
        reset = parse_reset(tail, datetime.now())
        until = reset.timestamp() if reset else time.time() + 3600
        _set_meta(g, "escalation_blocked_until", str(until))
        g.conn.execute("UPDATE escalations SET status='pending', taken_by=NULL, taken_at=NULL, run=NULL"
                       " WHERE id=?", (esc_id,))
        g.conn.execute("DELETE FROM claims WHERE card_id=?", (e["card_id"],))
        return f"model-limit: {e['model']} blocked until {datetime.fromtimestamp(until):%a %H:%M}; requeued"
    if LIMIT_RE.search(tail):
        # Cut off by the account-wide session/weekly limit, not the model's: the session
        # never really ran, so it doesn't count. Requeue; the loop pauses until the reset.
        g.conn.execute("UPDATE escalations SET status='pending', taken_by=NULL, taken_at=NULL, run=NULL"
                       " WHERE id=?", (esc_id,))
        g.conn.execute("DELETE FROM claims WHERE card_id=?", (e["card_id"],))
        return "requeued: the session hit the account usage limit"
    outcome = f"card is {e['card_status']} after the session"
    g.conn.execute("UPDATE escalations SET status='used', finished_at=?, outcome=? WHERE id=?",
                   (time.time(), outcome, esc_id))
    return f"used: {outcome}"


def reserved_card_ids(g: Graph) -> set[int]:
    return {r["card_id"] for r in g.q("SELECT card_id FROM escalations WHERE status IN ('pending','running')")}


def prompt_for(e: dict) -> str:
    """Prompt prefix for an escalated session. The stronger model is spent on judgment
    (planning, refereeing, distilling failures) as much as on proving (R5, R6)."""
    c = e["card"]
    return (f"ESCALATED SESSION. You are running on {e['model']} because the default model is stuck on "
            f"card {c}. {e['requested_by']} asked for this: \"{e['reason']}\". The card is already claimed "
            f"for you. Work only on {c}.\n"
            f"1. First read everything: `./cg show {c}`, `./cg refs {c}`, every failed attempt "
            f"(`./cg source ID --message`), the feed (`./cg feed --card {c}`) and any drafts in other agents' "
            f"scratch folders that mention it. Then write a short guide with `./cg guide {c} --file G.md`: the "
            "dead ends so far, why they fail, and what to try. Do this even if you go on to solve it; it is what "
            "the default-model agents will read next.\n"
            "2. Then make the move that helps most:\n"
            "   - prove it, if you can;\n"
            "   - or split it: publish genuinely easier lemma cards and submit a sketch, so the default model "
            "can finish the pieces;\n"
            "   - or referee it: if the statement is false, disprove it; if it is unfaithful to its source or "
            "needs a missing hypothesis, flag it (`./cg review ... flag`) and publish a corrected card;\n"
            "   - or, if a sibling sketch is the real problem, flag that and say why.\n"
            "Post what you did before you stop.\n")
