"""Token accounting for swarm sessions.

`claude -p --output-format json` ends with one JSON "result" object carrying
`usage` (input, cache-creation, cache-read and output tokens), `total_cost_usd`,
`num_turns`, `is_error` and the session's final text in `result`.

Each session's tokens are attributed to the root problem(s) whose trees it
touched during the session (submissions, cards created, reviews, posts and
claims), split evenly. A session that touched nothing stays unattributed.

"Tokens" throughout means input + cache-creation + cache-read + output, i.e.
everything the model processed. Cache reads usually dominate.
"""

from __future__ import annotations

import json
import re
from datetime import datetime
from pathlib import Path
from dataclasses import dataclass

from .graph import Graph

TOKEN_FIELDS = ("input_tokens", "cache_creation_tokens", "cache_read_tokens", "output_tokens")


@dataclass
class SessionUsage:
    input_tokens: int = 0
    cache_creation_tokens: int = 0
    cache_read_tokens: int = 0
    output_tokens: int = 0
    cost_usd: float = 0.0
    num_turns: int = 0
    is_error: bool = False
    result: str = ""
    parsed: bool = False
    model: str = ""

    @property
    def total(self) -> int:
        return sum(getattr(self, f) for f in TOKEN_FIELDS)


def parse_session_output(text: str) -> SessionUsage:
    """Find the final `{"type": "result", ...}` object in a session's output.
    Tolerates stderr lines mixed in. Returns an unparsed SessionUsage (all
    zeros, result = raw text) if none is found, e.g. when the session crashed."""
    candidates = [text.strip()] + [ln.strip() for ln in reversed(text.splitlines())
                                   if ln.strip().startswith("{")]
    for c in candidates:
        try:
            d = json.loads(c)
        except (json.JSONDecodeError, ValueError):
            continue
        if isinstance(d, dict) and d.get("type") == "result":
            u = d.get("usage") or {}
            return SessionUsage(
                input_tokens=int(u.get("input_tokens") or 0),
                cache_creation_tokens=int(u.get("cache_creation_input_tokens") or 0),
                cache_read_tokens=int(u.get("cache_read_input_tokens") or 0),
                output_tokens=int(u.get("output_tokens") or 0),
                cost_usd=float(d.get("total_cost_usd") or 0),
                num_turns=int(d.get("num_turns") or 0),
                is_error=bool(d.get("is_error")),
                result=str(d.get("result") or "\n".join(d.get("errors") or [])),
                parsed=True, model=",".join(sorted((d.get("modelUsage") or {}).keys())))
    return SessionUsage(result=text.strip())


def roots_of(g: Graph, card_id: int) -> list[int]:
    ids = [card_id, *g.ancestors(card_id)]
    return [i for i in ids if g.card_by_id(i)["is_root"]]


def touched_cards(g: Graph, agent: str, start: float, end: float) -> set[int]:
    q = [
        ("SELECT card_id FROM submissions WHERE agent=? AND created_at BETWEEN ? AND ?", (agent, start, end)),
        ("SELECT id FROM cards WHERE created_by=? AND created_at BETWEEN ? AND ?", (agent, start, end)),
        ("SELECT card_id FROM reviews WHERE agent=? AND created_at BETWEEN ? AND ?", (agent, start, end)),
        ("SELECT card_id FROM posts WHERE agent=? AND card_id IS NOT NULL AND created_at BETWEEN ? AND ?",
         (agent, start, end)),
        ("SELECT card_id FROM claims WHERE agent=?", (agent,)),
    ]
    out: set[int] = set()
    for sql, args in q:
        out.update(r[0] for r in g.conn.execute(sql, args))
    return out


def record_session(g: Graph, *, run: str, agent: str, start: float, end: float, exit_code: int,
                   output: str) -> tuple[int, SessionUsage, list[str]]:
    """Store one session and its per-problem attribution. Returns (id, usage, root names)."""
    u = parse_session_output(output)
    roots: set[int] = set()
    for cid in touched_cards(g, agent, start, end):
        roots.update(roots_of(g, cid))
    with g.tx():
        cur = g.conn.execute(
            "INSERT INTO sessions(run, agent, started, ended, exit_code, input_tokens,"
            " cache_creation_tokens, cache_read_tokens, output_tokens, cost_usd, num_turns,"
            " is_error, parsed, model) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            (run, agent, start, end, exit_code, u.input_tokens, u.cache_creation_tokens,
             u.cache_read_tokens, u.output_tokens, u.cost_usd, u.num_turns, int(u.is_error),
             int(u.parsed), u.model))
        sid = cur.lastrowid
        for r in roots:
            g.conn.execute("INSERT INTO session_roots VALUES (?,?,?)", (sid, r, 1 / len(roots)))
    return sid, u, sorted(g.card_by_id(r)["name"] for r in roots)


TOTAL_SQL = ("input_tokens + cache_creation_tokens + cache_read_tokens + output_tokens")


def run_total(conn, run: str) -> int:
    return conn.execute(f"SELECT COALESCE(SUM({TOTAL_SQL}),0) FROM sessions WHERE run=?",
                        (run,)).fetchone()[0]


def by_agent(conn, run: str | None = None) -> list[dict]:
    where, args = ("WHERE run=?", (run,)) if run else ("", ())
    return [dict(r) for r in conn.execute(
        f"SELECT agent, COUNT(*) AS sessions, SUM({TOTAL_SQL}) AS tokens, SUM(output_tokens) AS output,"
        f" SUM(cost_usd) AS cost FROM sessions {where} GROUP BY agent ORDER BY agent", args)]


def by_root(conn, run: str | None = None) -> list[dict]:
    where, args = ("WHERE s.run=?", (run,)) if run else ("", ())
    rows = [dict(r) for r in conn.execute(
        f"SELECT c.name AS root, SUM(({TOTAL_SQL.replace('input_tokens', 's.input_tokens')}) * sr.share)"
        f" AS tokens, SUM(s.cost_usd * sr.share) AS cost FROM session_roots sr"
        f" JOIN sessions s ON s.id=sr.session_id JOIN cards c ON c.id=sr.root_id {where}"
        f" GROUP BY c.name ORDER BY tokens DESC", args)]
    un = conn.execute(
        f"SELECT COALESCE(SUM({TOTAL_SQL}),0), COALESCE(SUM(cost_usd),0) FROM sessions s {where}"
        f" {'AND' if where else 'WHERE'} NOT EXISTS (SELECT 1 FROM session_roots WHERE session_id=s.id)",
        args).fetchone()
    if un[0]:
        rows.append({"root": None, "tokens": un[0], "cost": un[1]})
    return rows


def fmt(n: float) -> str:
    n = float(n or 0)
    for unit, div in (("B", 1e9), ("M", 1e6), ("k", 1e3)):
        if abs(n) >= div:
            return f"{n / div:.1f}{unit}"
    return f"{int(n)}"


def parse_tokens(s: str) -> int:
    """'200M', '1.5B', '50k', '0' (= no cap) or a plain integer."""
    s = s.strip().lower().replace("_", "").replace(",", "")
    mult = {"k": 1e3, "m": 1e6, "b": 1e9, "g": 1e9}.get(s[-1:], 1)
    return int(float(s[:-1] if mult != 1 else s) * mult)


def by_model(conn, run: str | None = None) -> list[dict]:
    where, args = ("WHERE run=?", (run,)) if run else ("", ())
    return [dict(r) for r in conn.execute(
        f"SELECT CASE WHEN model='' THEN '(unknown)' ELSE model END AS model, COUNT(*) AS sessions,"
        f" SUM({TOTAL_SQL}) AS tokens, SUM(cost_usd) AS cost FROM sessions {where}"
        f" GROUP BY 1 ORDER BY tokens DESC", args)]


# ------------------------------------------------- import from local transcripts
AGENT_PROMPT_RE = re.compile(r'You are agent "(agent-\d+)"')
SOLVER_PROMPT_MARK = "agents/SOLVER.md"


def transcript_dir(root) -> "Path":
    """Where Claude Code keeps transcripts of sessions started in `root`."""
    return Path.home() / ".claude" / "projects" / re.sub(r"[^A-Za-z0-9]", "-", str(root))


def read_transcript(path) -> dict | None:
    """Summarise one Claude Code transcript (.jsonl) if it is a swarm agent session.
    Token counts are summed over distinct API responses (one transcript line per
    content block repeats the same message id and usage)."""
    first_user, start, end, responses = None, None, None, {}
    with open(path, errors="replace") as fh:
        for line in fh:
            try:
                d = json.loads(line)
            except json.JSONDecodeError:
                continue
            ts = d.get("timestamp")
            if ts:
                t = datetime.fromisoformat(ts.replace("Z", "+00:00")).timestamp()
                start = t if start is None else min(start, t)
                end = t if end is None else max(end, t)
            m = d.get("message") or {}
            if d.get("type") == "user" and first_user is None:
                c = m.get("content")
                first_user = c if isinstance(c, str) else " ".join(
                    (x.get("text") or "") for x in (c or []) if isinstance(x, dict))
            if d.get("type") == "assistant" and m.get("usage"):
                responses[m.get("id") or len(responses)] = (m["usage"], m.get("model") or "")
    if not first_user or SOLVER_PROMPT_MARK not in first_user or start is None:
        return None
    m = AGENT_PROMPT_RE.search(first_user)
    tot = lambda k: sum(int(u.get(k) or 0) for u, _ in responses.values())
    return {"session": Path(path).stem, "agent": m.group(1) if m else None, "start": start, "end": end,
            "input_tokens": tot("input_tokens"), "cache_creation_tokens": tot("cache_creation_input_tokens"),
            "cache_read_tokens": tot("cache_read_input_tokens"), "output_tokens": tot("output_tokens"),
            "responses": len(responses),
            "model": ",".join(sorted({mo for _, mo in responses.values() if mo}))}


def _writers(g: Graph, start: float, end: float, tables=("submissions", "reviews", "posts")) -> set[str]:
    who = {r[0] for t in tables
           for r in g.conn.execute(f"SELECT agent FROM {t} WHERE created_at BETWEEN ? AND ?", (start, end))}
    who.discard("cardgraph")
    return who


def _infer_agents(g: Graph, sessions: list[dict]) -> None:
    """Fill in `agent` for early sessions whose prompt didn't name it, using two facts:
    the agent that submitted a proof during a session ran it (if unique), and an agent
    runs one session at a time, so agents busy in an overlapping session are ruled out.
    Anything still ambiguous stays 'agent-?'."""
    overlap = lambda a, b: a["start"] < b["end"] and b["start"] < a["end"]
    unknown = [t for t in sessions if not t["agent"]]
    for t in unknown:
        subs = _writers(g, t["start"], t["end"], ("submissions",))
        if len(subs) == 1:
            t["agent"] = subs.pop()
    changed = True
    while changed:
        changed = False
        for t in (t for t in unknown if not t["agent"]):
            busy = {o["agent"] for o in sessions if o is not t and o["agent"] and overlap(o, t)}
            cand = _writers(g, t["start"], t["end"]) - busy
            if not cand:   # wrote nothing: any other agent active in the same run
                run_span = [o for o in sessions if o["run"] == t["run"]]
                lo, hi = min(o["start"] for o in run_span), max(o["end"] for o in run_span)
                cand = _writers(g, lo, hi) - busy
            if len(cand) == 1:
                t["agent"] = cand.pop(); changed = True
    for t in unknown:
        t["agent"] = t["agent"] or "agent-?"


def import_transcripts(g: Graph, directory, gap_s: float = 180, dry_run: bool = False) -> list[dict]:
    """Record token usage of swarm sessions found in Claude Code transcripts, skipping
    sessions already recorded. Sessions are grouped into runs by start-time gaps > gap_s.
    Cost isn't in transcripts, so imported sessions have cost 0."""
    have = {r[0] for r in g.conn.execute("SELECT transcript FROM sessions WHERE transcript IS NOT NULL")}
    found = [t for t in (read_transcript(f) for f in sorted(Path(directory).glob("*.jsonl"))) if t]
    found = sorted((t for t in found if t["session"] not in have), key=lambda t: t["start"])
    run, last = None, None
    for t in found:
        if last is None or t["start"] - last > gap_s:
            run = "imported-" + datetime.fromtimestamp(t["start"]).strftime("%Y%m%d-%H%M%S")
        last = t["start"]
        t["run"] = run
        t["agent_inferred"] = t["agent"] is None
    _infer_agents(g, found)
    out = []
    for t in found:
        run = t["run"]
        roots: set[int] = set()
        for cid in touched_cards(g, t["agent"], t["start"], t["end"]):
            roots.update(roots_of(g, cid))
        t["roots"] = sorted(g.card_by_id(r)["name"] for r in roots)
        out.append(t)
        if dry_run:
            continue
        with g.tx():
            cur = g.conn.execute(
                "INSERT INTO sessions(run, agent, started, ended, exit_code, input_tokens,"
                " cache_creation_tokens, cache_read_tokens, output_tokens, cost_usd, num_turns,"
                " is_error, parsed, model, transcript) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                (run, t["agent"], t["start"], t["end"], -1, t["input_tokens"], t["cache_creation_tokens"],
                 t["cache_read_tokens"], t["output_tokens"], 0.0, t["responses"], 0, 1, t["model"],
                 t["session"]))
            for r in roots:
                g.conn.execute("INSERT INTO session_roots VALUES (?,?,?)", (cur.lastrowid, r, 1 / len(roots)))
    return out
