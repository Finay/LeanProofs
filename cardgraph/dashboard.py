"""Read-only live dashboard: `cg dashboard` serves the proof trees on a port.

One server can show several projects (runs): the current one, any given with
`--project DIR`, and every project directly under a `--scan DIR` (re-read on each
request, so a new run shows up without a restart). Every endpoint takes
`?project=ID` (the directory name); without it the first project is used.

GET /                 the page (dashboard.html)
GET /api/state        roots with their trees, agents, recent feed, stats, plus a summary of every project
GET /api/card?name=X  full detail for one card
GET /api/note?id=N    one discovery note with its referee reports, links and experiments

Opens each database read-only per request, so it never blocks or alters a
swarm. Agent state is derived from the swarm's log files and claims.
"""

from __future__ import annotations

import dataclasses
import json
import os
import re
import sqlite3
import time
from datetime import datetime
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, urlparse

from .lean_project import Config

PAGE = Path(__file__).resolve().parent / "dashboard.html"
STAMP_RE = re.compile(r"^\[(\d{4}-\d\d-\d\dT[\d:]+)[^\]]*\] (.*)$")


def _ro(cfg: Config) -> sqlite3.Connection:
    conn = sqlite3.connect(f"file:{cfg.db_path}?mode=ro", uri=True, timeout=10)
    conn.row_factory = sqlite3.Row
    return conn


def _first_line(s: str) -> str:
    for line in (s or "").strip().splitlines():
        if line.strip():
            return line.strip()
    return ""


def _card_escalation(conn, cid: int) -> dict | None:
    try:
        r = conn.execute("SELECT status, model, taken_by FROM escalations WHERE card_id=? AND status IN"
                         " ('pending','running') ORDER BY id DESC LIMIT 1", (cid,)).fetchone()
    except sqlite3.OperationalError:
        return None
    return dict(r) if r else None


def _tree(conn, root_id: int, now: float) -> tuple[dict, dict]:
    """Nested tree of live sketches. A card reached twice is emitted once and
    referenced afterwards ({"ref": id}). Returns (tree, counts)."""
    seen: set[int] = set()
    counts = {"total": 0, "Proved": 0, "Open": 0, "Disproved": 0, "Conflict": 0, "claimed": 0}

    def node(cid: int) -> dict:
        if cid in seen:
            return {"ref": cid}
        seen.add(cid)
        c = conn.execute("SELECT * FROM cards WHERE id=?", (cid,)).fetchone()
        counts["total"] += 1
        counts[c["status"]] = counts.get(c["status"], 0) + 1
        claim = conn.execute("SELECT agent, expires_at FROM claims WHERE card_id=? AND expires_at>?",
                             (cid, now)).fetchone()
        if claim and c["status"] == "Open":
            counts["claimed"] += 1
        rv = conn.execute(
            "SELECT verdict FROM reviews r WHERE card_id=? AND id=(SELECT MAX(id) FROM reviews"
            " WHERE card_id=r.card_id AND agent=r.agent)", (cid,)).fetchall()
        last = conn.execute("SELECT id, agent, status, created_at FROM submissions WHERE card_id=?"
                            " ORDER BY id DESC LIMIT 1", (cid,)).fetchone()
        n_att = conn.execute("SELECT COUNT(*) FROM submissions WHERE card_id=?", (cid,)).fetchone()[0]
        sketches = []
        for s in conn.execute("SELECT id, agent FROM submissions WHERE card_id=? AND kind='prove'"
                              " AND status IN ('ACCEPTED','SKETCH_ACCEPTED') ORDER BY id", (cid,)):
            kids = conn.execute("SELECT c.id, c.status, c.deprecated_at FROM sub_children sc JOIN cards c"
                                " ON c.id=sc.card_id WHERE sc.submission_id=? ORDER BY c.name",
                                (s["id"],)).fetchall()
            dead = any(k["status"] in ("Disproved", "Conflict") or k["deprecated_at"] for k in kids)
            if not kids:
                continue  # direct proof: no edges to draw
            sketches.append({"id": s["id"], "agent": s["agent"], "dead": dead,
                             "children": [node(k["id"]) for k in kids]})
        return {
            "id": cid, "name": c["name"], "status": c["status"],
            "deprecated": bool(c["deprecated_at"]), "nl": _first_line(c["nl"]),
            "escalation": _card_escalation(conn, cid),
            "claim": {"agent": claim["agent"], "left": int(claim["expires_at"] - now)} if claim else None,
            "reviews": {"ok": sum(r["verdict"] == "ok" for r in rv),
                        "flag": sum(r["verdict"] == "flag" for r in rv)},
            "attempts": n_att,
            "last": dict(last) if last else None,
            "proved_at": c["proved_at"], "created_by": c["created_by"], "created_at": c["created_at"],
            "sketches": sketches,
        }

    return node(root_id), counts


def _agents(cfg: Config, conn, now: float) -> list[dict]:
    logs = sorted((cfg.state / "logs").glob("agent-*.log"),
                  key=lambda p: int(re.sub(r"\D", "", p.stem) or 0))
    pids = []
    pidfile = cfg.state / "swarm.pids"
    if pidfile.exists():
        pids = [int(x) for x in pidfile.read_text().split() if x.strip().isdigit()]
    alive = {p for p in pids if Path(f"/proc/{p}").exists()}
    roles, ended = [], False
    try:
        run = json.loads((cfg.state / "run.json").read_text())
        roles, ended = run.get("roles") or [], bool(run.get("ended"))
    except (OSError, ValueError):
        pass
    out = []
    for i, log in enumerate(logs):
        name = log.stem
        state, since, detail = "idle", None, ""
        try:
            with open(log, "rb") as fh:
                fh.seek(max(0, os.path.getsize(log) - 20000))
                tail = fh.read().decode(errors="replace").splitlines()
        except OSError:
            tail = []
        for line in tail:
            m = STAMP_RE.match(line)
            if not m:
                continue
            ts = datetime.fromisoformat(m.group(1)).timestamp()
            msg = m.group(2)
            if msg.startswith("session start"):
                state, since, detail = "working", ts, ""
            elif msg.startswith("session end"):
                state, since, detail = "waiting", ts, msg
            elif msg.startswith("pausing"):
                secs = int(re.search(r"pausing (\d+)s", msg).group(1))
                state, since, detail = "paused", ts + secs, msg.split(": ", 1)[-1]
            elif "exiting" in msg:
                state, since, detail = "done", ts, "frontier empty"
        if state == "paused" and since and since < now:
            state = "waiting"
        if state != "done" and ((pids and i < len(pids) and pids[i] not in alive) or (ended and not alive)):
            state = "stopped"   # the run is over: its last log line no longer describes the agent
        claims = [r["name"] for r in conn.execute(
            "SELECT c.name FROM claims cl JOIN cards c ON c.id=cl.card_id WHERE cl.agent=? AND"
            " cl.expires_at>?", (name, now))]
        # credit goes to whoever wrote the proof (author), falling back to the submitter
        subs = conn.execute("SELECT COUNT(*) AS n, SUM(status IN ('ACCEPTED','SKETCH_ACCEPTED')) AS ok"
                            " FROM submissions WHERE COALESCE(author, agent)=?", (name,)).fetchone()
        esc = None
        try:
            esc = conn.execute("SELECT c.name AS card, e.model FROM escalations e JOIN cards c ON"
                               " c.id=e.card_id WHERE e.status='running' AND e.taken_by=?", (name,)).fetchone()
        except sqlite3.OperationalError:
            pass
        role = roles[i] if i < len(roles) else ""
        out.append({"name": name, "role": role, "state": state, "since": since, "detail": detail,
                    "escalation": dict(esc) if esc else None,
                    "claims": claims, "submissions": subs["n"], "accepted": subs["ok"] or 0})
    return out


def _tokens(cfg: Config, conn) -> dict:
    """Current (or last) run's usage against its cap, plus per-agent and per-problem totals."""
    from . import usage
    run = None
    p = cfg.state / "run.json"
    if p.exists():
        try:
            run = json.loads(p.read_text())
        except (OSError, json.JSONDecodeError):
            run = None
    rid = run["run"] if run else None
    return {
        "run": run,
        "run_used": usage.run_total(conn, rid) if rid else 0,
        "agents_run": {r["agent"]: r for r in usage.by_agent(conn, rid)} if rid else {},
        "agents_all": {r["agent"]: r for r in usage.by_agent(conn)},
        "roots_all": {(r["root"] or ""): r for r in usage.by_root(conn)},
        "roots_run": {(r["root"] or ""): r for r in usage.by_root(conn, rid)} if rid else {},
        "models_run": usage.by_model(conn, rid) if rid else [],
        "models_all": usage.by_model(conn),
    }


def _escalations(conn) -> list[dict]:
    try:
        return [dict(r) for r in conn.execute(
            "SELECT e.id, c.name AS card, e.status, e.model, e.requested_by, e.taken_by, e.reason,"
            " e.outcome, e.created_at, e.taken_at, e.finished_at FROM escalations e"
            " JOIN cards c ON c.id=e.card_id ORDER BY e.id DESC LIMIT 20")]
    except sqlite3.OperationalError:   # database from before escalations existed
        return []


def _discovery(conn) -> dict | None:
    """Discovery-mode data: briefs, notes with their referee tallies on the current revision,
    and recent referee reports. None for projects without notes or briefs."""
    try:
        if not conn.execute("SELECT 1 FROM notes UNION ALL SELECT 1 FROM briefs LIMIT 1").fetchone():
            return None
    except sqlite3.OperationalError:   # database from before the discovery layer
        return None
    spent = {r["brief_id"]: r["n"] for r in conn.execute(
        "SELECT brief_id, SUM(input_tokens + cache_creation_tokens + cache_read_tokens + output_tokens) AS n"
        " FROM sessions WHERE brief_id IS NOT NULL GROUP BY brief_id")}
    briefs = [dict(b, spent=spent.get(b["id"], 0)) for b in conn.execute(
        "SELECT id, title, forecast, token_budget, status, taken_by, author, created_at, closed_at, outcome"
        " FROM briefs ORDER BY id")]
    notes = [dict(n) for n in conn.execute(
        "SELECT n.id, n.kind, n.title, n.status, n.revision, n.author, n.brief_id, n.created_at, n.updated_at,"
        " (SELECT COUNT(*) FROM referee_reports r WHERE r.note_id=n.id AND r.revision=n.revision AND r.verdict='pass') AS passes,"
        " (SELECT COUNT(*) FROM referee_reports r WHERE r.note_id=n.id AND r.revision=n.revision AND r.verdict='gap') AS gaps,"
        " (SELECT COUNT(*) FROM referee_reports r WHERE r.note_id=n.id AND r.revision=n.revision AND r.verdict='fatal') AS fatals,"
        " (SELECT COUNT(*) FROM experiments e WHERE e.note_id=n.id) AS experiments"
        " FROM notes n ORDER BY n.id")]
    reports = [dict(r) for r in conn.execute(
        "SELECT r.id, r.note_id, r.revision, r.referee, r.joint, r.verdict, r.created_at, n.title"
        " FROM referee_reports r JOIN notes n ON n.id=r.note_id ORDER BY r.id DESC LIMIT 40")]
    n_exp = conn.execute("SELECT COUNT(*) FROM experiments").fetchone()[0]
    return {"briefs": briefs, "notes": notes, "reports": reports, "experiments": n_exp}


def note_detail(cfg: Config, nid: int) -> dict | None:
    conn = _ro(cfg)
    try:
        n = conn.execute("SELECT * FROM notes WHERE id=?", (nid,)).fetchone()
        if not n:
            return None
        reports = [dict(r) for r in conn.execute(
            "SELECT referee, revision, joint, verdict, body, created_at FROM referee_reports WHERE note_id=?"
            " ORDER BY id", (nid,))]
        links = [dict(r) for r in conn.execute("SELECT kind, target FROM note_links WHERE note_id=?", (nid,))]
        exps = [dict(r) for r in conn.execute(
            "SELECT id, agent, exit_code, wall_s, substr(stdout, -600) AS tail, created_at FROM experiments"
            " WHERE note_id=? ORDER BY id", (nid,))]
        brief = conn.execute("SELECT id, title FROM briefs WHERE id=?", (n["brief_id"],)).fetchone() \
            if n["brief_id"] else None
        return dict(n, reports=reports, links=links, experiments=exps, brief=dict(brief) if brief else None)
    finally:
        conn.close()


def state(cfg: Config) -> dict:
    now = time.time()
    conn = _ro(cfg)
    try:
        roots = []
        for r in conn.execute("SELECT id, name, status, created_at FROM cards WHERE is_root=1"
                              " AND deprecated_at IS NULL ORDER BY (status='Open') DESC, id DESC"):
            tree, counts = _tree(conn, r["id"], now)
            roots.append({"id": r["id"], "name": r["name"], "status": r["status"],
                          "counts": counts, "tree": tree})
        feed = [dict(p) for p in conn.execute(
            "SELECT p.id, p.agent, p.body, p.created_at, c.name AS card FROM posts p LEFT JOIN cards c"
            " ON c.id=p.card_id ORDER BY p.id DESC LIMIT 40")]
        recent = [dict(s) for s in conn.execute(
            "SELECT s.id, s.agent, s.author, s.status, s.kind, s.created_at, s.finished_at, c.name AS card"
            " FROM submissions s JOIN cards c ON c.id=s.card_id ORDER BY s.id DESC LIMIT 25")]
        return {"now": now, "roots": roots, "agents": _agents(cfg, conn, now),
                "feed": feed, "submissions": recent, "tokens": _tokens(cfg, conn),
                "escalations": _escalations(conn), "discovery": _discovery(conn)}
    finally:
        conn.close()


def card_detail(cfg: Config, name: str) -> dict | None:
    conn = _ro(cfg)
    try:
        c = conn.execute("SELECT * FROM cards WHERE name=?", (name,)).fetchone()
        if not c:
            return None
        subs = [dict(s) for s in conn.execute(
            "SELECT id, agent, author, kind, status, substr(message,1,400) AS message, created_at FROM submissions"
            " WHERE card_id=? ORDER BY id DESC LIMIT 30", (c["id"],))]
        reviews = [dict(r) for r in conn.execute(
            "SELECT agent, verdict, comment, created_at FROM reviews WHERE card_id=? ORDER BY id", (c["id"],))]
        posts = [dict(p) for p in conn.execute(
            "SELECT agent, body, created_at FROM posts WHERE card_id=? ORDER BY id DESC LIMIT 20", (c["id"],))]
        parents = [r["name"] for r in conn.execute(
            "SELECT DISTINCT c.name FROM sub_children sc JOIN submissions s ON s.id=sc.submission_id"
            " JOIN cards c ON c.id=s.card_id WHERE sc.card_id=? AND s.status IN"
            " ('ACCEPTED','SKETCH_ACCEPTED')", (c["id"],))]
        metrics = None
        if c["is_root"]:
            from . import metrics as m_
            from .graph import Graph
            try:
                metrics = m_.root_metrics(Graph(conn), c["name"])
            except Exception as e:   # never break the detail panel over metrics
                metrics = {"error": str(e)}
        return {"metrics": metrics, "guide": c["guide"] if "guide" in c.keys() else "",
                "name": c["name"], "status": c["status"], "nl": c["nl"], "source": c["source"],
                "preamble": c["preamble"], "statement": c["statement"], "created_by": c["created_by"],
                "deprecated_reason": c["deprecated_reason"], "submissions": subs, "reviews": reviews,
                "posts": posts, "parents": parents, "module": f"Theorems.Thm_{c['slug']}"}
    finally:
        conn.close()


class Projects:
    """The projects one dashboard serves: explicit directories plus every project under the scan dirs."""

    def __init__(self, dirs: list[Path], scans: list[Path]):
        self.dirs = [Path(d).expanduser().resolve() for d in dirs]
        self.scans = [Path(d).expanduser().resolve() for d in scans]

    def all(self) -> dict[str, Config]:
        found: list[Path] = []
        for d in self.dirs:
            if (d / "cg.json").exists() and d not in found:
                found.append(d)
        for sc in self.scans:
            try:
                kids = sorted(sc.iterdir())
            except OSError:
                kids = []
            for d in kids:
                if d.is_dir() and (d / "cg.json").exists() and d.resolve() not in found:
                    found.append(d.resolve())
        out: dict[str, Config] = {}
        for d in found:
            pid, i = d.name, 2
            while pid in out:
                pid, i = f"{d.name}-{i}", i + 1
            try:
                out[pid] = load_config(d)
            except (OSError, ValueError, TypeError):
                continue
        return out


def load_config(d: Path) -> Config:
    """Config for the project at `d`, ignoring CG_ROOT and any keys this version does not know."""
    data = json.loads((d / "cg.json").read_text())
    known = {f.name for f in dataclasses.fields(Config)}
    return Config(root=d.resolve(), **{k: v for k, v in data.items() if k in known and k != "root"})


def project_summary(pid: str, cfg: Config, now: float) -> dict:
    """What the run switcher shows: run window, whether agents are alive, and the roots' statuses."""
    run = None
    try:
        run = json.loads((cfg.state / "run.json").read_text())
    except (OSError, ValueError):
        pass
    alive = 0
    try:
        pids = [int(x) for x in (cfg.state / "swarm.pids").read_text().split() if x.strip().isdigit()]
        alive = sum(Path(f"/proc/{p}").exists() for p in pids)
    except OSError:
        pass
    roots, error = [], None
    try:
        conn = _ro(cfg)
        try:
            roots = [dict(r) for r in conn.execute(
                "SELECT name, status FROM cards WHERE is_root=1 AND deprecated_at IS NULL ORDER BY id")]
        finally:
            conn.close()
    except sqlite3.Error as e:
        error = str(e)
    live = bool(alive) and not (run or {}).get("ended")
    keep = ("run", "started", "deadline", "ended", "end_reason", "agents")
    return {"id": pid, "live": live, "alive": alive, "roots": roots, "error": error,
            "run": {k: run.get(k) for k in keep} if run else None}


def summaries(projects: dict[str, Config], now: float) -> list[dict]:
    out = [project_summary(pid, cfg, now) for pid, cfg in projects.items()]
    # live runs first, then the most recently started
    out.sort(key=lambda p: (not p["live"], -((p["run"] or {}).get("started") or 0), p["id"]))
    return out


def make_handler(projects: Projects):
    class Handler(BaseHTTPRequestHandler):
        def _send(self, code: int, body: bytes, ctype: str):
            self.send_response(code)
            self.send_header("Content-Type", ctype)
            self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def do_GET(self):
            url = urlparse(self.path)
            try:
                if url.path in ("/", "/index.html"):
                    self._send(200, PAGE.read_bytes(), "text/html; charset=utf-8")
                    return
                if not url.path.startswith("/api/"):
                    self._send(404, b"not found", "text/plain")
                    return
                all_ = projects.all()
                if not all_:
                    self._send(404, b'{"error":"no projects found"}', "application/json")
                    return
                want = parse_qs(url.query).get("project", [""])[0]
                if want and want not in all_:
                    self._send(404, b'{"error":"no such project"}', "application/json")
                    return
                now = time.time()
                order = summaries(all_, now) if url.path == "/api/state" else None
                pid = want or (order[0]["id"] if order else next(iter(all_)))
                cfg = all_[pid]
                if url.path == "/api/state":
                    d = state(cfg)
                    d["project"] = pid
                    d["projects"] = order
                    self._send(200, json.dumps(d).encode(), "application/json")
                elif url.path == "/api/card":
                    name = parse_qs(url.query).get("name", [""])[0]
                    d = card_detail(cfg, name)
                    if d is None:
                        self._send(404, b'{"error":"no such card"}', "application/json")
                    else:
                        self._send(200, json.dumps(d).encode(), "application/json")
                elif url.path == "/api/note":
                    try:
                        nid = int(parse_qs(url.query).get("id", ["0"])[0])
                    except ValueError:
                        nid = 0
                    d = note_detail(cfg, nid)
                    if d is None:
                        self._send(404, b'{"error":"no such note"}', "application/json")
                    else:
                        self._send(200, json.dumps(d).encode(), "application/json")
                else:
                    self._send(404, b"not found", "text/plain")
            except Exception as e:  # keep serving; surface the error to the page
                self._send(500, json.dumps({"error": str(e)}).encode(), "application/json")

        def log_message(self, *args):
            pass

    return Handler


def serve(projects: Projects, host: str, port: int):
    srv = ThreadingHTTPServer((host, port), make_handler(projects))
    n = len(projects.all())
    print(f"dashboard on http://{host}:{port}  ({n} project{'s' if n != 1 else ''}; read-only; Ctrl-C to stop)",
          flush=True)
    srv.serve_forever()
