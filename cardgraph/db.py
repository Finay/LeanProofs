"""SQLite storage. One file shared by every agent; WAL mode plus a busy
timeout lets dozens of concurrent CLI processes read and write safely."""

from __future__ import annotations

import sqlite3
from pathlib import Path

SCHEMA = """
CREATE TABLE IF NOT EXISTS cards (
  id INTEGER PRIMARY KEY,
  name TEXT UNIQUE NOT NULL,
  slug TEXT UNIQUE NOT NULL,
  preamble TEXT NOT NULL,
  statement TEXT NOT NULL,
  nl TEXT NOT NULL,
  source TEXT NOT NULL DEFAULT '',
  status TEXT NOT NULL DEFAULT 'Open',      -- Open | Proved | Disproved | Conflict
  is_root INTEGER NOT NULL DEFAULT 0,
  priority INTEGER NOT NULL DEFAULT 0,
  created_by TEXT NOT NULL,
  created_at REAL NOT NULL,
  proved_at REAL,
  deprecated_at REAL,
  deprecated_reason TEXT,
  replaced_by INTEGER REFERENCES cards(id)
);
CREATE TABLE IF NOT EXISTS definitions (
  id INTEGER PRIMARY KEY,
  name TEXT UNIQUE NOT NULL,
  slug TEXT UNIQUE NOT NULL,
  code TEXT NOT NULL,
  nl TEXT NOT NULL,
  created_by TEXT NOT NULL,
  created_at REAL NOT NULL,
  deprecated_at REAL,
  deprecated_reason TEXT
);
CREATE TABLE IF NOT EXISTS submissions (
  id INTEGER PRIMARY KEY,
  card_id INTEGER NOT NULL REFERENCES cards(id),
  agent TEXT NOT NULL,
  kind TEXT NOT NULL,                        -- prove | disprove
  source TEXT NOT NULL,
  explanation TEXT NOT NULL DEFAULT '',
  status TEXT NOT NULL DEFAULT 'PENDING',    -- PENDING ACCEPTED SKETCH_ACCEPTED CE WA SORRY FAILED ERROR
  message TEXT NOT NULL DEFAULT '',
  created_at REAL NOT NULL,
  finished_at REAL
);
CREATE INDEX IF NOT EXISTS submissions_card ON submissions(card_id, status);
CREATE TABLE IF NOT EXISTS sub_children (
  submission_id INTEGER NOT NULL REFERENCES submissions(id),
  card_id INTEGER NOT NULL REFERENCES cards(id),
  PRIMARY KEY (submission_id, card_id)
);
CREATE INDEX IF NOT EXISTS sub_children_card ON sub_children(card_id);
CREATE TABLE IF NOT EXISTS claims (
  card_id INTEGER PRIMARY KEY REFERENCES cards(id),
  agent TEXT NOT NULL,
  expires_at REAL NOT NULL
);
CREATE TABLE IF NOT EXISTS reviews (
  id INTEGER PRIMARY KEY,
  card_id INTEGER NOT NULL REFERENCES cards(id),
  agent TEXT NOT NULL,
  verdict TEXT NOT NULL,                     -- ok | flag
  comment TEXT NOT NULL DEFAULT '',
  created_at REAL NOT NULL
);
CREATE TABLE IF NOT EXISTS sessions (           -- one row per `claude -p` agent session
  id INTEGER PRIMARY KEY,
  run TEXT NOT NULL,                             -- swarm run id (see .cg/run.json)
  agent TEXT NOT NULL,
  started REAL NOT NULL,
  ended REAL NOT NULL,
  exit_code INTEGER NOT NULL,
  input_tokens INTEGER NOT NULL DEFAULT 0,
  cache_creation_tokens INTEGER NOT NULL DEFAULT 0,
  cache_read_tokens INTEGER NOT NULL DEFAULT 0,
  output_tokens INTEGER NOT NULL DEFAULT 0,
  cost_usd REAL NOT NULL DEFAULT 0,              -- Claude Code's API-price estimate
  num_turns INTEGER NOT NULL DEFAULT 0,
  is_error INTEGER NOT NULL DEFAULT 0,
  parsed INTEGER NOT NULL DEFAULT 1              -- 0 if the session printed no usage JSON
);
CREATE INDEX IF NOT EXISTS sessions_run ON sessions(run, agent);
CREATE TABLE IF NOT EXISTS session_roots (       -- which problems a session's tokens count toward
  session_id INTEGER NOT NULL REFERENCES sessions(id),
  root_id INTEGER NOT NULL REFERENCES cards(id),
  share REAL NOT NULL,
  PRIMARY KEY (session_id, root_id)
);
CREATE TABLE IF NOT EXISTS escalations (        -- requests to run a card with a stronger model
  id INTEGER PRIMARY KEY,
  card_id INTEGER NOT NULL REFERENCES cards(id),
  requested_by TEXT NOT NULL,
  reason TEXT NOT NULL,
  model TEXT NOT NULL,
  status TEXT NOT NULL DEFAULT 'pending',        -- pending | running | used | cancelled
  created_at REAL NOT NULL,
  run TEXT,                                      -- run in which it was taken
  taken_by TEXT,
  taken_at REAL,
  finished_at REAL,
  outcome TEXT NOT NULL DEFAULT ''
);
CREATE TABLE IF NOT EXISTS meta (key TEXT PRIMARY KEY, value TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS stalls (             -- a claim released with no accepted proof (R5)
  id INTEGER PRIMARY KEY,
  card_id INTEGER NOT NULL REFERENCES cards(id),
  agent TEXT NOT NULL,
  claimed_at REAL,
  released_at REAL NOT NULL
);
CREATE INDEX IF NOT EXISTS stalls_card ON stalls(card_id);
CREATE TABLE IF NOT EXISTS checks (             -- `cg check` outcomes per card (R5)
  id INTEGER PRIMARY KEY,
  card_id INTEGER NOT NULL REFERENCES cards(id),
  agent TEXT NOT NULL,
  ok INTEGER NOT NULL,
  created_at REAL NOT NULL
);
CREATE INDEX IF NOT EXISTS checks_card ON checks(card_id, ok);
-- ----------------------------------------------------- discovery layer (docs/discovery-mode.md)
CREATE TABLE IF NOT EXISTS notes (              -- informal claims, arguments, evidence, dead ends
  id INTEGER PRIMARY KEY,
  kind TEXT NOT NULL,                            -- idea | conjecture | lemma-sketch | proof-sketch | counterexample | dead-end | survey
  title TEXT NOT NULL,
  body TEXT NOT NULL,
  status TEXT NOT NULL DEFAULT 'open',           -- open | supported | refereed | refuted | superseded | promoted
  revision INTEGER NOT NULL DEFAULT 1,
  author TEXT NOT NULL,
  brief_id INTEGER REFERENCES briefs(id),
  created_at REAL NOT NULL,
  updated_at REAL NOT NULL,
  status_reason TEXT NOT NULL DEFAULT ''
);
CREATE TABLE IF NOT EXISTS note_history (       -- every earlier revision of a note
  note_id INTEGER NOT NULL REFERENCES notes(id),
  revision INTEGER NOT NULL,
  title TEXT NOT NULL,
  body TEXT NOT NULL,
  author TEXT NOT NULL,
  at REAL NOT NULL
);
CREATE TABLE IF NOT EXISTS note_links (         -- parent notes, linked cards, evidence
  note_id INTEGER NOT NULL REFERENCES notes(id),
  kind TEXT NOT NULL,                            -- parent | card | experiment | risky-card
  target TEXT NOT NULL,
  PRIMARY KEY (note_id, kind, target)
);
CREATE TABLE IF NOT EXISTS referee_reports (    -- blind: a referee can't read others' reports on the same revision
  id INTEGER PRIMARY KEY,
  note_id INTEGER NOT NULL REFERENCES notes(id),
  revision INTEGER NOT NULL,
  referee TEXT NOT NULL,
  joint TEXT NOT NULL,                           -- the step attacked
  verdict TEXT NOT NULL,                         -- pass | gap | fatal
  body TEXT NOT NULL,
  created_at REAL NOT NULL
);
CREATE TABLE IF NOT EXISTS briefs (             -- research directions assigned to explorers
  id INTEGER PRIMARY KEY,
  title TEXT NOT NULL,
  direction TEXT NOT NULL,
  rationale TEXT NOT NULL,
  control TEXT NOT NULL,                         -- a nearby setting where the method must fail
  kill TEXT NOT NULL,                            -- when to give up
  forecast REAL NOT NULL,                        -- coordinator's probability of success
  token_budget INTEGER NOT NULL,
  status TEXT NOT NULL DEFAULT 'open',           -- open | taken | succeeded | retired
  author TEXT NOT NULL,
  taken_by TEXT,
  created_at REAL NOT NULL,
  closed_at REAL,
  outcome TEXT NOT NULL DEFAULT ''
);
CREATE TABLE IF NOT EXISTS steers (             -- operator steering, prepended to every prompt
  id INTEGER PRIMARY KEY,
  body TEXT NOT NULL,
  author TEXT NOT NULL,
  created_at REAL NOT NULL,
  removed_at REAL
);
CREATE TABLE IF NOT EXISTS experiments (        -- sandboxed computations (cg exp run)
  id INTEGER PRIMARY KEY,
  agent TEXT NOT NULL,
  note_id INTEGER REFERENCES notes(id),
  script TEXT NOT NULL,
  sha256 TEXT NOT NULL,
  exit_code INTEGER NOT NULL,
  stdout TEXT NOT NULL,
  stderr TEXT NOT NULL,
  wall_s REAL NOT NULL,
  created_at REAL NOT NULL
);
CREATE TABLE IF NOT EXISTS posts (
  id INTEGER PRIMARY KEY,
  agent TEXT NOT NULL,
  card_id INTEGER REFERENCES cards(id),
  body TEXT NOT NULL,
  created_at REAL NOT NULL
);
"""


def connect(path: Path) -> sqlite3.Connection:
    path.parent.mkdir(parents=True, exist_ok=True)
    conn = sqlite3.connect(str(path), timeout=60, isolation_level=None)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA journal_mode=WAL")
    conn.execute("PRAGMA busy_timeout=60000")
    conn.execute("PRAGMA foreign_keys=ON")
    conn.executescript(SCHEMA)
    _migrate(conn)
    return conn


def _add_column(conn: sqlite3.Connection, table: str, name: str, ddl: str) -> bool:
    """Add a column if missing. True if this call added it."""
    if name in {r["name"] for r in conn.execute(f"PRAGMA table_info({table})")}:
        return False
    try:
        conn.execute(f"ALTER TABLE {table} ADD COLUMN {ddl}")
        return True
    except sqlite3.OperationalError as e:  # another process migrated first
        if "duplicate column" not in str(e):
            raise
        return False


def _migrate(conn: sqlite3.Connection) -> None:
    """Additive, idempotent schema upgrades for databases created by older versions."""
    _add_column(conn, "claims", "claimed_at", "claimed_at REAL")
    # R5: distilled per-card guide (dead ends, what to try), written by escalated/analyst sessions
    _add_column(conn, "cards", "guide", "guide TEXT NOT NULL DEFAULT ''")
    # R1: ladder stage; this root opens only once `after_root` is Proved
    _add_column(conn, "cards", "after_root", "after_root INTEGER REFERENCES cards(id)")
    # R2: milestone of a (usually root) card, published from its blueprint before launch
    _add_column(conn, "cards", "milestone_of", "milestone_of INTEGER REFERENCES cards(id)")
    # R4: optional witness (Lean showing the hypotheses are satisfiable) and root read-back
    _add_column(conn, "cards", "witness", "witness TEXT NOT NULL DEFAULT ''")
    _add_column(conn, "cards", "readback", "readback TEXT NOT NULL DEFAULT ''")
    # R4: roots reach the frontier only once approved by the operator (after a read-back)
    if _add_column(conn, "cards", "approved_at", "approved_at REAL"):
        conn.execute("UPDATE cards SET approved_at=created_at WHERE is_root=1")  # roots that predate the gate
    _add_column(conn, "sessions", "model", "model TEXT NOT NULL DEFAULT ''")
    _add_column(conn, "sessions", "brief_id", "brief_id INTEGER")   # explorer session spent on a brief
    _add_column(conn, "sessions", "transcript",
                # Claude Code session id when imported from a local transcript (cg import-usage)
                "transcript TEXT")
    _add_column(conn, "submissions", "author",
                # who wrote the proof; NULL means the submitting agent did
                "author TEXT")
    cols = {r["name"] for r in conn.execute("PRAGMA table_info(cards)")}
    if "refs" not in cols:
        try:
            # Project-relative directory of human-curated reference material (papers,
            # blueprint chapters) for this card and everything below it in the tree.
            conn.execute("ALTER TABLE cards ADD COLUMN refs TEXT NOT NULL DEFAULT ''")
        except sqlite3.OperationalError as e:  # another process migrated first
            if "duplicate column" not in str(e):
                raise
