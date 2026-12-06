"""Blind read-back of a card's Lean statement (R4, after Prove2Me's auditor).

An independent `claude -p` session, with no tools and run from an empty directory
so it cannot see the card's natural-language text, is shown only the Lean
declaration and the definitions it imports, and writes what it literally asserts.
The operator compares that with what they meant before `cg approve`-ing a root.
"""

from __future__ import annotations

import os
import subprocess
import tempfile

from . import text
from .graph import Graph
from .usage import parse_session_output

PROMPT = """You are auditing a Lean 4 theorem statement. You see only the code below, not the author's \
intent. Write, in precise mathematical language (Markdown with $LaTeX$), exactly what the statement \
literally asserts:
- every variable and its type, every hypothesis, and the conclusion;
- what the definitions it uses actually say (not what their names suggest);
- edge cases it includes or excludes (0, empty sets, degenerate objects), and whether any hypothesis \
looks unsatisfiable or makes the statement vacuous;
- anything surprising (an unusual definition, a weaker or stronger form than a reader might expect).
Do not prove it and do not guess the intended meaning beyond what the code says. Be concise.

```lean
{code}
```"""


def lean_context(g: Graph, card) -> str:
    """The card's preamble and statement, preceded by every definition module it imports."""
    parts = []
    for m in text.parse_header(card["preamble"]).imports:
        if m.startswith("Definitions.Def_"):
            d = g.definition_by_slug(m[len("Definitions.Def_"):])
            if d:
                parts.append(f"-- module {m}\n{d['code'].strip()}")
    parts.append(card["preamble"].rstrip() + "\n\n" + card["statement"].strip())
    return "\n\n".join(parts)


def readback(g: Graph, name: str, model: str | None = None) -> str:
    card = g.card(name)
    prompt = PROMPT.format(code=lean_context(g, card))
    cmd = [os.environ.get("CG_CLAUDE", "claude"), "-p", prompt, "--output-format", "json", "--tools", ""]
    if model:
        cmd += ["--model", model]
    with tempfile.TemporaryDirectory() as empty:   # no project files in reach
        p = subprocess.run(cmd, cwd=empty, capture_output=True, text=True, timeout=900)
    u = parse_session_output(p.stdout + p.stderr)
    result = u.result.strip()
    if not u.parsed or u.is_error or not result:
        raise RuntimeError(f"read-back session failed: {result[:500] or p.stderr[:500]}")
    g.conn.execute("UPDATE cards SET readback=? WHERE id=?", (result, card["id"]))
    return result
