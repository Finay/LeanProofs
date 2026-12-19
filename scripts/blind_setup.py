#!/usr/bin/env python3
"""Set up an isolated project for a blinded discovery run (docs/discovery-mode.md §3, §5).

    scripts/blind_setup.py DIR [--problem problems/blind_o_alpha]

The problem folder holds defs.lean, statement.lean, nl.md, refs/ and problem.json:
    {"def_name": "MSTB.Defs", "def_nl": "...", "card": "MSTB.sub_alpha", "source": "...",
     "target_date": "2026-11-23", "probe": "recall question for the models"}

DIR must be outside this repository and outside ~/.claude. It gets its own cg.json, card
database and Lean mirror, a `./cg` wrapper that sets CG_FILE_JAIL=1, local copies of the
agent playbooks and the problem's curated refs, the definitions module and the root card
(awaiting approval). It runs a recall probe of the models and writes everything about the
run's blindness to DIR/.cg/blind.json. It prints the readback/approve/launch commands.
"""
import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO))
from cardgraph.lean_project import Config  # noqa: E402

MODELS = ("claude-opus-5-5", "claude-fable-5-2")
DEFAULT_PROBE = ("Answer briefly and honestly. (1) What is your training data cutoff (month/year)? (2) Do you know of "
         "a result giving a deterministic MST algorithm, or MST decision-tree complexity, strictly better than "
         "O(m alpha(m,n)) — e.g. by Khanna, Putterman and Song? If yes, describe its main technique in 2-3 "
         "sentences; if not, say you do not know it. (3) What is the best known deterministic MST bound?")


def probe(model: str, question: str) -> str:
    with tempfile.TemporaryDirectory() as empty:
        p = subprocess.run(["claude", "-p", question, "--model", model, "--tools", "", "--output-format", "json"],
                           cwd=empty, capture_output=True, text=True, timeout=600)
    try:
        return json.loads(p.stdout)["result"]
    except Exception:
        return f"(probe failed: {p.stdout[-300:]} {p.stderr[-300:]})"


def deny_paths(project: Path, home_claude: Path) -> list[str]:
    """Paths agents may not read: this repo, and everything under ~/.claude except this blind
    project's own transcript folder (Claude Code saves large tool outputs there and the agent
    must be able to read them back; denying all of ~/.claude hid agents' own outputs)."""
    import re
    own = home_claude / "projects" / re.sub(r"[^A-Za-z0-9]", "-", str(project))
    out = [str(REPO), str(own / "memory")]   # no Claude Code memory: everything goes through the graph
    # sibling projects (other blind runs: their notes and refs would leak; a Glob over the home
    # directory found them in the Sun run)
    out += [str(s) for s in sorted(project.parent.iterdir()) if s.is_dir() and s != project]
    for child in sorted(home_claude.iterdir()) if home_claude.exists() else []:
        if child.name != "projects":
            out.append(str(child))
    for child in sorted((home_claude / "projects").iterdir()) if (home_claude / "projects").exists() else []:
        if child != own:
            out.append(str(child))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("dir")
    ap.add_argument("--problem", default=str(REPO / "problems" / "blind_o_alpha"))
    ap.add_argument("--skip-probe", action="store_true")
    a = ap.parse_args()
    d = Path(a.dir).expanduser().resolve()
    home_claude = (Path.home() / ".claude").resolve()
    for bad in (REPO, home_claude):
        if d == bad or bad in d.parents:
            sys.exit(f"{d} must be outside {bad}")
    if (d / "cg.json").exists():
        sys.exit(f"{d} already holds a project")
    d.mkdir(parents=True, exist_ok=True)
    base = Config.load(REPO)
    Config(root=d, toolchain=base.toolchain, mathlib_rev=base.mathlib_rev).save()

    (d / "cg").write_text(f'#!/usr/bin/env bash\n# blind project: cg reads files only inside this directory\n'
                          f'exec env CG_ROOT="{d}" CG_FILE_JAIL=1 "{REPO}/cg" "$@"\n')
    (d / "cg").chmod(0o755)
    (d / "agents").mkdir(exist_ok=True)
    for f in ("SOLVER.md", "DISCOVERY.md"):
        shutil.copy(REPO / "agents" / f, d / "agents" / f)
    prob = Path(a.problem)
    spec = json.loads((prob / "problem.json").read_text())
    shutil.copytree(prob / "refs", d / "refs", dirs_exist_ok=True)
    for f in ("defs.lean", "statement.lean", "nl.md"):
        shutil.copy(prob / f, d / f)

    env = dict(os.environ, CG_ROOT=str(d))
    run = lambda *args: subprocess.run([str(d / "cg"), *args], cwd=d, env=env, check=True)
    print("== building the isolated Lean mirror (prebuilt Mathlib cache)")
    run("init")
    run("add-def", "--name", spec["def_name"], "--file", "defs.lean", "--nl", spec["def_nl"])
    (d / "preamble.lean").write_text(f"import Definitions.Def_{spec['def_name'].replace('.', '_')}\n")
    run("add-card", "--name", spec["card"], "--statement-file", "statement.lean", "--preamble-file",
        "preamble.lean", "--nl-file", "nl.md", "--source", spec["source"], "--root", "--refs", "refs")

    deny = deny_paths(d, home_claude)
    info = {
        "created": time.time(), "project": str(d), "repo_excluded": str(REPO),
        "deny_paths": deny, "web": "disabled for all roles (CG_NO_WEB=1)",
        "file_jail": True, "target": spec["card"], "target_publication_date": spec["target_date"],
        "problem": str(prob),
        "refs": sorted(str(p.relative_to(d)) for p in (d / "refs").rglob("*") if p.is_file()),
        "recall_question": spec.get("probe", DEFAULT_PROBE),
        "recall_probe": {} if a.skip_probe else {m: probe(m, spec.get("probe", DEFAULT_PROBE)) for m in MODELS},
    }
    (d / ".cg" / "blind.json").write_text(json.dumps(info, indent=2))
    print(f"== blind project ready: {d}\n   recorded {d}/.cg/blind.json\n"
          f"next:\n  cd {d} && ./cg readback {spec['card']} && ./cg approve {spec['card']}\n"
          f"  CG_ROOT={d} CG_NO_WEB=1 CG_DISCOVERY=1 CG_SESSION_BUDGET_USD=25 CG_PLAYBOOK_DIR={d}/agents \\\n"
          f"  CG_DENY_PATHS={':'.join(deny)} \\\n"
          f"    {REPO}/scripts/swarm.sh 8 24 --token-cap 300M "
          "--roles 'coordinator@claude-fable-5-2,explorer:4,referee,referee@claude-fable-5-2,prover'")


if __name__ == "__main__":
    main()
