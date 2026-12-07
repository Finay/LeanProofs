"""Sandboxed experiments (`cg exp run`): Python scripts for small-case computation,
counterexample search and measurement, run in a bubblewrap jail.

Jail: all namespaces unshared (so no network), system directories read-only, nothing from
/home (so no project files, transcripts or credentials), a fresh writable /work that is deleted
afterwards, a clean environment, and CPU, address-space and wall-clock limits. Results are
recorded in the `experiments` table and can be attached to notes as evidence.
"""

from __future__ import annotations

import hashlib
import os
import shutil
import subprocess
import tempfile
import time

from .graph import Graph

MAX_OUT = 20000
RO_DIRS = ["/usr", "/bin", "/sbin", "/lib", "/lib32", "/lib64", "/libx32", "/etc/alternatives"]
RO_FILES = ["/etc/ld.so.cache", "/etc/ld.so.conf"]


def bwrap_cmd(workdir: str, cpu_s: int, mem_mb: int) -> list[str]:
    cmd = ["bwrap", "--unshare-all", "--die-with-parent", "--new-session", "--clearenv",
           "--setenv", "PATH", "/usr/bin:/bin", "--setenv", "HOME", "/work",
           "--setenv", "PYTHONDONTWRITEBYTECODE", "1",
           "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp",
           "--bind", workdir, "/work", "--chdir", "/work"]
    for d in RO_DIRS:
        if os.path.exists(d):
            cmd += ["--ro-bind", d, d] if not os.path.islink(d) else ["--symlink", os.readlink(d), d]
    for f in RO_FILES:
        if os.path.exists(f):
            cmd += ["--ro-bind", f, f]
    # limits are set inside the jail, so they apply only to the experiment
    cmd += ["prlimit", f"--cpu={cpu_s}", f"--as={mem_mb * 1024 * 1024}", "python3", "-I", "script.py"]
    return cmd


def run(script: str, *, timeout_s: int = 300, mem_mb: int = 4096) -> dict:
    """Run a Python script in the jail. Returns exit code, output and wall time."""
    work = tempfile.mkdtemp(prefix="cgexp-")
    try:
        with open(os.path.join(work, "script.py"), "w") as fh:
            fh.write(script)
        t0 = time.time()
        try:
            p = subprocess.run(bwrap_cmd(work, timeout_s, mem_mb), capture_output=True, text=True,
                               timeout=timeout_s + 30)
            code, out, err = p.returncode, p.stdout, p.stderr
        except subprocess.TimeoutExpired as e:
            code, out, err = -9, (e.stdout or b"").decode(errors="replace") if isinstance(e.stdout, bytes) else (e.stdout or ""), \
                f"killed: wall-clock limit of {timeout_s + 30}s"
        return {"exit_code": code, "stdout": out[-MAX_OUT:], "stderr": err[-MAX_OUT:],
                "wall_s": time.time() - t0}
    finally:
        shutil.rmtree(work, ignore_errors=True)


def run_experiment(g: Graph, *, agent: str, script: str, note_id: int | None = None,
                   timeout_s: int = 300, mem_mb: int = 4096) -> tuple[int, dict]:
    if note_id is not None and not g.q1("SELECT 1 FROM notes WHERE id=?", note_id):
        from .graph import GraphError
        raise GraphError(f"no note #{note_id}")
    r = run(script, timeout_s=timeout_s, mem_mb=mem_mb)
    eid = g.conn.execute(
        "INSERT INTO experiments(agent, note_id, script, sha256, exit_code, stdout, stderr, wall_s, created_at)"
        " VALUES (?,?,?,?,?,?,?,?,?)",
        (agent, note_id, script, hashlib.sha256(script.encode()).hexdigest(), r["exit_code"], r["stdout"],
         r["stderr"], r["wall_s"], time.time())).lastrowid
    if note_id is not None:
        g.conn.execute("INSERT OR IGNORE INTO note_links VALUES (?,?,?)", (note_id, "experiment", str(eid)))
    return eid, r
