"""Config, the shared Lean mirror project, and the lake runner.

The mirror (`.cg/mirror`) is a lake project holding every published
definition and card statement as a module:

    Definitions/Def_<slug>.lean   published definitions
    Theorems/Thm_<slug>.lean      card statements, each ending in `:= by sorry`
    Solutions/Sub_<id>.lean       a submission, only while it is being verified
    Checks/Chk_<id>.lean          the type/axiom check for that submission

Writes to the mirror (publishing, verifying) take an exclusive file lock so
concurrent lake builds never race. `cg check` only reads built .olean files,
so agents can compile drafts without the lock.
"""

from __future__ import annotations

import fcntl
import json
import os
import shutil
import subprocess
import time
from contextlib import contextmanager
from dataclasses import dataclass, field
from pathlib import Path

PKG_DIR = Path(__file__).resolve().parent
UTIL_SRC = PKG_DIR / "lean" / "CG" / "Util.lean"

DEFAULT_PREFIXES = ["Mathlib", "Batteries", "Aesop", "Qq", "Plausible", "Init", "Std"]


@dataclass
class Config:
    root: Path
    toolchain: str = "leanprover/lean4:v4.33.1"
    mathlib_rev: str | None = "0df444a360eaa60ab8c11dca51a86af692955474"
    allowed_import_prefixes: list[str] = field(default_factory=lambda: list(DEFAULT_PREFIXES))
    max_heartbeats: int = 4000000
    timeout_s: int = 1800
    state_dir: str = ".cg"
    # Model escalation (see cardgraph/escalation.py)
    escalation_model: str = "claude-fable-5-2"
    escalation_min_failures: int = 3        # failed verifications on the card, or ...
    escalation_min_stalls: int = 2          # ... sessions that claimed and released it without progress, or ...
    escalation_min_check_failures: int = 10  # ... failed `cg check` compiles of drafts for it
    escalation_min_budget_frac: float = 0.25  # grant only while this fraction of the run's token cap remains
    escalation_max_per_run: int = 10
    escalation_max_per_card: int = 1
    # Discovery layer (docs/discovery-mode.md)
    referee_quorum: int = 2                 # passing blind reports needed for `refereed`
    experiment_timeout_s: int = 300
    experiment_mem_mb: int = 4096

    @property
    def state(self) -> Path:
        return self.root / self.state_dir

    @property
    def db_path(self) -> Path:
        return self.state / "cards.db"

    @property
    def mirror(self) -> Path:
        return self.state / "mirror"

    def save(self):
        data = {k: v for k, v in self.__dict__.items() if k != "root"}
        (self.root / "cg.json").write_text(json.dumps(data, indent=2) + "\n")

    @classmethod
    def load(cls, start: Path | None = None) -> "Config":
        env = os.environ.get("CG_ROOT")
        here = Path(env) if env else (start or Path.cwd())
        for d in [here, *here.resolve().parents]:
            if (d / "cg.json").exists():
                data = json.loads((d / "cg.json").read_text())
                return cls(root=d.resolve(), **data)
        raise FileNotFoundError("no cg.json found; run `cg init` in the project root")


def find_lake() -> str:
    exe = shutil.which("lake")
    if exe:
        return exe
    cand = Path.home() / ".elan" / "bin" / "lake"
    if cand.exists():
        return str(cand)
    raise FileNotFoundError("lake not found: install elan (https://github.com/leanprover/elan)")


def lakefile(cfg: Config) -> str:
    req = ""
    if cfg.mathlib_rev:
        req = ('require mathlib from git\n'
               '  "https://github.com/leanprover-community/mathlib4.git" @\n'
               f'  "{cfg.mathlib_rev}"\n\n')
    return f"""import Lake
open Lake DSL

package cgmirror where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`maxHeartbeats, ({cfg.max_heartbeats} : Nat)⟩
  ]

{req}lean_lib CG where
  globs := #[.submodules `CG]
lean_lib Definitions where
  globs := #[.submodules `Definitions]
lean_lib Theorems where
  globs := #[.submodules `Theorems]
lean_lib Solutions where
  globs := #[.submodules `Solutions]
"""


@contextmanager
def lean_slot():
    """Hold one of `CG_LEAN_SLOTS` machine-wide slots while Lean runs (unset or 0: no limit).
    Several runs at once each have agents compiling against Mathlib (a few GB each); the slots
    are flock'd files shared by every project, so the total stays bounded."""
    n = int(os.environ.get("CG_LEAN_SLOTS", "0") or 0)
    if n <= 0:
        yield
        return
    d = Path(os.environ.get("CG_LEAN_SLOT_DIR", Path.home() / ".cache" / "cardgraph" / "lean-slots"))
    d.mkdir(parents=True, exist_ok=True)
    while True:
        for k in range(n):
            fh = open(d / f"slot-{k}.lock", "w")
            try:
                fcntl.flock(fh, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                fh.close()
                continue
            try:
                yield
            finally:
                fcntl.flock(fh, fcntl.LOCK_UN)
                fh.close()
            return
        time.sleep(1)


class LakeRunner:
    """Runs lake in a project directory. Tests substitute a fake."""

    def __init__(self, project: Path, timeout_s: int):
        self.project = project
        self.timeout_s = timeout_s

    def _run(self, args: list[str]) -> tuple[bool, str]:
        with lean_slot():
            try:
                p = subprocess.run([find_lake(), *args], cwd=self.project, capture_output=True,
                                   text=True, timeout=self.timeout_s)
            except subprocess.TimeoutExpired:
                return False, f"TIMEOUT after {self.timeout_s}s"
        return p.returncode == 0, (p.stdout + p.stderr)

    def build(self, module: str) -> tuple[bool, str]:
        return self._run(["build", module])

    def run_file(self, path: str) -> tuple[bool, str]:
        return self._run(["env", "lean", path])

    def raw(self, *args: str) -> tuple[bool, str]:
        return self._run(list(args))


class Mirror:
    def __init__(self, cfg: Config, runner: LakeRunner | None = None):
        self.cfg = cfg
        self.dir = cfg.mirror
        self.runner = runner or LakeRunner(self.dir, cfg.timeout_s)

    # files -----------------------------------------------------------------
    def def_path(self, slug: str) -> Path:
        return self.dir / "Definitions" / f"Def_{slug}.lean"

    def thm_path(self, slug: str) -> Path:
        return self.dir / "Theorems" / f"Thm_{slug}.lean"

    def write(self, path: Path, content: str):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content)

    def remove_module(self, rel_module: str):
        """Delete a module's source and build products (best effort)."""
        rel = rel_module.replace(".", "/")
        (self.dir / f"{rel}.lean").unlink(missing_ok=True)
        build = self.dir / ".lake" / "build"
        for sub in ("lib/lean", "ir"):
            for ext in (".olean", ".ilean", ".trace", ".c", ".hash", ".olean.hash", ".ilean.hash"):
                (build / sub / f"{rel}{ext}").unlink(missing_ok=True)

    @contextmanager
    def lock(self):
        self.dir.mkdir(parents=True, exist_ok=True)
        with open(self.dir / ".cg.lock", "w") as fh:
            fcntl.flock(fh, fcntl.LOCK_EX)
            try:
                yield
            finally:
                fcntl.flock(fh, fcntl.LOCK_UN)

    # setup -----------------------------------------------------------------
    def scaffold(self):
        for d in ("CG", "Definitions", "Theorems", "Solutions", "Checks"):
            (self.dir / d).mkdir(parents=True, exist_ok=True)
        self.write(self.dir / "lean-toolchain", self.cfg.toolchain + "\n")
        self.write(self.dir / "lakefile.lean", lakefile(self.cfg))
        self.write(self.dir / "CG" / "Util.lean", UTIL_SRC.read_text())
        self.write(self.dir / "Solutions" / "SmokeTest.lean",
                   "theorem cg_smoke (a b : Nat) : a + b = b + a := Nat.add_comm a b\n")

    def setup(self, log=print) -> bool:
        """Fetch Mathlib (prebuilt cache) and build the helper module."""
        self.scaffold()
        steps = [("build", "CG"), ("build", "Solutions.SmokeTest")]
        if self.cfg.mathlib_rev:
            steps = [("exe", "cache", "get")] + steps
            # `lake update` re-fetches every package over git; skip it when the pinned packages
            # are already resolved (e.g. copied from another mirror), since a slow fetch can hang.
            if not ((self.dir / "lake-manifest.json").exists()
                    and (self.dir / ".lake" / "packages" / "mathlib").exists()):
                steps = [("update",)] + steps
        for step in steps:
            log(f"$ lake {' '.join(step)}")
            ok, out = self.runner.raw(*step)
            if not ok:
                log(out[-4000:])
                return False
        return True
