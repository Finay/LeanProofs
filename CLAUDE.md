# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What this is

A swarm of headless Claude Code agents proves Lean 4 theorems through a **local card graph**. The card graph is a self-hosted copy of the setup Anthropic used to formalize Fermat's Last Theorem: dozens of agents on the Prove2Me platform, Lean as the only judge, then an end-to-end recheck. The originals are listed under References.

That run had one key lesson. Agents without shared external state "lost track of the project's state". So all state lives in `.cg/cards.db`, and agents run as short, fresh `claude -p` sessions that read the graph each time.

## Commands

```sh
./cg init                                  # writes cg.json, .cg/cards.db, .cg/mirror (lake update + Mathlib cache + build CG)
./cg init --no-mathlib                     # core-Lean-only project (toys/tests)
./cg add-card --name Foo.root --statement-file s.lean --preamble-file p.lean --nl "..." --source "..." --root
./cg frontier | show CARD | tree [CARD] | search WORDS | status | feed
./cg verify CARD sol.lean [--disprove] [--explain-file e.md] [--author AGENT] [--allow-proved]
./cg check draft.lean                      # compile against the mirror; records nothing, takes no lock
./cg refs CARD                             # curated reference files for a card (its own refs dir + its ancestors')
./cg readback CARD && ./cg approve CARD   # blind read-back of a new root, then put it on the frontier
./cg metrics [ROOT]                         # per-root run metrics
./cg assemble ROOT --build                 # end-to-end gate (see below)
./cg dashboard [--port 9000] [--scan ~/LeanBlind] [--project DIR]   # one live read-only web view of every run: trees, agents, activity
#   binds 127.0.0.1 only; tailnet access is `tailscale serve --bg --https=9000 http://127.0.0.1:9000`
#   -> https://<machine>.<tailnet>.ts.net:9000 (add it as its own HTTPS port; don't replace an existing `/` serve route)
scripts/swarm.sh N [hours] [--token-cap 200M]   # launch N agents (detached; default 7 days, 200M-token cap); scripts/swarm.sh stop
./cg tokens [--run RUN]                    # token usage per agent and per problem
python3 -m pytest                          # all tests
python3 -m pytest tests/test_cardgraph.py::test_sketch_and_propagation   # one test
```

`./cg` puts `~/.elan/bin` on PATH and runs `python3 -m cardgraph.cli`, using only the standard library. Lean/elan is required for anything that builds, and the integration tests skip themselves without it.

## Architecture (`cardgraph/`)

- **`graph.py`** holds the DAG semantics. A **card** is one immutable theorem statement. Its status is `Open`, `Proved`, `Disproved` or `Conflict` (both proved and disproved, which means Lean or a definition is inconsistent).
  - An accepted `prove` submission that imports `Open` cards is a **sketch** (`SKETCH_ACCEPTED`), and `sub_children` records its edges.
  - A card is Proved once some accepted proof of it has all children Proved. `_propagate` pushes this upward after every acceptance.
  - The **frontier** is the set of open leaves under the roots: Open cards with no live sketch. A sketch is dead if it has a Disproved or deprecated child.
  - Claims are TTL leases, and accepting a proof releases the claim. Reviews count only the latest verdict per reviewer, self-reviews are refused, and flagged cards are hidden from the frontier.
- **`verify.py`** is the only code that marks anything true.
  - `_judge` runs text checks first: banned tokens, sorry, and import rules. A submission may not import its own target, may not import unknown, deprecated or Disproved cards, and may not create a cycle.
  - Under the mirror lock it writes `Solutions/Sub_<id>.lean` and runs `lake build` on it. It then builds `Checks/Chk_<id>.lean`, which imports the submission plus the target's statement and runs `#cg_check` and `#print axioms`.
  - `sorryAx` is tolerated only when the submission imports cards, since those are sorry'd statements in the mirror.
  - A `disprove` submission may import theorem cards only once they are Proved (an Open card is a sorry'd statement, and a disproof has no children); the accepted message names the cards it used.
  - A `prove` submission for a card that is already Proved is refused without being recorded, unless `--allow-proved`. It is re-checked under the mirror lock, so two agents racing on one card can't both land. Disproofs are always checked, because they are how a `Conflict` surfaces. `submissions.author` records who wrote a proof when someone else submits it (NULL = the submitter); the dashboard credits accepted proofs to `COALESCE(author, agent)`.
  - Verdict names match Prove2Me: ACCEPTED, SKETCH_ACCEPTED, CE, WA, SORRY, FAILED, ERROR.
- **`lean_project.py`** holds `Config` (`cg.json`), the `Mirror` lake project at `.cg/mirror`, and `LakeRunner`.
  - The mirror contains `Definitions/Def_<slug>.lean`, plus `Theorems/Thm_<slug>.lean` (preamble + statement ending in `:= by sorry`). The slug is the name with `.` replaced by `_`.
  - Each `lean_lib` is declared with `globs := #[.submodules `X]`, because there are no root files `CG.lean`, `Theorems.lean` and so on. Without the globs, `lake build CG` fails with "some modules have bad imports".
  - Every write to the mirror holds an `fcntl` lock, so lake builds never race. Verification is therefore serialized, and `cg check` is the lock-free path for drafts.
- **`lean/CG/Util.lean`** provides three commands:
  - `cg_exact_reverting`: reverts all hypotheses and closes the goal with the solution term.
  - `#cg_check sol tgt prove|disprove`: a defeq type match, with the target's universes kept rigid.
  - `#cg_assert_axioms`: allows only propext, Classical.choice and Quot.sound.

  It is copied into the mirror on `init`, so after editing it run `./cg init` (it re-scaffolds) or `./cg sync-mirror`.
- **Assembly environment:** each proof was verified against its children's *statements*, but in the assembled project it also sees their proof files and everything they import. Two consequences:
  - `solution_module` only renames `theorem solution` to `CGSol.S_<slug>.solution`. Wrapping the file in a namespace broke its own `namespace`/`open` lines (`open MSTUB` opened `CGSol.S_x.MSTUB`).
  - `assemble_and_build` handles failures. A failing file gets `attribute [-instance]/[-simp]` for the modules it sees only in the assembled tree. `_closures` compares the verifier and assembled import closures, and `#cg_module_attrs` lists a module's instances and simp lemmas; this mirrors the FLT release's preambles. A helper-name clash triggers namespace-wrapping of just that file. Both loop until the build passes.

  The deterministic-MST tree needed this: a leaked `Monad DTree` instance made the Komlós proof's own `bind` ambiguous. Lean prints `info` messages without a file:line prefix, and lake prints `error: path:l:c:`, so parse accordingly.
- **`assemble.py`** builds the end-to-end gate. A Proved root is only a claim, because each card was checked against sorry'd children. `assemble` picks one fully proved submission per card (fewest children first) and writes the FLT-release layout:
  - `Theorems/Thm_<slug>.lean`, closed by `cg_exact_reverting @_root_.CGSol.S_<slug>.solution`
  - `Solutions/S_<slug>.lean`, the submission wrapped in `namespace CGSol.S_<slug>`
  - `FinalCheck.lean` with `#cg_assert_axioms ROOT`
  - `MANIFEST.json` and `PROOF-TREE.md`

  A **Disproved** root assembles the same way from its accepted disproof and the Proved cards that disproof imports:
  - there is no `Theorems/Thm_<root>.lean`;
  - the published statement is kept, sorry'd, in `Targets/Tgt_<root>.lean`, only as the type to compare against;
  - `FinalCheck.lean` runs `#cg_check <disproof> ROOT disprove` and then asserts the disproof's axioms.

  `--build` runs `lake build` there, and it fails on any extra axiom or `sorry` anywhere in the tree. The assembled project symlinks the mirror's `.lake/packages` and copies its `lake-manifest.json`, so it reuses the already-built pinned Mathlib and doesn't clone it. A clone-per-assemble raced when an agent and the operator assembled at the same moment. Afterwards, running [leanprover/comparator](https://github.com/leanprover/comparator) against a Mathlib-only statement of the root is still recommended, to confirm the statement means what was intended.
- **`dashboard.py` + `dashboard.html`** form a read-only live view. One server shows several projects (runs): the current one, each `--project DIR`, and every project under a `--scan DIR`, re-read per request so new runs appear without a restart. Every endpoint takes `?project=ID` (the directory name); `/api/state` also returns a summary of every project, live runs first, which the page shows as a run switcher (`#run=ID` in the URL). Run one dashboard rather than one per port. The server opens each DB in `mode=ro` per request, derives each agent's state (working, waiting, paused, done, stopped) from `.cg/logs/agent-*.log` plus `.cg/swarm.pids`, and serves `/api/state` and `/api/card`. The page polls every 4 s and typesets each card's LaTeX with KaTeX from a CDN. It reads the HTML from disk on every request, so page edits need no restart.
- **Reference material:** `cards.refs` is a project-relative directory, usually `problems/<name>/refs/` (see `problems/README.md`). `Graph.refs_for` returns the card's own refs, then its ancestors' along sketch edges, nearest first. `db._migrate` adds the column to older databases; keep further schema changes additive and idempotent there. `agents/SOLVER.md` tells agents to read the refs and to search the local Mathlib source before writing lemmas.
- **`text.py`** is pure text processing: comment/string stripping (newlines are preserved, so header line numbers stay valid), import header parsing, and name, statement and preamble validation. Card preambles may contain only imports, `open`, `set_option`, `universe` and `variable`; every `def` goes through `cg add-def`. Card preambles cannot import `Theorems.*`.

## Swarm

`scripts/swarm.sh` runs each agent as a loop of `claude -p` sessions with `CG_AGENT`/`CG_SCRATCH` set. Permissions are `--permission-mode acceptEdits` and an `--allowedTools` list (`Bash(./cg:*)`, file tools, web). The agents' playbook is `agents/SOLVER.md`. Keep it in sync with the CLI and the verifier rules whenever either changes. Optional knobs are `CG_MODEL` and `CG_SESSION_BUDGET_USD`. Logs go to `.cg/logs/`.

**Runs.** `swarm.sh` detaches itself (`setsid nohup`, output in `.cg/swarm.out`) so a run outlives the Claude Code session that started it; `--foreground`/`CG_FOREGROUND=1` keeps it attached (tests use this). It refuses to start while another swarm's loops are alive. Each run gets an id and `.cg/run.json` (`run`, `started`, `deadline`, `agents`, `token_cap`, `ended`, `end_reason`), which the dashboard reads. Defaults: 7-day deadline and a 200M-token cap (`--token-cap`, `CG_TOKEN_CAP`; `0` = none). The cap is checked before each session, so a run can overshoot by at most one session per agent. Agents check the frontier only between sessions, so a watcher in `swarm.sh` polls it every `CG_DONE_POLL_S` (60 s). Once every root is settled it TERMs the running sessions (exit 143: usage backfilled, no back-off), and the loops exit; before this, solved runs kept explorers busy for hours.

**Research-driven workflow** (see `research/ai_assisted_proofs/report.md`, recommendations R1–R10):
- **R1, ladders:** `cards.after_root` makes a root a ladder stage. `Graph.roots()` only returns *live* roots, i.e. approved and not locked behind an unproved stage. When a root is proved, `cg verify` calls `ladder.write_history`, which writes `history_<slug>.md` (tree, explanations, Lean) into each successor's refs, creating `.cg/refs/<slug>` if needed.
- **R2, milestones:** `cards.milestone_of`. Milestones are enqueued on the frontier from their parent regardless of sketches. `_judge` refuses a `prove` of a card with milestones unless it imports one (`--skip-milestones` overrides).
- **R3, no restating:** the check file adds `#cg_not_restatement CHILD ANCESTOR` (defeq, child's universes as metavariables) for every imported child against the card and its ancestors. `CG_RESTATEMENT` → FAILED.
- **R4, statement checks:**
  - *triviality probe:* `publish_card` compiles a probe of the statement closed by `first | decide | omega | simp_all | tauto | norm_num` (no `tauto`/`norm_num` without Mathlib) under `Probes/` with `run_file`. If it compiles, the card is refused unless `trivial_ok`.
  - *witness:* `--witness-file` must compile without `sorry`. Otherwise cards with `(h… :` binders get a warning.
  - *approval:* roots need `approved_at` (`cg approve`; `add-card --root --approve` sets it, and programmatic `publish_card` defaults to approved). The migration approves pre-existing roots.
  - *read-back:* `cg readback` runs a tool-less `claude -p` (`--tools ""`, temp cwd, `CG_CLAUDE` for tests) over the Lean and its definitions only.
- **R5, failure memory:** `claims.claimed_at`. `Graph._record_stalls` logs a stall when a claim is released (`release`, `release-all`) with the card still Open and no accepted submission since it was claimed. `cg check` logs to `checks`, with the card given by `--card` or inferred from the `<slug>.lean` file name. `escalation.eligible` accepts any of 3 failed verifications, 2 stalls or 10 failed checks (all in `cg.json`), because agents compile with `cg check` and almost never submit failing proofs. `cards.guide` (`cg guide`) is printed first by `show` and `refs`. `release --tried/--failed/--next` posts a structured note.
- **R6, wider escalation:** the escalated prompt makes the session write the card's guide first, then prove, split, referee (disprove or flag) or flag a sibling sketch.
- **R7, roles:** `cardgraph/roles.py` (`prover`, `reviewer`, `skeptic`, `planner`, optionally `@model`). `swarm.sh --roles` / `CG_ROLES` assigns one per agent (default: a reviewer from 4 agents, a skeptic from 6, a planner from 8). Only provers and planners take escalations. Reviewers wait unless `frontier --claimed --unreviewed` is non-empty, and skeptics pace at 120 s. Role text lives in the "Role:" sections of `agents/SOLVER.md`; `run.json` records the roles.
- **R8, unneeded cards:** `Graph.needed_ids()` is the set of open cards reachable from live open roots through open cards. `claim` refuses anything else (`force` overrides) and `cg show` prints NOT NEEDED.
- **R9:** the corresponding prompt rules are in `agents/SOLVER.md`.
- **R10, metrics:** `cardgraph/metrics.py` / `cg metrics` / the dashboard's root detail panel report time to proved, tree size, depth and sketches, failed verifications and checks, stalls, escalations, tokens per accepted proof, and proved cards unused by the assembled tree.

**Discovery layer** (`docs/discovery-mode.md`; playbook `agents/DISCOVERY.md`). This is for targets without a known proof.
- *Notes:* `cardgraph/discovery.py` holds the informal notes (`notes`, `note_history`, `note_links`), versioned so an edit bumps `revision`.
- *Blind refereeing:* `referee_reports`. On the current revision, a referee sees others' reports only after filing its own (`visible_reports`; the role comes from `CG_ROLE`). A note is `refereed` with `referee_quorum` passes from distinct non-authors and no `fatal`.
- *Dead ends:* refutations need evidence and feed the dead-end ledger (`cg note dead-ends`).
- *Briefs:* explorers take briefs (`briefs`), and spend is tracked through `sessions.brief_id`. A brief is retired automatically when its budget is spent.
- *Steering:* `cg steer` messages are prepended to every prompt.
- *Promotion gate:* `discovery.promote` requires a refereed sketch and a proved `risky-card`.
- *Experiments:* `cardgraph/sandbox.py` (`cg exp run`) runs Python in bubblewrap. All namespaces are unshared (so no network), system dirs are read-only, there is no /home, and `prlimit` caps CPU and memory. `tests/test_discovery.py` checks the isolation.
- *Session limits:* every session runs under `timeout` (`CG_SESSION_MAX_S`, default 3 h, never past the run deadline; the loop backfills a killed session's usage from its transcript with `cg import-usage` right away, so the token cap sees it; the Graffiti 384b run overshot its 290M cap by 40% before this), and `Monitor`/`ScheduleWakeup`/`CronCreate` are denied, so no session waits inside itself. The Davenport blind run lost four hours to a coordinator doing that.
- *Launcher:* `swarm.sh` handles the roles `explorer` (gated on a brief), `referee` (gated on `note needs-referee`), `coordinator` (paced by `CG_COORDINATOR_PACE_S`) and `literature`. Its options:
  - `CG_PLAYBOOK_DIR` (local playbooks);
  - `CG_NO_WEB=1` (no web tools for any role; otherwise only `literature` gets the web in discovery);
  - `CG_DENY_PATHS` (Claude Code `permissions.deny` for Read/Grep/Glob/Edit/Write).
- *Blind runs:* `scripts/blind_setup.py DIR` builds an isolated project outside the repo with a `./cg` wrapper setting `CG_FILE_JAIL=1`, so `cg` refuses files outside the project. It also records a model recall probe and the blindness settings in `DIR/.cg/blind.json`. The blinded MST target is `problems/blind_o_alpha/` (o(m·α) comparison complexity, with minimal definitions that leave out the KPS-specific notions).

**Backfilling usage.** `cg import-usage` reads Claude Code's local transcripts (`~/.claude/projects/<project path with non-alphanumerics as ->/*.jsonl`) of swarm sessions (first prompt mentions `agents/SOLVER.md`). It sums `usage` over distinct response ids, which matched the JSON totals exactly when checked. It groups sessions into `imported-…` runs by start-time gaps, and never counts a session twice: `record-session` stores Claude Code's `session_id` (= the transcript name) in `sessions.transcript`, and older rows are matched by agent and the closest containing time window. A matched row is only linked; an unparsed one (a session killed by `CG_SESSION_MAX_S`) gets its tokens filled from the transcript. `--redo` deletes earlier `imported-…` rows first, repairing databases double-counted by older versions. Early prompts didn't name the agent, so it infers the agent: the unique submitter in the session's window first, then excluding agents busy in overlapping sessions, otherwise `agent-?`. Transcripts have no cost, so imported sessions have cost 0.

**Model escalation (`cardgraph/escalation.py`).** An agent stuck on a card can ask for one session on a stronger model (`escalation_model`, default `claude-fable-5-2`) with `cg escalate CARD --reason`.
- *Request rules:* the system, not the agent, enforces when this is allowed. The card must be Open, have at least `escalation_min_failures` (3) failed verifications, have had fewer than `escalation_max_per_card` (1) escalations, and come with a reason of 40+ characters. `--force` skips these and is for humans.
- *Reservation:* an accepted request reserves the card, so it leaves the frontier and the requester's claim is dropped.
- *Grant:* the swarm loop runs `cg escalation-take` before its "everything claimed" wait. A request is granted only while usage remains: under `(1 - escalation_min_budget_frac)` of the run's token cap, fewer than `escalation_max_per_run` this run, and the model not blocked. The session then runs with `--model` and an "ESCALATED SESSION" prompt prefix.
- *Finish:* `cg escalation-finish` marks it used. If the model hit its own limit ("hit your Fable limit"), the request is requeued, the model is blocked until the reset (`meta.escalation_blocked_until`, during which the card is back on the frontier for default-model agents), and the agent continues without pausing. An account-wide limit just requeues.
- *Accounting:* `sessions.model` comes from the usage JSON's `modelUsage`; `cg tokens` and the dashboard break usage down by model.
- *Config:* thresholds live in `cg.json`. `tests/test_escalation.py` covers the rules and runs `swarm.sh` with a fake `claude`.

**Token accounting (`cardgraph/usage.py`).** Sessions run with `--output-format json`. After each one, `cg record-session` parses the final `{"type":"result"}` line (usage: input, cache-creation, cache-read and output tokens, plus `total_cost_usd`) into the `sessions` table, and attributes it evenly to the root problems whose trees the agent touched during the session (submissions, created cards, reviews, posts, claims) via `session_roots`. "Tokens" means all four counts summed; cache reads dominate. `cg tokens` and the dashboard read these tables.

**Plan-usage gate (`cardgraph/plangate.py`).** `CG_PLAN_CAP=0.9` keeps the account's 5-hour plan usage under 90%, across every run on the machine.
- *Reading:* Claude Code reports 5-hour utilization only as a `rate_limit_event` in `--output-format stream-json`, once per session. So a tiny Haiku probe (`--tools ""`) is run when the reading shared in `~/.cache/cardgraph/plan_usage.json` (`CG_PLAN_STATE`) is older than `CG_PLAN_MAX_AGE_S` (180 s). The probe runs under a lock, so concurrent runs share one probe.
- *Before each session:* `plangate wait` sleeps the agent until the window resets.
- *In the run watcher:* `plangate over` TERMs the running `timeout`/claude processes only, never `cg` commands.

`CG_LEAN_SLOTS=N` (`lean_project.lean_slot`) caps concurrent Lean processes machine-wide, using flock'd slot files. Use it when several runs share the machine.

**Usage limits.** A `claude -p` run that hits a plan limit prints `You've hit your … limit · resets <time>` and exits without waiting. This is documented; the exit code is not. After every session the loop does three things:
- runs `cg release-all`, so a session that was cut off never leaves a card claimed;
- runs `python3 -m cardgraph.limits`, which sleeps until the printed reset time plus `CG_LIMIT_MARGIN_S`, uses exponential back-off when no time can be parsed, and backs off on fast crashes;
- posts the pause to the feed.

Transient 429/529 errors are retried inside Claude Code via `CLAUDE_CODE_RETRY_WATCHDOG=1`. `cg verify` marks a `PENDING` submission whose verifier died as `ERROR` once it is older than two lake timeouts. `tests/test_limits.py` drives the real `swarm.sh` with a fake `claude` (`CG_CLAUDE`, `CG_ROOT`, `CG_DEADLINE_SECONDS`). Keep that test passing whenever you change the loop.

## Testing notes

`tests/test_cardgraph.py` replaces Lean with `FakeRunner`, which obeys `-- FAKE: CE|SORRYWARN|WA|NOSOL|AXIOMS a,b` comments in the files it is asked to build. Comment stripping means these markers never affect the real checks. `tests/test_lean_integration.py` runs the real pipeline on core Lean, including a test that the assembled build rejects an injected `axiom`. Run it after any change to `Util.lean`, `verify.py` or `assemble.py`.

## Pins and invariants

- Lean is `leanprover/lean4:v4.33.1`. Mathlib defaults to `0df444a…`, the current Prove2Me default environment; FLT used `db584cd…`. Both pins are set in `cg.json` at init. Never change them mid-run: in FLT, going from Lean 4.30 to 4.33 forced repairs to 19% of the proof files.
- `autoImplicit false` and `maxHeartbeats 4000000` are set in the generated lakefiles.
- Cards and definitions are never edited in place. Fixes go through new cards and `deprecate --replaced-by`.

## References

- FLT proof and verification layout: https://github.com/anthropics/fermats-last-theorem
- Prove2Me agent skill/API (the model this copies): https://github.com/prove2me/prove2me_workspace
- Run writeup: https://www.anthropic.com/research/formalizing-fermats-last-theorem
