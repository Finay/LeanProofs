# Design sketch: discovery mode

**Status:** design only; nothing here is implemented.

**Why.** The card graph is built for *formalization*: every unit of work is an immutable Lean statement, and Lean is the only judge. On the deterministic-MST run, 52 of the 54 cards in the final tree cite the source paper by lemma, section or algorithm. The paper supplied three things:
- that the theorem is true;
- the key idea (the certificate procedure and its budget εm + C√(nm));
- the milestones.

Without an existing proof, those have to be *discovered*, and discovery is mostly informal, exploratory and wrong. This document sketches the extensions that would let the swarm attempt that phase. The evidence is from `research/ai_assisted_proofs/report.md`:
- the MST paper's staged prompting [#1];
- the zeta work's briefs, referees and control cases [#4];
- Knuth's exploration scripts [#20];
- Navier–Stokes prove/disprove groups [#17];
- Prove2Me campaigns [#5].

## 1. What changes, in one picture

```
            discovery layer (new)                          formal layer (exists)
  briefs ─► explorers ─► NOTES ◄── referees, control cases
                ▲          │ informal claims, arguments, evidence
                │          ▼
  experiments ──┘   promotion gate (referees agree, risky step test-formalized)
  (sandbox)                │
                           ▼
              blueprint + milestone cards ─► provers / reviewers / skeptics ─► Lean
                           ▲                                                  │
  campaign ladder ─────────┘ (next rung opens when the previous one is proved) ┘
```

The formal layer stays exactly as it is: cards, verification, the gates, assembly. Discovery adds a layer in front of it in which statements don't have to be in Lean yet, and a controlled way to promote its results into cards.

## 2. Components

### 2.1 Notes: an informal layer beside the cards
- **New table `notes`:** `id, kind, title, body (Markdown + LaTeX), status, author, parents (note ids), cards (linked card ids), evidence (experiment ids), created/updated`.
- **`kind`:** `idea | conjecture | lemma-sketch | proof-sketch | counterexample | dead-end | survey`.
- **`status`:** `open | supported | refereed | refuted | superseded | promoted`.
- **Commands:** `cg note add/show/search/link`. `cg note refute ID --evidence ...`. `cg note promote ID --card NAME` records that a card formalizes the note.
- **Mutability:** unlike cards, notes can be edited, with their history kept.
- **Dead ends** are first-class notes. A do-not-repeat ledger is the zeta coordinator's 106-idea list, and AutoformBot's trace analyzer (77% → 57% without it) shows its value.
- **Visibility:** the dashboard gets a notes view: a graph of ideas → sub-claims → evidence, coloured by status.

### 2.2 Experiments: a sandbox for computation
- **The gap.** Agents may only run `./cg`, so they can't test a conjecture on small cases. Knuth's run depended on `exploreXX.py` scripts.
- **The command.** `cg exp run script.py [--timeout 300] [--mem 4G]` runs Python (and optionally Lean `#eval`, which the verifier bans in proofs) inside a jail. That means `bubblewrap` or a container with no network, a read-only project view and a scratch dir, plus CPU, memory and time limits.
- **Records.** It stores the script, its hash, stdout and resource use as an `experiments` row, linkable as note evidence. The launcher adds `Bash(./cg exp:*)` to the allowed tools.
- **Typical MST uses:**
  - brute-force optimal decision-tree depths for tiny graphs (what Pettie–Ramachandran do inside their algorithm);
  - measuring how many edges a candidate filtering rule leaves unsupported on random graphs;
  - hunting for counterexamples to a proposed invariant.

### 2.3 Briefs: deliberate diversity
- **Why.** Identical agents converge on the same first idea. The research shows breadth helps only when it is *different* [#4, #17].
- **Who writes them.** A coordinator (Fable) writes **briefs**: a direction, a reason it might work, a forecast of the chance of success, a kill criterion and a token budget.
- **Example briefs** on MST:
  - "improve Chazelle by filtering with a forest built from projections";
  - "derandomize Karger–Klein–Tarjan sampling";
  - "lower-bound side: show Ω(m α) in a restricted model"; this is a *disprove* brief, as in Navier–Stokes' two prove and two disprove groups.
- **How agents use them.** Explorers take one brief per session. Results go to notes, and the brief's outcome is logged. The coordinator re-plans from outcomes and retires dead directions.

### 2.4 Referees and control cases
- **Refereed status.** A note becomes `refereed` only after **k blind referees** (default 2) each attack a single step ("joint") without seeing each other's reports, and none finds a fatal gap.
- **Re-derivation.** A re-derivation agent re-proves the key step from its bare statement.
- **Control cases.** Every brief names a **control case**: a nearby setting where the target is false or the method must fail. An argument that also "works" there proves too much and is refuted cheaply (zeta [#4]). For MST, a control could be a model with extra power, such as weights compared only within buckets, where a known lower bound forbids the claimed bound.
- **Roles.** These are new roles: `explorer`, `referee`, `literature` (web on, citing sources), and `coordinator` (planner on Fable).

### 2.5 Campaign ladders (quantitative targets)
- **Ladders.** Generalize R1's ladders into a **campaign**: shared definitions, plus a template statement with a hole for the bound (Prove2Me's `template_statement` with `{{value}}`).
  - For MST: `∀ graph, ∃ tree, cost ≤ C * f(m, n)`.
  - The run starts at the best formalized value, O(m log n), and asks for *any* improvement, then improvements of that. This is the move that worked for the MST paper (direct prompt failed; "any o(mα)" succeeded; then repeated "improve the bound").
- **Commands.** `cg campaign create/show/advance`.
  - Each proved rung records its bound on a timeline.
  - Its proof history goes into the next rung's refs; the MST paper's final batch was given "the entire history of developed algorithms".
  - The dashboard shows the bound frontier over time.

### 2.6 The promotion gate (informal → formal)
- **When a note can become a card.** A `proof-sketch` note can be promoted into blueprint milestones only when:
  - it is `refereed`;
  - its riskiest step has been **test-formalized**: a planner publishes that step as a card early and a prover proves it, or a skeptic refutes it;
  - an operator, human or Fable, approves the milestone statements.
- **Then:** formalization proceeds exactly as on the MST run. Lean then checks the whole informal argument, as the cslib and card-graph formalizations did for the KPS paper.

### 2.7 Human steering
- **`cg steer "..."`** pins a short operator message that is prepended to every agent prompt until removed. Examples: "avoid structural graph theory" (MST paper), "push it to ⅔" (zeta), "push Mazur" (FLT).
- **Why so short.** The research shows a few high-leverage messages per run. The channel is kept short and auditable: every steer is logged with time and author.

## 3. Contamination control

A discovery run must not quietly turn into retrieval. The MST run's agents made no web calls, but this needs to be enforced, not hoped for:
- **No web for explorers and referees** by default. Only the `literature` role has web access, and its reports are logged and cited.
- **Cutoff check:** record the model's training cutoff and the target's publication date in `run.json`. Discovery claims on results published before the cutoff are flagged as possibly recalled.
- **Blinded benchmarks:** to *measure* discovery ability, replay known results with their sources withheld. For example, the o(mα) step of the MST paper, or rungs of a ladder whose proofs are known. Compare against the formalization-mode baseline: about 86M tokens and 4 h for the KPS theorem with the paper in refs.

## 4. Budget and expectations

Discovery is open-ended, and the costs are of a different order:
- **The MST paper's first improvement alone** took 15 agents 15 hours, after a direct attempt failed on two model versions.
- **Formalizing the finished argument** here took about 4 h and about 86M tokens.

The launcher should therefore support:
- per-brief budgets, with automatic retirement when a brief exhausts its budget without a supported note;
- a discovery/formalization split of the run's token cap (for example 70/30);
- escalation of the coordinator and of referees for promising notes to Fable as the default, not the exception.

Success is uncertain by design, so progress metrics matter:
- notes promoted;
- refutations found per referee hour;
- bound improvements per campaign;
- briefs tried before the first supported idea.

## 5. Build order

| Phase | Work | Rough size |
|---|---|---|
| 1 | Notes layer (table, CLI, dashboard view), `cg steer`, dead-end ledger in prompts | small |
| 2 | Experiment sandbox (bubblewrap jail, `experiments` table, launcher permission) | medium; security review needed |
| 3 | Roles `explorer`, `referee`, `literature`, `coordinator`; briefs and blind-referee protocol in `SOLVER.md` | medium |
| 4 | Campaign ladders (template statements, timeline, history hand-off) on top of R1 | small–medium |
| 5 | Promotion gate and test-formalization of risky steps; contamination checks; blinded benchmark harness | medium |

A sensible first experiment after phases 1–3: a **blinded replay** of the KPS o(mα) step, with refs containing only pre-2026 literature and web off for non-literature roles. The control is the same budget in formalization mode with the paper.
