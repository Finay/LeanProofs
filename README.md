# LeanProofs

A local swarm of headless Claude Code agents that proves theorems in Lean 4. Lean is the only judge. The setup copies Anthropic's formalization of Fermat's Last Theorem ([anthropics/fermats-last-theorem](https://github.com/anthropics/fermats-last-theorem)) and the [Prove2Me](https://github.com/prove2me/prove2me_workspace) card model:

- **Cards:** shared state is a DAG of immutable theorem-statement *cards* in SQLite (`.cg/cards.db`).
- **The `cg` CLI:** agents work only through it: claim a card, prove it, disprove it, or reduce it to new lemma cards (a *sketch*).
- **Verification:** every submission is compiled against Mathlib and checked for an exact type match and for the axioms it uses. A card becomes Proved when one of its accepted proofs has all its lemmas proved.
- **End-to-end check:** a Proved root is only a claim until `cg assemble ROOT --build` rebuilds the whole tree as one Lean project. That build fails unless the root rests on exactly `propext`, `Classical.choice` and `Quot.sound`.

## Results

Each folder in `proofs/` is a standalone Lean project that passed that check:

| Root | What it proves |
|---|---|
| `Imo1988Q6.main` | IMO 1988 Problem 6 |
| `Imo2001Q6.main` | IMO 2001 Problem 6 |
| `SylvesterGallai.main` | Sylvester–Gallai theorem (coordinates in ℝ²) |
| `Legendre.three_squares` | Legendre's three-square theorem, via Ankeny's proof (7 cards) |
| `MSTLB.nondet_lower_bound` | #non-bridge edges ≤ 2·#comparisons for any comparison certificate of an MST |
| `MSTUB.linear` | **The deterministic comparison complexity of minimum spanning forests is O(m)** (Khanna–Putterman–Song 2026); with `MSTLB.nondet_lower_bound`, Θ(m). Linear *time* then follows from Pettie–Ramachandran (2002, cited, not formalized). 54-card tree incl. Komlós's path-maxima lemma (`MSTUB.komlos`) and the paper's certificate procedure (`MSTUB.certificate`); proved in about 4 hours by 8 agents, ~86M tokens. An independent formalization in cslib's comparison-query model was completed earlier, on 2026-12-01 ([cslib-frontier #8325](https://github.com/cslib-community/cslib-frontier/issues/8325)); our agents made no web calls and worked only from the paper |
| `MSTUB.boruvka_bound`, `MSTUB.compile_oracle` | O(m log n) comparisons (ladder rung 1); inlining exact-MSF oracle calls |

To rebuild one, inside its folder: `lake exe cache get && lake build`. Lean 4.33.1, with Mathlib pinned in `lake-manifest.json`. `PROOF-TREE.md` lists the cards and `MANIFEST.json` the submissions.

## Using it

Requires Python 3.10+, [elan](https://github.com/leanprover/elan) and the `claude` CLI.

```sh
./cg init                                   # database + Lean mirror with prebuilt Mathlib
./cg add-card --name Foo.main --statement-file s.lean --preamble-file p.lean \
    --nl-file nl.md --source "..." --root --refs problems/foo/refs
scripts/swarm.sh 4                          # 4 agents, detached; 7-day deadline, 200M-token cap
./cg dashboard                              # live view on 127.0.0.1:9000
./cg assemble Foo.main --build              # end-to-end check once the root is Proved
python3 -m pytest                           # tests
```

The workflow follows lessons from other AI-assisted proofs (`research/ai_assisted_proofs/`): staged ladders of roots, blueprint milestones, checks against restated and content-free cards, blind read-back before a root goes live, per-card failure memory, and prover, reviewer, skeptic and planner roles.

Agents stuck on a card can ask for one session on a stronger model (Fable). This needs repeated failures and a reason, and is granted only while the run's token budget has room; see `CLAUDE.md`.

`docs/discovery-mode.md` sketches how the system could attempt results without an existing proof.

`problems/` holds each root's statement, plain-language text and optional reference material. `agents/SOLVER.md` is the agents' playbook. `CLAUDE.md` documents the architecture.

## License

MIT (see `LICENSE`). See `NOTICE`: `cardgraph/lean/CG/Util.lean` adapts Apache-2.0 code from [anthropics/fermats-last-theorem](https://github.com/anthropics/fermats-last-theorem); that notice is kept in the file.
