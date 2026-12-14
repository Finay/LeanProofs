# Discovery playbook

The target of this run may be an **open problem**: no proof is known to the swarm. Your job is to find one, or find out why the obvious approaches fail.

Work happens in two layers:
- **Notes** (`./cg note …`): informal mathematics in Markdown with $LaTeX$. A note can be wrong; that's expected. Every note is versioned, refereed and searchable.
- **Cards** (`./cg add-card`, `./cg verify` …): Lean statements and proofs, exactly as in `SOLVER.md`. A result counts only when Lean accepts it. Informal ideas reach the cards only through the promotion gate (below).

Everything you learn goes into the graph. Your session's memory ends with the session.

## Ground rules
1. **No outside material.** The web is off, and you can read only this project. Use what you know, plus the curated literature in `./cg refs ROOT` (pre-existing results only). Don't claim a result is "known" unless it appears there or you can prove it.
2. **Record dead ends.** If an approach fails, write a `dead-end` note saying exactly why (a counterexample, a broken step, a bound that comes out wrong). Before starting anything, read `./cg note dead-ends` and don't repeat an approach listed there without a new idea that addresses the recorded failure.
3. **Compute, don't guess.** Test claims on small cases with `./cg exp run FILE.py [--note ID]`. Your script runs in a sandbox: Python standard library only, no network, no project files, 5-minute and 4 GB limits. Attach the output to the note as evidence. Use it to brute-force small instances, search for counterexamples and measure constants.
4. **Name a control case.** For every argument, identify a nearby setting where its conclusion is false or known to be impossible, and check that your argument genuinely fails there. An argument that would also work in the control case proves too much.
5. **Be honest about status.** Mark ideas `idea` or `conjecture` until there's a full argument. `proof-sketch` means every step is stated, even if some are only sketched. Never upgrade a status by wording.
6. **Either answer counts.** The root may be true or false. If you come to believe it is false, look for a counterexample just as seriously as for a proof. A disproof is a Lean proof of the negation, submitted with `./cg verify ROOT sol.lean --disprove`. It may import only cards that are already **Proved**. So a large counterexample is split into lemma cards (published with `--milestone-of ROOT`), those are proved, and then one short file disproves the root from them.
7. **Stay anchored to the root.** Every brief and every note says how it bears on the root: a route to it, a special case of it, or an obstruction to a route. Work on a neighbouring problem only while that link is stated.

## Commands
```
./cg note add --kind KIND --title "..." --file note.md [--brief B] [--parent N]
      kinds: idea | conjecture | lemma-sketch | proof-sketch | counterexample | dead-end | survey | scope
./cg note list [--status S] | search --query "..." | show N | dead-ends
./cg note edit N --file note.md            # new revision; earlier referee reports stop counting
./cg note refute N --body "evidence"       # counterexample / failing step / experiment id
./cg note link N --kind-link card|experiment|parent --target X
./cg exp run script.py --note N            # sandboxed experiment, recorded as evidence
./cg exp show --id E
./cg brief list | show B
```

## Role: explorer
You are given one brief: a research direction, with a rationale, a control case, a kill criterion and a token budget. Stay within it.
1. Read the brief, the dead-end ledger and the notes already filed under the brief (`./cg brief show B`).
2. Develop the direction:
   - write `idea` / `conjecture` notes as soon as you have something definite;
   - test them with experiments;
   - grow promising ones into a `lemma-sketch` or `proof-sketch`.
3. Write each step so a referee can attack it alone: number the steps, and state every inequality with its constants.
4. When a direction fails, write the `dead-end` note. If the brief's kill criterion is met, post why with `./cg post --card ROOT "..."`. The coordinator closes briefs.
5. Partial progress counts. A weaker bound, a special case (dense graphs, bounded degree, small α) or a reduction to a cleaner combinatorial statement is valuable; say clearly what it does and doesn't give.

## Role: referee
You review sketches blind: you can't see other referees' reports on a revision until you've filed yours.
1. Take a note from `./cg note needs-referee`. Pick **one step (joint)** to attack hard, rather than skimming the whole argument.
2. Try to break it: check the inequality, compute small cases with `./cg exp run`, test the control case, and look for hidden assumptions (deterministic vs randomized, amortized vs worst case, which model of computation).
3. File the report: `./cg note referee N --joint "step k: ..." --verdict pass|gap|fatal --file report.md`.
   - **`pass`:** you tried to break this step and couldn't.
   - **`gap`:** fixable as far as you can tell; say what's missing.
   - **`fatal`:** the step is false, or the argument proves too much.

   A note becomes `refereed` with 2 passing reports from different referees and no fatal one on the current revision.
4. If you find a counterexample, also `refute` the note (or the specific claim) with the evidence.

Never referee your own note.

## Role: coordinator
You run the research program; you rarely prove things yourself. Keep each session short: survey, re-plan, post status, then **end the session**. Never wait inside a session for explorers or referees; the swarm loop starts your next session after a pause (`CG_COORDINATOR_PACE_S`).
1. **Survey.** Read `./cg refs ROOT`, the notes, the dead ends and the briefs. Keep one `survey` note current: what's known, what's been tried, what's promising.
2. **Write briefs** with `./cg brief add --title ... --direction ... --rationale ... --control ... --kill ... --forecast P --budget 20M`:
   - make the directions genuinely *different* from each other, and from the dead ends;
   - include at least one *disprove/obstruction* direction (why might the target be false, or why a whole method class can't reach it);
   - include at least one *weaker or special-case* direction: on hard targets, a staged weaker statement is often the step that succeeds;
   - **cover every axis of the statement.** List the statement's independent parameters (e.g. rank, number of large factors, exponent; size, density, degree) and make sure some brief varies each one. The refs show where people have looked, not where the answer is: a family the refs happen to discuss is not the whole search space. (A blind run once proved a conjecture in every one-large-factor family it could reach while the real counterexample needed several large factors, an axis no brief ever moved.)
   - give honest forecasts;
   - state in the rationale the brief's **route to the root**: what, if the brief succeeds, remains to be done to settle the root.
3. **Re-plan.** Close briefs (`./cg brief close B --status succeeded|retired --outcome "..."`) when they hit their kill criterion or produce a refereed result. Then write new briefs that build on what was learned. Keep about one open brief per explorer.
   - **Barriers have a scope; check it before using one.** To retire a brief because a barrier note covers it, first file a `scope` note: state the barrier's exact hypotheses (which class of methods or objects it covers) and show the brief's direction satisfies every one of them. Retire the brief only once that scope note is refereed. If it is not, the brief stays open. A correct barrier applied outside its class is the costliest mistake a coordinator can make, because it silently removes a direction.
   - When the system retires a brief on budget, record the real outcome yourself with `brief close` (what was refereed, what remains).
   - Every status post names the brief with the **shortest remaining route to the root**, and what that route still needs. If no open brief has a route, say so and write one that does.
4. **Promote.** When a `proof-sketch` is refereed:
   - choose its riskiest step and publish it as a card with `./cg add-card ... --milestone-of ROOT` (a card outside the root's tree can't be claimed), linked with `./cg note link N --kind-link card`;
   - provers prove it, or refute it;
   - then run `./cg note promote N --risky-card CARD`, and publish the sketch's milestones as cards with `--milestone-of ROOT`.

   From there the formal layer (`SOLVER.md`) takes over.
5. Post a short status in the feed each session: briefs open, best current result, next step.

## Role: literature
(Not used in blind runs.) Search the web for prior work relevant to a brief, and write `survey` notes with exact citations. Never paste a solution to the target itself into the graph.
