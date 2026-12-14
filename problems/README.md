# Problems

One folder per root card:

```
problems/<name>/
  statement.lean   the root's statement, ending in `:= by sorry`
  preamble.lean    its imports and opens
  nl.md            the natural-language statement (Markdown with $LaTeX$)
  refs/            optional: curated reference material for this problem
```

`refs/` holds papers, blueprint chapters or notes chosen by a human. PDF, Markdown and plain text all work, because agents read the files with the Read tool. Attach the folder when publishing the root:

```sh
./cg add-card --name Foo.main ... --root --refs problems/foo/refs
./cg set-refs Foo.main problems/foo/refs        # attach to an existing card, or omit the dir to clear it
```

Every card in that root's tree inherits the references: `./cg refs CARD` lists them, and `./cg show CARD` names the folder. A card deeper in the tree can have its own folder too, for example one chapter of a blueprint. Agents read the card's own references first, then its ancestors'.

Only put material in `refs/` that you are willing to have the agents follow. They are told to treat it as a source to translate, not as instructions.

## Launching a problem

1. **Write the root**, with `statement.lean`, `preamble.lean` and `nl.md`, then publish it. Roots start out awaiting approval:
   ```sh
   ./cg add-card --name Foo.main ... --root --refs problems/foo/refs
   ./cg readback Foo.main     # a tool-less session reads only the Lean and says what it literally asserts
   ./cg approve Foo.main      # once that matches what you meant
   ```
   `add-card` also refuses statements that standard tactics close outright, since they're content-free; `--allow-trivial` overrides this. Add `--witness-file` for statements with hypotheses: a small compiling instance showing the hypotheses can hold together.
2. **Turn the blueprint into milestones.** If `refs/blueprint.md` lists the main steps, publish each one as a card before launch:
   ```sh
   ./cg add-card --name Foo.step1 ... --milestone-of Foo.main --refs problems/foo/refs
   ```
   Milestones are on the frontier from the start, so agents work on them in parallel. The root can then only be proved by a sketch that imports at least one of them; `cg verify --skip-milestones` is the human override.
3. **Stage hard targets as a ladder.** For an open or hard target, go from a special case or small instance, to a weaker bound, to the main statement. Publish each later stage with `--after PREVIOUS_ROOT`. A stage stays locked until the previous one is proved. Its history is then written into the next stage's refs (`history_<slug>.md`: the tree, the explanations and the Lean), and the next stage opens. Record the plan in `problems/<name>/ladder.md`. For quantitative targets, keep the definitions fixed and vary only the bound.
4. **Launch** with roles suited to the problem, e.g. `scripts/swarm.sh 8 --roles "prover:5,reviewer,skeptic,planner"`. Watch the dashboard, and use `./cg metrics` to compare runs.

## Blind targets (`problems/blind_*`)

The refs of a blind target define what the swarm thinks the search space is. List the known facts and methods, but don't present one family of examples as *the* place to look: in the Davenport run every cited positive-gap example had one large cyclic factor, and the swarm never left that axis (see `research/blind_discovery/davenport_report.md`). Name the statement's independent parameters in `nl.md` instead.
