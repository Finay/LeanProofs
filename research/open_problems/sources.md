# Where to find open targets (after the Graffiti 402 rediscovery)

Graffiti 402 was "open" on its source list but had already been refuted in two open pull requests on google-deepmind/formal-conjectures. The Erdős and Graffiti lists are now raced by several automated efforts at once. A win on them is weak evidence about the method and probably a rediscovery. A good target source has three properties:

1. **Long human attention.** Problems that experts have posed and looked at for years, so that solving one means something.
2. **Little automated attention right now.** Few or no entries in the formalization repositories, and no open pull requests or issues on them.
3. **Fits the swarm.** The statement can be written in Mathlib with small definitions, and there is a finite or computable angle (search, small cases), which is where every success so far came from.

## How much attention each source gets (formal-conjectures clone of 18 December 2026)

| Source | Entries in formal-conjectures | Human attention | Verdict |
|---|---|---|---|
| Erdős problems | ~1,220 plus a steady stream of PRs | high | **avoid**: raced |
| Written on the Wall II (Graffiti) | ~95 plus open PRs | low to medium (machine-generated conjectures) | **avoid**: raced, and the register lags behind |
| OEIS conjectures | ~96 | low | avoid (low value) |
| Kourovka Notebook (group theory, since 1965) | 62 files, plus 44 issues and 40 open PRs | **very high**: every problem is dated and signed, and solutions are recorded in later editions | **best option**, but only problems that are not yet in formal-conjectures, its issues or its PRs; formalization started in 2026 and is speeding up |
| Open Problem Garden (graph theory and combinatorics) | 3 mentions | medium to high (older and curated, but not updated) | good; check each problem's status in the literature |
| Open-question sections of recent papers (Electron. J. Combin., Combinatorica, arXiv math.CO) | few | low to medium | fine for the pre-registered batch, weak as open targets |

The Kourovka attention is real but narrow. DeepMind's AI co-mathematician helped resolve Problem 21.10 (Lackenby, May 2026, arXiv 2605.06651), and formal-conjectures has been adding Kourovka files since January 2026.

## Proposed selection protocol (do this per target, before launch)

1. **Choose:** from the current Kourovka edition (arXiv 1401.0300, latest version) or the Open Problem Garden, take problems posed at least 5 years ago that are still marked open.
2. **Drop raced problems:** drop anything that appears in:
   - formal-conjectures files, issues or open PRs (`gh search` on the problem number and on key words);
   - erdosproblems.com;
   - an arXiv paper from 2026 (search the problem number together with "Kourovka").
3. **Keep computable problems:** keep those with a finite or computable side, for example:
   - "does a finite group with property X exist";
   - bounds checkable on small groups or graphs;
   - a construction that a counterexample would need.

   Drop problems that need heavy machinery missing from Mathlib, such as classification-of-finite-simple-groups-level facts, or algebraic groups.
4. **Write and check the card:** run read-back, the triviality probe and a small-case search (as for 384b and 402), then the recall probe.
5. **Record it:** add the check results (date and searches made) to `problem.json`, so the novelty claim can be audited later.

**Caveat on fit:** for group theory the sandbox has Python but not GAP, so small-group searches would need a GAP install inside the sandbox image. Mathlib's finite group theory is solid for p-groups, Sylow and solvability, and thin for the character theory and simple-group facts that many Kourovka problems use.
