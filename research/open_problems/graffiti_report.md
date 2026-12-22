# Open-problem runs: Graffiti (Written on the Wall II) 384b and 402

These two runs pointed the blind discovery swarm at conjectures listed as open, which sets them apart from the pre-registered batch (`research/blind_discovery/`). Each was formalized from DeLaVina's *Written on the Wall II* register (problem directories `problems/open_wow384b` and `problems/open_wow402`). Each launched on 19 December 2026 with 8 agents, no web access and a 300M-token cap. The same blind harness was used, though recall is moot when no answer exists.

| Target | Outcome | Time | Tokens | Cost (est.) | Sessions |
|---|---|---|---|---|---|
| 402 | Disproved in Lean; end-to-end check passed. **Not new** (see below) | 7 min to the accepted disproof | 5.6M | ≈ $12 | 5 |
| 384b | Root open at the deadline; 37 refereed notes of partial results, no Lean | 2 runs, about 25 h of agent time in total | 456.9M | ≈ $509 | 95 |

The costs are estimates. Sessions recorded by the loop have their real cost. Sessions filled in from transcripts by `cg import-usage` carry no cost, so the table charges them at the run's average dollars per token.

## 402: a rediscovery, and a lesson in choosing targets

The coordinator (agent-1, on Fable) found a 13-vertex counterexample by search in its first session: two triangles on a hub plus a K₈ with three vertices joined to the hub (γ₂ = 5 > 4). The same session wrote the Lean disproof (7,840 characters), which was accepted 6.9 minutes after launch. `cg assemble WOW.conjecture402 --build` now handles disproofs. It passes and reports `[propext, Classical.choice, Quot.sound]`.

**The conjecture was already refuted.** Two open pull requests on google-deepmind/formal-conjectures disprove it: #10214 (11 December, an 11-vertex counterexample) and #10549 (15 December, a 13-vertex counterexample found with Gemini). The register had not been updated. So the result is an independent rediscovery, not new mathematics. It still shows that the pipeline, from search through the Lean disproof to the end-to-end check, works on an open target in minutes.

**Lesson:** an "open" list can be days behind the work. Before choosing a target, search the open pull requests and issues of the formalization repositories (formal-conjectures, erdosproblems.com threads), not just the list. Targets that many automated efforts are attacking at once, as the Graffiti and Erdős lists were in December 2026, are races. A race says little about the method, and a win there is most likely a rediscovery.

## 384b: substantial partial results, root open

**The conjecture:** for connected G on n > 2 vertices, 2γ₂(G) + |T(G)| ≤ 2n. Here γ₂ is the 2-domination number and T(G) is the set of distinct per-vertex triangle counts. The notes write s(G) = n − γ₂(G) for the largest set whose vertices each have two neighbours outside it. The conjecture is then s ≥ ⌈|T|/2⌉.

The first run was paused after about 50 minutes, at the operator's request. It was relaunched on 20 December at 03:37 for 22 h and ended at its deadline. The work is entirely informal: 83 notes (37 refereed, 9 refuted, 37 still open), 524 sandbox experiments, and no Lean cards.

**Refereed results** (note numbers from the run's database):
- **Theorem A** (#1): 2γ₂ + |T| ≤ 2n + 2 for every graph, the conjecture with an additive slack of 2. The proof is a max-cut argument on the vertices of degree ≥ 3. Theorem A″ (#9) settles a canonical unbalanced case.
- **Reduction to Lemma Z** (#5, Theorem R; made pointwise in #30, Theorem R\*): the conjecture follows from Lemma Z, which says that if every vertex lies in a triangle then |T| ≤ 2s − 1. A counterexample to the root yields a Lemma Z counterexample whose core is no larger.
- **Small |T| and families:**
  - #7 proves the root for |T| ≤ 4.
  - #12 settles triangle-free, unicyclic, max-degree-≤3, regular and complete multipartite graphs.
  - #30 proves the root for every graph with at most 8 vertices of degree ≥ 3, and for |T| ≤ 10.
- **Large |T|** (#17 Theorem T and #29 Theorem T′, random set plus alteration, with exact rational arithmetic in the numerical step):
  - the root holds whenever |T| ≥ 66;
  - a counterexample has at most 63 vertices of degree ≥ 3, unconditionally.
- **Structure of a counterexample:**
  - #25 Theorem E and #33 Theorem EAR: a core plus at most ⌈m/2⌉ "ear units", with s(G) given exactly by an optimum over the core.
  - #54 Lemma U′ / L_d: at most about √(2m) core vertices of low degree.
  - #60 Lemma Q′: core minimum degree ≤ 7.
  - #22 Theorem C: Conjecture B holds for minimum degree ≥ 5.
- **Base case** (#41, which corrects #28 after a referee refuted its equality lists): the root holds for every connected graph on ≤ 10 vertices. The 10-vertex case relies on two proved reductions. Lemma Z holds for n ≤ 9 (#40).

**What remains:**
- Lemma Z itself, i.e. the band of 9–63 vertices of degree ≥ 3 with |T| ≤ 65;
- in particular, the "ear residual" (#50, #52, #53, the MIX and MIX-STAR conjectures) and the even-core case (#58).

Refuted notes record the dead ends: Conjecture 2DOM (#44, #45), EAR-SEL (#67), COMBINE (#70), D2 (#55), and the local-max-cut method in general (#14).

**Assessment:**
- Theorem A, the reduction to Lemma Z, the |T| ≥ 66 bound and the finite-core structure would be a reasonable research note if they hold up. Each is refereed only by the swarm's own blind referees, not by a human.
- Before anyone relies on them, Theorem A, Theorem R/R\* and Theorem T need a human check, or better, a Lean formalization. Theorem A and the |T| ≤ 4 case look within reach of the card graph.
- No novelty check has been done.

**Spend.** The run went over its 290M cap: run 2 alone used 406M tokens. Sessions killed by the 3-hour wall-clock limit reported no usage, so the cap check never saw them. Eleven of those sessions spent the whole 3 hours retrying account-wide 429 rate-limit errors, so they used no tokens but did block their agent slots. Fixed: `swarm.sh` now backfills a killed session's usage from its transcript right away (`cg import-usage`), so the cap sees it. `tests/test_limits.py` covers this.

**Audit** (transcripts of all 95 sessions): no web calls and no paths outside the project. Four tool errors mention permissions. The two explicit denials were `ls` commands that included the agent's own Claude Code memory folder, which is blocked by design.
