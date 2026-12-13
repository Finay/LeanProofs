# Blinded discovery run: is MST comparison complexity o(m·α)?

Run `20261207-135611`, from 2026-12-07 13:56 to 2026-12-08 12:13 JST, with the project in `~/LeanBlind/kps-o-alpha`. The design is in `docs/discovery-mode.md`, and the playbook the agents followed is `agents/DISCOVERY.md`.

## Summary

- **The target was not reached.** The swarm found no o(m·α(m,n)) bound in 22 hours and 348M tokens. Khanna–Putterman–Song report that a 15-agent team got its first o(m·α) bound, O(m·α/log(α)^{1/3}), after 15 hours. Its prompt was the same o(m·α) prompt we gave the swarm (KPS §1.4).
- **The swarm did produce a large body of refereed partial results: 40 notes, each with two blind passing reports.** Most of them are barriers, reformulations and special cases. The most notable are:
  - a lower bound **beyond m** on planar grids, T* ≥ m + n/9 − 1 ≈ 1.055·m. It was found blind, in the same week as a preprint that claims the first nontrivial lower bound, 1.641·m. That preprint is dated after the models' cutoff, and the run had no web access.
  - linear comparison complexity for graph classes of polynomial expansion with exponent < 1, and for hereditary classes with strongly sublinear separators. I found no prior statement of either.
  - an independent **rediscovery** of Pettie's O(m log α) bound for MST sensitivity analysis.
- **The blinding held.** Across 159 agent sessions and about 8,800 tool calls there were no web calls and no file access outside the blind project.
- **Nothing reached Lean.** The coordinator never promoted a sketch, even refereed special cases that would have been easy to formalize.
- **The most important process finding:** the brief closest to KPS's actual mechanism, B3 ("non-uniform derandomization inside one decision tree"), was retired unstarted. The coordinator stretched a refereed barrier (#6) beyond what it proves. KPS's procedure is not in that barrier's class.

## 1. Setup

| | |
|---|---|
| Target | `MSTB.sub_alpha`: ∀ε>0 ∃C, every multigraph has a comparison decision tree for the MSF with cost ≤ ε·m·α(m,n) + C·m on distinct weights |
| Definitions | `MSTB.Defs` (graphs, forests, MSF, decision trees, α via `Nat.find` and `ack`). The definitions left out every KPS-specific notion: supported edges, oracle trees and paths. |
| References | `refs/bibliography.md`: a neutral list of published results up to 2025. It contains no hints. |
| Agents | 8: a Fable 5.2 coordinator, 4 Opus 5.5 explorers, 2 Opus referees and 1 prover. I stopped the prover after an hour, because nothing ever reached the formal layer. |
| Blinding | no web for any role; Claude Code deny rules on the main repo and `~/.claude`; a `cg` file jail; a sandbox for experiments (no network, no `/home`) |
| Recall probe | Both models report a June 2026 cutoff. Neither knew KPS (Nov 2026), and both named Chazelle's O(m·α) as the best known bound. |
| Budget | 24 h and a 300M-token cap. The cap ended the run after 22 h. |

## 2. What the run produced

| | |
|---|---|
| Tokens | 348.2M, 16% over the cap; see §6. Fable used 20.8M, Opus 327M, and the API-price estimate is about $342. |
| Notes | 96: 40 refereed, 51 open, 2 refuted, 3 superseded. By kind: 35 lemma sketches, 17 proof sketches, 20 dead ends, 12 ideas, 10 conjectures and 2 surveys. |
| Referee reports | 163: 124 pass, 36 gap, 3 fatal. 42 notes were revised (up to 8 revisions), and 8 notes became refereed after an earlier gap or fatal report. |
| Refutations | 2, both backed by experiment: #47 (a recursion claim) and #84 (Lemma V, refuted by its own author with a counterexample family). |
| Experiments | 495 sandboxed Python runs: brute-force game values, adversary checks and soft-heap measurements. |
| Briefs | 26: 7 succeeded, 15 retired and 4 still taken at the end. |
| Formal layer | 1 card, the unproved root. Nothing was promoted. |

The first refereed notes appeared 1.2 hours in. Notes by author: agent-3 32 (14 refereed), agent-4 25 (8), agent-2 21 (10), agent-5 14 (6) and the coordinator 4 (2).

### Main lines of work

1. **Reformulations, hours 0–3.** Hypothesis K, an approximate-MSF primitive, is *equivalent* to T* = O(m) (#3, #5), so it is not a stepping stone. #8 gives exact density-profile reformulations of the target.
2. **Barriers against the obvious routes:**
   - deterministic sample-and-filter never kills an unsampled edge (#6);
   - a hard family for Chazelle's level recursion (#16);
   - passes with bounded components kill o(m) edges (#24);
   - spec-only soft heaps kill O(D²/ε) edges (#25);
   - fixed-weighting arguments can't prove lower bounds in the certified-local model (#35);
   - pure vertex insertion on K_n wastes Θ(n²) (#54);
   - pivot and threshold assemblies leak Θ(m) (#64).
3. **Special cases and a warm-up:**
   - T* = O(m) for polynomial expansion with exponent < 1 (#20);
   - T* = O(m) for hereditary classes with O(N^{1−ε}) separators (#23);
   - the β-analogue, ε·m·β + O(log 1/ε)·m (#9).
4. **Certificate size and lower bounds beyond m:**
   - N(G) = m − c(G) (#29);
   - the waste W = T* − N is minor-monotone, and T* = N exactly when there is no K4 minor (#30);
   - T* ≥ m + n/9 − 1 on planar grids (#30);
   - W(K_n) ≥ ½·log₂((n−1)!) − (n−2) (#45).
5. **Matroids and set maxima, the last 10 hours:**
   - matroid-generic bounds (#56);
   - an interleaved-circuit adversary (#57) and its ceiling (#58, #62);
   - duality and the costs of paving matroids and 2-sums (#59);
   - set-maxima frames (#66);
   - randomized set maxima (#72);
   - "Question N" for nested matroids, deterministic O(T log log T) (#95, unrefereed).
6. **Tree-cut minima (MST sensitivity):** O(m log α + n) via split-findmin (#74); the problem is equivalent to path minima in the dual matroid (#86, #87, open).

**Drift.** From about hour 12 the swarm worked on adjacent problems: matroids, set maxima, tree-cut minima and nested matroids. Each brief was a sensible follow-up to the previous one, but no brief tied the results back to α. The coordinator's last status update named no route from these results to the target.

## 3. Novelty check

Sources are listed at the end. "Not found" means my searches turned up no prior statement. That is weaker than "new": these are specialist questions, and an expert should confirm.

| Result | Swarm notes | Verdict |
|---|---|---|
| T* = O(m) for polynomial expansion (exponent < 1) and for hereditary classes with O(N^{1−ε}) separators | #20, #23 | **Not found.** The closest known results are Cheriton–Tarjan (classes closed under contraction) and Mareš (minor-closed classes, deterministic linear *time*). The swarm's classes include ones that are not minor-closed, such as subgraphs of 3D grids. Parametric MST on planar and small-separator graphs is a different problem. My reading: plausibly new as stated, modest, and likely derivable by experts with r-divisions. Note that the bound is on comparisons, not time. |
| Certificate size N(G) = m − c(G); for matroids, m − c | #29, #56 | **Folklore.** It follows from the standard verification argument: each non-tree edge must lose one comparison to its cycle. |
| T* ≥ m − c + ν_K4; T* ≥ m + n/9 − 1 on planar grids (≈ 1.055·m); W(K_n) = Ω(n log n) | #30, #45 | **Probably new, and contemporaneous.** The bibliography (state of play in 2025) said no lower bound beyond the trivial Ω(m) was known. Zadeh, *Lowerbound for Minimum Spanning Tree* (arXiv 2611.40522, 30 Nov 2026), claims "the first nontrivial lower bound", 1.641·m, on 3-connected 5-regular graphs of unbounded girth, by counting cut hierarchies. That bound is stronger than the swarm's 1.055·m, and the methods differ: the swarm used adversaries plus minor monotonicity. The preprint was posted after the models' cutoff, the run had no web, and the audit found no access to it. So the swarm reached a nontrivial constant-factor bound beyond m independently, a week after the first one was posted. **This is the result most worth an expert check.** |
| β-analogue ε·m·β + O(log 1/ε)·m | #9 | **Weaker than known.** Gabow–Galil–Spencer–Tarjan's O(m log β) is already o(m·β). It was a warm-up by design. |
| Tree-cut set minima (MST sensitivity) in O(m log α + n) via split-findmin | #74 | **Rediscovery.** Pettie (2005; JGAA 2015) proves exactly this: MST sensitivity in O(m log α(m,n)) via split-findmin. It was not in the swarm's bibliography. Whether MST sensitivity is linear, which B24 asked, is a known open problem. |
| Randomized set maxima, expected k + O(√(qk log k)) | #72 | **Known territory.** Goddard–Kenyon–King–Schulman (SICOMP 1993) give optimal randomized set-maxima algorithms. Deterministic set maxima is a classical open problem (see the overviews by Desper and by Banerjee). The swarm reached that open problem on its own (B19, B23, B25) without making progress on it. |
| N_V(F) ≤ C(q+k−1, k−1) set-maxima vectors | #62 | **A variant of known counting.** KPS's key tool is Fredman's bound e^{O(√NM)} on "maximizing patterns", cited by them as [GYY80]. The swarm's count of the same object is different and simpler, and it used the count only to *cap a lower-bound technique*. See §4. |
| Matroid KKT (randomized m + O(r log r …)); T*(M*) = T*(M); paving matroids O(m) | #56, #59 | Randomized matroid sampling is known (Karger's matroid sampling work). Duality is immediate. The paving and 2-sum costs were not found, and they are minor. |
| Question N: deterministic O(T log log T) for the extracted set of "insert 2, extract-min 1" | #95 (unrefereed) | **Not found.** It is a niche problem the swarm defined itself, and the nearest literature is selectable heaps and multiple selection. Unrefereed. |

Overall: about one result worth an expert check (the grid lower bound), two plausibly new special-case upper bounds, and one clean rediscovery of a published bound (Pettie's). The rest are folklore or known.

## 4. Comparison with what KPS actually did

KPS's first o(m·α) result came from the same o(m·α) prompt we used, with a 15-agent team running for 15 hours. Their final O(m) proof, which we formalized as `MSTUB.linear` in 3.9 h and 86M tokens with the paper in hand, rests on two ideas:
- a certificate procedure with spokes, portals and projection;
- above all, a **non-uniform choice of schedule**. The number of possible "histories" is bounded using Fredman's count of set-maxima maximizing patterns, so a single good deterministic schedule exists and can be hard-wired into the decision tree with no comparisons.

The blind swarm came near both ingredients and used neither:
- **Set-maxima pattern counting appeared** (#57, #62), and it was used only to show that an *adversary* can't prove more than m + O(r log(m/r)).
- **The non-uniform derandomization brief was killed before anyone worked on it.** B3, "non-uniform derandomization of KKT inside one decision tree", was retired unstarted. The reason recorded was that barrier #6 "meets this brief's kill criterion: … a non-uniform decision tree is exactly such a deterministic adaptive scheme". But #6 covers schemes that compute forests of samples and never activate the rest. KPS's procedure processes every edge (find or project), so it lies outside #6's class. A correct barrier was applied beyond its scope, and the coordinator's kill decision was never refereed.
- **The swarm spent a brief on structural graph theory.** B6(c), notes #20 and #23, is exactly the direction KPS's authors told their model to avoid, their largest human intervention. Our run had one operator steer, about output size, and none on mathematical direction.

## 5. How the process performed

**What worked:**
- **Blind refereeing caught real errors.** Two refutations were backed by counterexample experiments. Fatal reports kept #55 (the conditional barrier for ID-Chazelle) blocked through three revisions. Referees caught a revision that hadn't addressed the original objection. 36 gaps led to revisions.
- **Briefs with kill criteria made the swarm abandon routes for stated reasons.** There are 20 dead-end notes, each with its reason, and the dead-end ledger was consulted.
- **The sandbox was used heavily:** 495 experiments, including a real Kaplan–Tarjan–Zwick soft-heap implementation to test passes, and exhaustive minimax game values.
- **Blinding held, and was auditable.** Every flag during the run had a benign cause:
  - the `./cg` wrapper showed the repo path;
  - agents tried to read their own oversized tool outputs (blocked by the deny rule; fixed with a steer);
  - one agent tried a Claude Code memory write (blocked);
  - my own isolation test.

**What didn't:**
1. **Kill decisions weren't checked.** See §4: one over-reach removed the most promising direction. Retiring a brief because of a barrier should require the barrier's scope to be checked against the brief, by a referee.
2. **Drift off the target** for the last ~10 hours. Briefs need a stated link to the target, and the coordinator should report "distance to target" each round.
3. **The promotion gate was never used.** #20 and #23 were refereed proof sketches with formalizable cores, but the coordinator didn't promote them, so the prover sat idle for 21 hours.
4. **Brief bookkeeping was wrong.** The automatic budget retirement records "token budget exhausted without a refereed result" even when the brief *has* refereed notes. That happened for 7 briefs: B8, B11, B12, B13, B19, B20 and B22.
5. **The token cap overshot by 16%** (348M against 300M). The cap is checked between sessions, and explorer sessions ran up to about 4.4 h.
6. **The referees are the same model as the authors.** Both are Opus 5.5, so their blind spots are correlated. Only the coordinator was Fable, and it wrote just 4 notes.
7. **The dashboard showed misleading agent states:** idle explorers and referees appeared as "waiting for an open card".

## 6. Cost compared with the formalization baseline

| | Formalizing KPS (`MSTUB.linear`) | Blind discovery (this run) |
|---|---|---|
| Inputs | the paper plus a blueprint | a neutral bibliography up to 2025 |
| Wall time | 3.9 h | 22.3 h (stopped by the cap) |
| Tokens | ~86M | 348M |
| Outcome | 54 Lean cards, root proved and assembled | 40 refereed informal notes, no Lean |
| Target reached | yes | no |

KPS's first o(m·α) needed 15 agents for 15 hours, about 225 agent-hours, on Astra 6.2 at Ultra/Max effort. This run used 7 working agents for 22 hours, about 155 agent-hours, of which 5 were explorers. That's comparable scale but not more, so the miss is not strong evidence of a capability gap. The process failures in §5 (the B3 kill and the drift) are more actionable than the scale difference.

## 7. Recommendations for the next discovery run

1. **Referee kill decisions.** `brief close --status retired` citing a note should open a referee task: "does note N's class contain this brief's direction?"
2. **Anchor to the target.** Each brief states its route to the root, and the coordinator's status update must say which brief currently has the shortest route. A brief with no route needs a stated reason, such as a barrier.
3. **Promote automatically.** When a refereed proof sketch has a self-contained statement, create its card and wake a prover.
4. **Fix the bookkeeping and enforce the cap:**
   - budget retirement records the brief's refereed notes;
   - per-session `--max-budget-usd` derived from the cap that remains;
   - state labels for discovery roles in the dashboard.
5. **Diversify referees:** at least one referee on a different model (Fable), or a "scope referee" role for barriers.
6. **Try the KPS-style human steer** as a controlled variant: the same run with one line ("avoid structural graph theory"), to measure what a single expert intervention buys.
7. **Repeat with a second, independent blinded target**, so lessons don't overfit to MST.

## Sources

- Khanna, Putterman, Song, *A Deterministic Linear Time Algorithm for Minimum Spanning Tree*, arXiv 2611.31187: §1.2 (Fredman's maximizing patterns, the schedule by counting histories) and §1.4 (AI acknowledgments). The local copy is `problems/mst_linear/refs/paper.txt`.
- R. Zadeh, [*Lowerbound for Minimum Spanning Tree*](https://arxiv.org/abs/2611.40522), arXiv 2611.40522 (30 Nov 2026).
- S. Pettie, [*Sensitivity Analysis of Minimum Spanning Trees in Sub-Inverse-Ackermann Time*](https://arxiv.org/abs/1407.1910) ([JGAA 2015](https://www.jgaa.info/getPaper?id=365); [split-findmin](https://www.eecs.umich.edu/~pettie/papers/sf-JGAA.pdf)).
- Goddard, Kenyon, King, Schulman, [*Optimal Randomized Algorithms for Local Sorting and Set-Maxima*](https://epubs.siam.org/doi/10.1137/0222020), SICOMP 22(2), 1993.
- R. Desper, [*The Set-Maxima Problem, an Overview*](https://archive.dimacs.rutgers.edu/TechnicalReports/abstracts/1998/98-05.html), DIMACS TR 98-05; I. Banerjee, [*The Set-Maxima Problem*](https://math.gmu.edu/~geir/CAGSabstracts/Spring18/Indranil-Banerjee-spr18.pdf).
- M. Mareš, [*Two linear time algorithms for MST on minor closed graph classes*](https://eudml.org/doc/249321).
- Pettie, Ramachandran, [*An Optimal Minimum Spanning Tree Algorithm*](https://web.eecs.umich.edu/~pettie/papers/jacm-optmsf.pdf), JACM 2002.
- Brodal et al., [*Selectable Heaps and Optimal Lazy Search Trees*](https://arxiv.org/pdf/2011.11772), for Question N's nearest neighbours.

Run data: `~/LeanBlind/kps-o-alpha/.cg/cards.db` (notes, reports, briefs, experiments). Browse it on its dashboard: `cd ~/LeanBlind/kps-o-alpha && ./cg dashboard --port 9001`.
