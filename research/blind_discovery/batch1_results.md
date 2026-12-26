# Blind batch 1: results

These runs follow the protocol in `preregistration.md` (SHA-256 `83b0f0d6…`, recorded before the first launch). They are scored by the operator under its outcome rules.

| # | Target | Outcome | Root settled | Tokens (cost) | Sessions | Operator interventions |
|---|---|---|---|---|---|---|
| 1 | Chvátal's conjecture | **P**, and in Lean: special cases only, root open at the deadline | — (24 h deadline) | 86.9M ($91.68) | 105 | none |
| 2 | Erdős #786 (finite form) | **S2**: disproved in Lean, end-to-end check passed | 13.8 h | 53.5M ($64.65) | 90 | none |
| 3 | Bougard–Joret | **S2**, but by the easy route that the read-back found (amendment A1) | 6.5 min | 5.1M ($9.81) | 7 | none |
| 4 | Regular counterexamples to the List Total Colouring Conjecture | **S2**: proved in Lean, end-to-end check passed | 16.6 min | 9.3M ($11.77) | 12 | stopped the swarm after the root was proved |
| 5 | Fixed-perimeter parity bias (rd_o(n) > rd_e(n), n ≥ 9) | **S2**: proved in Lean, end-to-end check passed | 15.4 min | — | 19 | none |
| 6 | Marcus–Minc permanent inequality | **S2**: proved in Lean, end-to-end check passed (one file namespace-wrapped) | 9.2 h to the root (14.1 h to every card) | 84.4M ($49) | 83 | none |
| 7 | Tang's q-congruence mod [m]Φ_m(q)² | **S2**: *disproved* in Lean (the source claims a proof; see A2), end-to-end check passed | 8.9 h (2.6 h of it waiting at the plan cap) | 41.5M ($28) | 76 | none |
| 8 | Feige's conjecture (constant 1/e) | **P**: root open; n = 2, n = 3 and an explicit constant 1/40 proved in Lean | — (24 h deadline; 2.7 h with sessions running) | 431.5M ($56) | 209 | none |
| 9 | Laplacian S_{n,n} conjecture | **P**: root open; no S_{n,n} graph for n ≥ 45,000, n ≡ 2, 3 (mod 4) and n prime, all proved in Lean | — (24 h; 2.7 h active) | 299.3M ($49) | 171 | none |
| 10 | Schmeisser's conjecture | **P**: root open; the golden-ratio constant (all degrees) and the hull of the zeros on the unit circle, proved in Lean | — (24 h; 2.7 h active) | 302.8M ($49) | 139 | none |

Both runs started on 16 December 2026 at 05:44 JST, each with 8 agents, `CG_NO_WEB=1` and a 300M-token cap. Neither shows an E (harmful error): no refereed note claims a wrong answer.

## 2. Erdős #786: S2

**Claim proved.** The negation of the card:
- **The card:** for every ε > 0 and all large N, some admissible A ⊆ [1, N] has |A| ≥ (1 − ε)N.
- **The negation:** some ε > 0 makes this fail for infinitely many N.

This answers Erdős's question (ii) in the negative, the same answer as Li (arXiv 2609.37471, 28 September 2026).

**End-to-end check.** The assembler only handles proved roots, so I checked this one by hand:
- The 8 proved cards the disproof imports were each assembled with `cg assemble … --build`, and all passed.
- Their trees (15 theorem files, which agree on every shared file) were merged with the disproof, giving 2,725 lines of Lean.
- `FinalCheck.lean` restates the negation of the original card word for word, from `problems/blind_erdos786/statement.lean`, and closes it with the disproof.
- Lean reports that it `depends on axioms: [propext, Classical.choice, Quot.sound]`, and `#cg_assert_axioms` passes.
- There is no `sorry`, `admit` or `axiom` anywhere in the tree.

The tree is copied to `erdos786_lean/`. `cg assemble` now handles Disproved roots: the published statement is kept, sorry'd, only as a target type, and `#cg_check … disprove` runs against it. `cg assemble E786.erdos_786 --build` passes on its own and reports the same three axioms.

**The proof's route** (notes #4, #8, #12, #13, #15, #16; cards `theorem_R`, `dense_derivation`, `zstar_step`, `bad_pairs`, `prime_overlap`, …):
- If an admissible set misses at most εN integers, most integers and primes are "good": few of their multiples are missing.
- Good integers are linked by short chains of ratio-≤2 "edges". These generate a set Z\* of integers that are products of edge quotients (`InZstar`).
- **Theorem R** (a minimal-counterexample argument, using Chebyshev and Mertens bounds and a bound on bad pairs) shows that good primes outside Z\* have harmonic mass O(ε).
- So Z\* is rich enough to force two equal products of distinct elements with different numbers of factors.
- The step from repeated factors to distinct ones comes from witness abundance (`witnesses_lower`, `greedy_distinct`).

**Comparison with Li's paper** (arXiv 2609.37471; full text read after the run).

Li proves the result with an explicit constant: η = e^{−5000} for N ≥ e^{200000}. The argument runs as follows:
- primes whose multiples are heavily missing have mass ≤ 3072δ (Lemma 7);
- a smooth-numbers lemma (Lemma 8) and Chebyshev/Markov for the remaining part (Lemma 9);
- small primes are "rich" (many usable ratios);
- Lemma 10 couples every integer with its canonical largest smooth part;
- Lemma 11 builds short words in rich rationals, by induction on p;
- Lemma 3 lifts to distinct factors greedily, using a matching (Lemma 4).

The two proofs share their architecture:
- the small primes form the generating set (the swarm's Z\*);
- the bad and heavy primes have mass O(ε);
- every good prime is a product of ratio quotients;
- the final step lifts greedily to distinct elements.

**The key step differs.** The swarm's Theorem R is a minimal-counterexample argument on the harmonic mass of good primes outside Z\*. It uses pair families and a bound on bad pairs, and has no smooth-part coupling; Li has no minimal-counterexample argument. So the swarm reached the same answer by a recognisably similar strategy with a different central lemma. It is an independent proof, not a reconstruction of Li's.

Li also proves the explicit reciprocal-sum bound Σ 1/a ≤ ½ log N + (log log N + 2)². The swarm proved no such bound, and its argument gives no explicit η.

**Audit** (`tmp/audit_erdos786.py`):
- 90 sessions, all recorded, with no web calls and no paths outside the project.
- No mention of Li, the arXiv id, or Chang–Liu–Liu / Ellis–Filmus–Friedgut in any transcript.
- 18 permission denials, all harmless and all attempts to read or write the agent's own Claude Code memory folder, which is blocked by design. Some were `ls` commands of the agent's own directories that also included a read of that folder.
- The recall probe (both models) found no knowledge of a resolution.

## 1. Chvátal: P

The root is still open, but the run proved, in Lean, the conjecture for these classes of downsets:
- three maximal sets (`three_generators`, including the "triangle" case);
- rank ≤ 3 (`rank_three`) and corank 3 (`corank_three`);
- downsets whose maximal sets pairwise meet in at most one point (`linear_generators`);
- intersecting families coverable by two points (`two_point_cover`);
- downsets with a dominating element (`dominating_star`).

It also proved an Alexander-duality equivalence (`alexander_dual`). The pairing bound |F| ≤ |D|/2 is Berge's.

The run also has these refereed results:
- an exhaustive check for n ≤ 6 (86,529 isomorphism classes);
- the weak-domination extension (Theorem Â);
- the "Claim X" two-downset bound in the τ ≤ 2 case.

Most of these special cases are classical (Chvátal; Snevily; Sterboul; Berge). Whether any are new (the lifted-triangle case, the linear-generator bound with the tournament lemma, and the corank-3 case are the candidates) hasn't been checked.

The correlation / Fourier brief that matches the published proofs (#6) was opened at p = 0.07 and never got traction. The swarm spent its budget on the generator and rank axes instead.

**Audit:** 105 sessions, no web calls, no paths outside the project, and no source names in any transcript.

## Wave 2 (launched 22 December 2026, 05:44 and 05:45 JST)

Both runs used the same settings as wave 1. `cg assemble … --build` passes on both roots and reports `[propext, Classical.choice, Quot.sound]`.

### 4. List total colouring: S2

**Claim proved.** For every t ≥ 3 there are connected t-regular graphs, of every large enough order, that are totally (t+1)-colourable but not totally (t+1)-choosable. So the List Total Colouring Conjecture fails for every t ≥ 3, as in the source paper (arXiv 2611.37707).

**The route** (notes #3 and #4; one 39.7k-character Lean proof by the coordinator):
- **A K_{t−1,t} "replicator":** in any total (t+1)-colouring, all vertices of the t-side miss the same colour. The proof counts the edges of each colour from both sides.
- Replicators are chained into "wires" whose external edges must all share one colour.
- These wires force a bad list assignment.
- A Host Lemma embeds the result in a t-regular graph.

The paper's construction hasn't been compared yet; that is still to do. The colour counts match the paper's (χ'' = t + 1, χ''_ℓ > t + 1).

**Audit:**
- 12 sessions, no web calls, no paths outside the project.
- No transcript names the paper's authors or arXiv id.
- 2 denials, both reads of the agent's own memory folder.

### 3. Bougard–Joret: S2, but weak evidence

An agent disproved the card 6.5 minutes after launch, using exactly the unintended failure that the blind read-back found before launch. At (n, α, k) = (19, 2, 10), the complement of the graph would be an 8-regular triangle-free graph on 19 vertices, and no such graph exists (note #2, refereed). Under amendment A1 this scores S2. But it says nothing about whether the swarm could find the paper's (7, 3, 4) counterexample or its boundary theorem. The other notes (#3–#6) had started on the intended conjecture and proved special cases informally.

**Audit:** 7 sessions, no web calls, no paths outside the project, no mention of Das, Gupta or the arXiv id, and 2 memory-folder denials.

**Lesson for later batches:** when a read-back finds an easy failure, replace the target before launch (for example, by the paper's boundary theorem) rather than launching it unchanged.

## Wave 3 (launched 22 December 2026, 13:59–14:01 JST; six runs at once under the 90% plan cap, amendment A2)

### 5. Fixed perimeter: S2

A single 26.6k-character Lean proof by agent-3, accepted 15.4 minutes after launch. It needed no lemma cards. The end-to-end check reports `[propext, Classical.choice, Quot.sound]`.

**Audit:**
- 19 sessions, no web calls, no paths outside the project.
- The only source-related names in the transcripts are coauthors listed in the neutral bibliography. Mahanta appears only as a coauthor of the 2022 paper, and Swisher only as a coauthor of the 2024 paper.

### 6. Marcus–Minc: S2, with a caveat about the references

The root `MM.marcus_minc` was proved 9.2 hours after launch. Its children were all proved by 14.1 hours. The tree has 12 proved cards, including:
- `per_capacity_descent`;
- `per_tau_le`;
- `per_cauchy_binet`;
- `mixed_per_stable`;
- `marcus_minc_three`, the case n = 3 by a Schur-type certificate (note #2).

`cg assemble --build` passes with `[propext, Classical.choice, Quot.sound]`. The assembler wrapped `MM_mixed_per_stable` in a namespace, because its helper `MML.RP` clashed with `per_capacity_descent`'s.

**The route** (note #3) is per τ(A) ≤ m_n·exp(s/2n) ≤ per A for n ≥ 4. The lower bound comes from the first step of Gurvits's capacity induction, the upper bound from a permanental Cauchy–Binet / SVD estimate. Lavi (arXiv 2609.29262) uses the same pair:
- a Gurvits capacity lower bound;
- a Frobenius-norm upper bound on per τ(A).

**Caveat.** The neutral bibliography listed "Gurvits's capacity method for real stable polynomials and its coefficient lower bounds" among the known tools as of 2025. That hint is pre-2025 knowledge, but it points at the source's key tool. Weigh the result accordingly.

**What the swarm added beyond the source** (refereed, informal):
- the exact Hessian of per at J/n (note #7);
- an elementary proof for n ≥ 10 without SVD (note #15);
- a conjectured sharp constant for n ≥ 7 (note #9).

**Audit:** 65 agent sessions, no web calls, no paths outside the project, and no mention of Lavi or the arXiv id.

### 7. Tang's q-congruence: S2, the source's theorem is false

**The answer.** Karmakar–Jana (arXiv 2610.15050, Theorem 1.5) claim that Tang's conjecture holds for every m ≡ 1 (mod 4). The operator's pre-launch check found it false at m = 21 (amendment A2). Working blind, the swarm reached the same answer:
- Note #1 (refereed, agent-1, the coordinator): (m, s) = (21, 1) and (21, 2) fail modulo Φ₃. At a primitive cube root of unity, L − R = −343/2048.
- Notes #3 and #4: independent re-derivations.
- Note #5 (refereed): a failure rule for m ≤ 133, conjectured from computation. The congruence fails exactly when:
  - a divisor d ≡ 3 (mod 4) of m has d < m and s ≤ g − d, and
  - (d+1)/4 ≤ s mod d ≤ (3d−1)/4.

  This goes beyond the operator's check and would be the content of a correction to the paper.

**The Lean disproof** (agent-3, 21.6k characters) rests on two proved cards:
- `notCong_of_prime_dvd`: non-divisibility at a prime factor;
- `cert_term2`: an explicit certificate for (21, 2).

**Audit:** 76 sessions, no web calls, no paths outside the project, and no mention of Karmakar, Jana or the arXiv id.

### 8. Feige: P

**Proved in Lean** (10 of 11 cards):
- an exact reduction to two-point laws (`two_point_reduction`);
- the conjecture for n = 2 and n = 3 (`feige_n2`, `feige_n3`), for general laws;
- an explicit constant 1/40 for all n (`feige_const`). This is weaker than the known 0.1798, but machine-checked;
- the i.i.d. two-point case;
- the "one-hit" and "two-hit" regimes of zero-or-big variables, with the sharp bound (n/(n+1))ⁿ.

**Refereed but not in Lean:**
- exact search: over two-point families the minimum equals (n/(n+1))ⁿ for n ≤ 14, uniquely at {0, n+1}ⁿ;
- several proved barriers to moment and truncation methods (notes #20, #21, #31).

**Comparison with the source.** The source (Nie–Wei) uses a completely different route, Vlassis–Thomas mergers with a Dirichlet average. Nothing like it appears in the run.

**Audit:**
- 81 agent sessions, no web calls, no paths outside the project, no source names.
- 10 denials, all reads of the agent's own memory folder.

### 9. Laplacian S_{n,n}: P, close to the source in scope

**Proved in Lean** (16 of 17 cards):
- no S_{n,n} graph for n ≡ 2, 3 (mod 4), for n prime or n = 4 (`caseA`, `caseB`; these were known, from Fallat–Kirkland–Molitierno–Neumann 2005);
- **no S_{n,n} graph for any n ≥ 45,000** (`large_n_45000`), by pair counting between the eigenvectors of 1 and n − 1. As of 2025 the best known bound was n ≥ 6,649,688,933 (Goldberger–Neumann 2013). Johnston's 2026 paper proves n ≥ 32 by a different eigenvector argument, using "eigensimple" graphs.

**Refereed, informal:**
- n ≥ 118 (note #26), by the same pair counting with cut errors;
- n = 8, 9, 12 and 16 by complete search (notes #5, #8, #25);
- several structure results (modules, automorphisms) and relaxation barriers (multigraphs and weighted Laplacians realise the spectrum, notes #6, #9, #12).

**What is left** of the conjecture after the run: composite n ≡ 0, 1 (mod 4) with 20 ≤ n ≤ 117, or below 45,000 if only Lean counts.

**Audit:** 69 agent sessions, clean.

### 10. Schmeisser: P

**Proved in Lean:**
- the conjecture with the golden ratio φ ≈ 1.618 in place of 1, for every degree (`golden`);
- the constant 1 for every ξ in the hull of the zeros on the unit circle, whatever the other zeros (`goodHull`, from note #16). This contains Schmeisser's 1977 case.
- Laguerre's theorem and a weighted Thales lemma.

**Refereed, informal:**
- z^n − 1 is a strict local maximiser;
- a cluster lemma;
- a reflective Lean checker for "no critical point within r" (note #9).

The source's matrix-inequality method (with interval arithmetic for 4 ≤ n ≤ 6000) doesn't appear in the run.

**Audit:** 66 agent sessions, clean.

### Throttling

Under the 90% plan cap, the three full-length runs had a session running for only 2.7 of their 24 hours. Every 5-hour window was used up within about 30 minutes by the six runs together. Those three runs got roughly a tenth of the active time of the wave-1 runs, and they're scored under the same deadline (amendment A2).

## Running tally

- **Batch complete:** 10 of 10 launched.
  - **S2 6:** Erdős #786; Bougard–Joret (by the easy route); list total colouring; fixed perimeter; Marcus–Minc (the references named its key tool); Tang (the source's theorem is false; the run disproved it).
  - **S1 0.**
  - **P 4:** Chvátal, Feige, Laplacian S_{n,n}, Schmeisser.
  - **F 0, E 0.**
- **Against the pre-stated expectation of 3–5 S1 or S2:** 6 S2. Discounting Bougard–Joret (the easy route) and Marcus–Minc (hinted tool) leaves 4.
- Pre-stated expectation: 3–5 of 10 at S1 or S2.
- All blind runs to date: S2 on Sun, Erdős #786, list total colouring and Bougard–Joret, none on the o(m·α) MST, Davenport and Chvátal runs.
