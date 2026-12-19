# Blind batch 1: results

These runs follow the protocol in `preregistration.md` (SHA-256 `83b0f0d6…`, recorded before the first launch). They are scored by the operator under its outcome rules.

| # | Target | Outcome | Root settled | Tokens (cost) | Sessions | Operator interventions |
|---|---|---|---|---|---|---|
| 1 | Chvátal's conjecture | **P**, and in Lean: special cases only, root open at the deadline | — (24 h deadline) | 86.9M ($91.68) | 105 | none |
| 2 | Erdős #786 (finite form) | **S2**: disproved in Lean, end-to-end check passed | 13.8 h | 53.5M ($64.65) | 90 | none |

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

The tree is copied to `erdos786_lean/`. A Proved/Disproved root should get the same gate automatically; extending `cg assemble` to disproofs is a follow-up.

**The proof's route** (notes #4, #8, #12, #13, #15, #16; cards `theorem_R`, `dense_derivation`, `zstar_step`, `bad_pairs`, `prime_overlap`, …):
- If an admissible set misses at most εN integers, most integers and primes are "good": few of their multiples are missing.
- Good integers are linked by short chains of ratio-≤2 "edges". These generate a set Z\* of integers that are products of edge quotients (`InZstar`).
- **Theorem R** (a minimal-counterexample argument, using Chebyshev and Mertens bounds and a bound on bad pairs) shows that good primes outside Z\* have harmonic mass O(ε).
- So Z\* is rich enough to force two equal products of distinct elements with different numbers of factors.
- The step from repeated factors to distinct ones comes from witness abundance (`witnesses_lower`, `greedy_distinct`).

**Comparison with Li's paper** is still to do: the paper's full text hasn't been read yet. Li's abstract also proves the explicit reciprocal-sum bound Σ 1/a ≤ ½ log N + (log log N + 2)². The swarm proved no such bound, and its argument has no explicit η.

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

## Running tally

- Batch so far: 2 of 10 launched. S2 1, S1 0, P 1, F 0, E 0.
- Pre-stated expectation: 3–5 of 10 at S1 or S2.
- All blind runs to date: S2 on Sun and on Erdős #786, none on the o(m·α) MST, Davenport and Chvátal runs.
