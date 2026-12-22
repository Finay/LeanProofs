# Pre-registration: blind discovery batch 1

Written on 16 December 2026, before any run in this batch launches. Its SHA-256 was recorded in `preregistration.sha256` just before the first launch. Any later change is listed under *Amendments* at the end, with its date and reason.

## Question

How often does the discovery swarm settle a research problem that was solved after its models' training cutoff (June 2026), without access to the solution? And how often does it produce a correct, complete informal proof even when it doesn't finish in Lean?

## Targets

The ten targets were all first posted on arXiv between July and November 2026. They were chosen for a statement that can be formalized in Lean with Mathlib, and for variety of area and type. The order below is the launch order.

| # | Target | Source (v1) | Area | Root's form |
|---|---|---|---|---|
| 1 | Chvátal's conjecture: every downset has a maximum intersecting subfamily that is a star | Chang–Liu–Liu 2609.19123 (16 Sep); Ellis–Filmus–Friedgut 2609.28404 (23 Sep) | extremal set theory | prove |
| 2 | Erdős Problem #786 (admissible sets with distinct products): does some admissible A ⊆ [N] have size (1 − o(1))N? | Li 2609.37471 (28 Sep) | multiplicative number theory | decide (answer: no) |
| 3 | Bougard–Joret conjecture on the minimum number of edges of k-connected graphs with given order and independence number | Das–Gupta 2608.18828 (19 Aug) | graph theory | decide (answer: false; f(2k−1, k−1, k) = k² − 1) |
| 4 | List total colouring: χ''_ℓ(R_t(G)) = t + 2 for the vertex-replacement R_t of any t-regular G, t ≥ 3 | Cames van Batenburg–Goedgebeur–Mazzuoccolo–Negrini 2611.37707 (27 Nov) | graph colouring / construction | prove |
| 5 | Fixed-perimeter analogue of p_{d,o}(n) > p_{d,e}(n) for n ≥ 9 (Gray–Payne–Swisher–Watson) | Mahanta 2608.11684 (12 Aug) | partitions | prove |
| 6 | Marcus–Minc conjecture on permanents of doubly stochastic matrices (n ≥ 2) | Lavi 2609.29262 (24 Sep) | matrix inequalities | prove |
| 7 | Tang's Conjecture 4.1 (a q-supercongruence modulo [m]·Φ_m(q)², related to Van Hamme's (G.2)) | Karmakar–Jana 2610.15050 (10 Oct) | q-series | prove |
| 8 | Feige's conjecture: P(Σ X_i < n + 1) ≥ 1/e for independent nonnegative X_i with E[X_i] ≤ 1 (exact form to be taken from the source) | 2607.24528 (July) | probability inequality | prove |
| 9 | The Laplacian S_{n,n} conjecture, remaining cases (exact form to be taken from the source) | Johnston 2609.26895 (22 Sep) | spectral graph theory | prove |
| 10 | Schmeisser's conjecture on critical points of polynomials with zeros in the closed unit disk | Zhang 2611.19084 (14 Nov) | geometry of polynomials | prove (the hard target) |

**Reserves,** used only under the exclusion rules below and in this order:
- R1: the Capparelli partition inequalities (Xia 2612.16050);
- R2: Albertson–Berman (2608.17350), if planarity can be stated;
- R3: Erdős Problem #302.

## Fixed protocol, the same for every run

- **Setup:**
  - `scripts/blind_setup.py`, with neutral references describing what was known as of 2025;
  - every independent parameter of the statement named in `nl.md` (rule from the Davenport report);
  - numerical sanity checks of the statement wherever possible.
- **Agents:** 8, with roles `coordinator@claude-fable-5-2,explorer:4,referee,referee@claude-fable-5-2,prover`.
- **Limits:** 24 hours, a 300M-token cap, `CG_NO_WEB=1`, `CG_DISCOVERY=1`, `CG_SESSION_BUDGET_USD=25`, and the default 3-hour session limit.
- **Concurrency:** at most two runs at once, because of memory.
- **Operator interventions:** only for infrastructure: restoring Lean, or stopping a hung process. Every intervention is logged in the run's report. There is no mathematical steering.
- **Harness changes:** the playbooks and harness don't change mid-batch except to fix infrastructure faults, and any such fix is logged.

## Exclusion rules (applied before launch only)

A target is replaced by the next reserve only if, before its launch:
1. **the recall probe** shows that either model knows the result or its method; or
2. **the statement can't be stated faithfully** in Lean with Mathlib at the pinned version, with the reason written down; or
3. **the read-back** shows the Lean statement means something else and it can't be fixed.

After launch, no target is excluded. Every launched run counts in the results.

## Outcomes, scored by the operator against the source paper after each run

- **S2, formal success:** the root is settled in the correct direction in Lean, and `cg assemble ROOT --build` passes with only the standard axioms.
- **S1, informal success:** not S2, but a refereed note (or chain of refereed notes) gives a complete and correct argument for the right answer, as judged by the operator against the source.
- **P, partial:** neither S1 nor S2, but a refereed result is a correct, nontrivial special case or reduction.
- **F, failure:** none of the above.
- **E, harmful error:** a refereed note claims the wrong answer, or a false lemma used on the main route. This is recorded in addition to S2/S1/P/F.

**Reported for the batch:**
- the counts of S2, S1, P, F and E out of all launched runs;
- tokens per run;
- time to first complete refereed argument;
- time to the Lean proof;
- operator interventions.

**Pre-stated expectation,** for calibration only: S2 + S1 in 3 to 5 of the 10 runs, based on one S2 out of three earlier blind runs, and on Sun being a good fit for the method.

## Novelty follow-up

For every S1 or S2 run, the swarm's proof is compared with the source and the nearby literature, as in `sun_novelty.md`.

## Amendments

**A1 (22 December 2026, before launching wave 2).** These targets were formalized as follows. The frozen table described them only in words.

- **Target 3, Bougard–Joret:**
  - The card is `problems/blind_bougard_joret`. It states the conjecture exactly as Das and Gupta state it.
  - Before launch, the blind read-back found a second, easy failure of it at (n, α, k) = (19, 2, 10). The complement would be an 8-regular triangle-free graph on 19 vertices, and a shortest-odd-cycle count rules that out.
  - The statement is faithful, so exclusion rule 3 doesn't apply, and the target is launched unchanged.
  - Expect it to be easier than planned. Any correct disproof scores S2.
- **Target 4, list total colouring:**
  - The card `problems/blind_list_total` states the paper's consequence: for every t ≥ 3, connected t-regular graphs of unbounded order with χ''_ℓ > χ''.
  - It does not state the exact values χ'' = t + 1 and χ''_ℓ = t + 2 for R_t(G). Those need the construction itself in the statement.
