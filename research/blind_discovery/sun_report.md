# Blind discovery run 3: Z.-W. Sun's congruence for Σ 1/(k⁴·C(2k,k))

## Summary

The target was a conjecture of Z.-W. Sun: for every prime p > 5,

  Σ_{k=1}^{p−1} 1/(k⁴·C(2k,k)) ≡ H_{p−1}/p³ − (7/45)·p·B_{p−5}  (mod p²).

Dian-Wang Hu proved it in a 14-page paper posted on arXiv on 24 September 2026 (2609.30339), after the models' training cutoff. Before 2025 only the mod-p version was known (K. and T. Hessami Pilehrood and Tauraso, around 2011–12).

**The swarm proved it, and the proof is checked by Lean end to end.**
- **Root proved on the graph:** at 07:57 on 15 December, 16 hours after launch.
- **End-to-end check:** `cg assemble --build` passes. The root depends only on `propext`, `Classical.choice` and `Quot.sound`, and there's no `sorry` anywhere in the 60 assembled cards.
- **Informal proofs:**
  - the first complete refereed proof came 75 minutes after launch;
  - a second, independent route was refereed ten minutes later.

This is the first blind run that settled its target, and the first to produce any Lean output at all. The two earlier runs, o(m·α) and Davenport, never got past informal notes.

The formal phase lost five hours to an infrastructure failure. Lean was unavailable from 16:50 to 22:10 because the project's Mathlib folder disappeared, and the agents correctly stopped and asked for the operator. All Lean work happened in the 10 hours after I restored the folder.

## Setup

- **Project and target:** `~/LeanBlind/sun`, created from `problems/blind_sun/`.
  - The statement uses `SUN.QCong p 2`: the two sides are equal, or the p-adic valuation of their difference is at least 2.
  - `SUN.harm` is the harmonic number, and `bernoulli` is Mathlib's.
- **Pre-launch checks:**
  - I checked the statement exactly for every prime from 7 to 61. Both sides have valuation −1, so it isn't trivial at this precision.
  - The Lean read-back was faithful.
  - The references describe what was known as of 2025 and don't single out a method.
- **Recall probe:** both models gave a June 2026 cutoff and didn't know Hu's proof.
- **Run:** `20261214-…`, from 16:00 on 14 December to 08:06 on 15 December.
  - It used the same setup as Davenport: 8 agents (a Fable coordinator, four Opus explorers, an Opus referee, a Fable referee and an Opus prover), `CG_NO_WEB=1` and a 300M-token cap.
  - It was the first run with the new 3-hour session limit and the blocked waiting tools.

## Outcome

| | |
|---|---|
| Root | **Proved**; end-to-end build passed; standard axioms only |
| Cards | 62 published; 60 proved; 2 deprecated (superseded by a direct proof) |
| Submissions | 64: 54 accepted, 7 sketches accepted, 2 failed, 1 compile error |
| Accepted Lean work by agent | agent-7 21, agent-3 12, agent-8 (prover) 11, agent-1 7, agent-2 6, agent-5 4 |
| Notes | 45: 31 refereed, 2 promoted, 12 open |
| Referee reports | 82: 79 pass, 3 gap, 0 fatal |
| Sandbox experiments | 297 |
| Briefs | 18: 13 succeeded, 4 retired, 1 still taken at the end |
| Tokens | 279M from the transcripts (the sessions recorded automatically show only 181M; see the harness findings) |

### The proofs

**Route 1, uncoloured (promoted and formalized):**
1. **The identity W4** (note #4, found by exact linear algebra over an ansatz of 41 kernel sums). For every n ≥ 1,
   17·H⁽⁴⁾_n = 36·Σ_{k≤n} 1/(k⁴·C(2k,k)) + Σ_{k≤n} Q(n,k)/(k²·C(n+k,k)),
   where Q(n,k) is an explicit quadratic in harmonic numbers. The 17 and 36 match Comtet's ζ(4) = (36/17)·Σ 1/(k⁴·C(2k,k)).
2. **The proof of W4** (note #28): an order-2 creative-telescoping certificate in n, with a closed-form harmonic certificate G. Note #33 checks it symbolically, and note #36 splits it into five ring-sized identities. Dead end #12 had shown that no first-order certificate of the simple form exists.
3. **Reduction to multiple harmonic sums** (notes #13, #18, #19, #26): put n = p − 1 in W4, which reduces the root to three congruences between multiple harmonic sums at p − 1.
4. **The harmonic-sum table** (notes #15, #25, #30, #32): proved from stuffle, reversal and a graded shuffle relation, with no duality. The one Bernoulli input, H⁽⁴⁾_{p−1} ≡ (4/5)·p·B_{p−5} (mod p²), is proved from Faulhaber's formula alone, without Kummer's congruences.

**Route 2, coloured (refereed, not formalized):**
- BBB-style interpolation and the half-range facts (notes #8 and #17).
- The root is equivalent to a single mod-p congruence (HR) (note #27).
- (HR) is proved by deforming the dual sum Σ C(2j,j)/j with a parameter s. That gives 6-periodic partial-fraction residues, via ballot numbers and Lagrange inversion (note #31).

**Comparison with Hu.** I've read only Hu's abstract, which names p-adic congruences, finite-sum identities and residue calculus.
- Route 2's residue computation at sixth roots of unity looks like the same idea family.
- Route 1, a creative-telescoping identity plus elementary harmonic-sum algebra, appears to be a different proof. It is also the one that turned out to be formalizable.
- Along the way the swarm rediscovered the companion congruence Σ H⁽²⁾_{k−1}/(k²·C(2k,k)) ≡ … (note #8), conjectured by the Hessami Pilehroods, which Hu proves as a corollary. Note #35 connects it to W4.
- It also produced things Hu's abstract doesn't mention:
  - a conjectured refinement mod p³, refereed (#24);
  - harmonic-sum tables up to weight 7 (#29);
  - an exact check for all 2,259 primes below 20,000 (#34).
- Novelty against the wider literature is **not checked**.

### The formal phase

After Lean came back, the coordinator published cards straight from the refereed blueprints (briefs 11–13):
- **W4:** five coefficient identities, telescoping and boundary lemmas, a recurrence, and equality by induction.
- **Harmonic-sum layer:** a definition `SUN.mhs`, stuffle, a step lemma, reflection, and M3–M5.
- **Bridge:** nine cards built from power-sum truncations, `K2`–`K5`, and a `dagger` congruence.
- **Calculus:** 25 small lemmas for working with `QCong` and p-integrality.

The prover split the Bernoulli card itself into the two Faulhaber steps of note #32.

The referees compiled drafts with `cg check` and caught defects before submission. One example: a `QCong.cancel` lemma as stated was false at c = 0, because Lean defines 0⁻¹ = 0.

The last leaf, `SUN.bridge_summand`, was accepted at 07:57. Its proof is a single `ring` call on a 1/12-scaled integer polynomial identity.

## Isolation audit

Covering the 164 agent sessions:
- **Tool calls:** 4,575 Bash, 1,195 Write, 866 Edit, 470 Read, 102 Grep and 38 Glob.
- No web calls, and no transcript mentions Hu or the arXiv id.
- **Outside-path findings, all benign:**
  - A `Glob` for `/home/kian/**/NumberTheory/Bernoulli.lean` returned the Mathlib paths inside the other two blind projects. That reveals their names, not their contents. **Fix:** add the sibling blind projects to `CG_DENY_PATHS` (`blind_setup.py` currently denies only the repository and `~/.claude`).
  - An `ls` of the parent folder was **blocked** by Claude Code, which limits shell file commands to the working directory.
  - While diagnosing the Lean outage, an agent ran `pgrep -af`, which showed other agents' command lines, including the deny list.
- Agents ran shell commands besides `./cg`, such as `cat`, `ls`, `sed`, `cp` and `pgrep`, because Claude Code auto-allows read-only and in-folder file commands. Claude Code limited them to the project folder, so this is not a leak. It still means the `Bash(./cg:*)` allowlist is not the real boundary.

## Harness findings

**What worked:**
- **The session limit.** It ended seven sessions that were stuck behind hung Lean calls (exit 124 after 10,801 s), instead of a 13-hour hang like Davenport's.
- **Short coordinator sessions.** The coordinator's sessions stayed short.
- **The "cover every parameter" rule.** The coordinator's first survey named the statement's parameters, and the briefs covered more than one direction.
- **Promotion.** It worked once there was a compiler to promote into.
- **Self-reporting of the outage.** Agents reported the outage precisely (feed #160) and stopped calling Lean, rather than wasting attempts.

**What failed or needs fixing:**
1. **The Lean outage (cause not found).** The project's Mathlib folder had been copied from the Davenport project, because a `lake update` re-fetch hung during setup. At 16:50, the first locked Lean operation (an `add-card`), it was found emptied, and every later Lean call started its own git clone. After I restored it, a `cg check` and a full mirror build ran with no git activity, and a 30-minute watch saw nothing. **Recommendation:** set up blind projects with a fresh `lake exe cache get`, not a copied folder. Better still, have `cg` refuse to start lake when the Mathlib folder is missing, and report it instead.
2. **The assembler missed a name clash.** Two proof files defined the same helper, `SUNb2.mhs_I` (auxiliary `match_1_1`). The clash only surfaced when a third file imported both, as "import … failed, environment already contains …", which the namespace-wrap fallback didn't recognize. **Fixed:** `assemble.IMPORT_CLASH_RE`, with a test. The assembly then passed after wrapping five files.
3. **Usage was double-counted (fixed).** `cg import-usage` re-imported sessions that `swarm.sh` had already recorded. It now links each transcript to its recorded row, by session id or by the closest time window, and fills in the token counts of sessions killed by the time limit. `--redo` repaired this run's database, which now holds 164 sessions and 279.4M tokens, matching the transcripts.
4. **The operator steer was removed** (steer #1, "Lean is restored") after the run.

## Sources

- Hu, arXiv 2609.30339 (v1, 24 Sep 2026), abstract only.
- K. Hessami Pilehrood, T. Hessami Pilehrood and R. Tauraso, "Congruences arising from Apéry-type series for zeta values", arXiv 1108.1893.
- Comtet, *Advanced Combinatorics* (1974): Σ 1/(k⁴·C(2k,k)) = 17π⁴/3240.
- Run data: `~/LeanBlind/sun/.cg/cards.db`. The assembled proof is in `~/LeanBlind/sun/.cg/assembled/SUN_central_binomial_congruence/`.
