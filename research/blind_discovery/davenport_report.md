# Blind discovery run 2: the Gao–Geroldinger conjecture

## Summary

The target was the Gao–Geroldinger conjecture: D(G) − D*(G) ≤ r − 1 for every finite abelian group G of rank r. Wang disproved it in a paper posted on arXiv on 24 September 2026 (2609.29878), after the models' training cutoff. Wang's counterexamples have a gap of at least m, for example in C_m^{r−5} ⊕ C_{2m}^4 ⊕ C_{6m} with r ≥ 8.

The swarm worked blind for 24 hours. It did **not** find the counterexample, informally or in Lean, and nothing was submitted to the root.

Instead it built a large, carefully refereed body of results confirming the conjecture in groups of the form H ⊕ C_m, where H is a small fixed group and only one cyclic factor is large. As far as I checked, none of those results contradicts Wang: his groups need several factors that grow together.

The run never considered that region. Its own final map of "where a counterexample can still live" (survey note #1, revision 8) lists only families with one large cyclic factor. The most likely cause is the bibliography I wrote for it: every known example of a positive gap that it cites has that shape.

The isolation audit is clean. The scope-check and outcome-recording fixes from run 1 worked. Two harness problems are new: the coordinator waited inside one session for hours, and brief budgets again overshot because sessions ran very long.

## Setup

- **Project and target:** `~/LeanBlind/davenport`, created with `scripts/blind_setup.py`. The target is `problems/blind_davenport/`, whose card `DAV.gao_geroldinger` is stated so that either a proof or a disproof settles it.
- **Run:** `20261213-111226`. Eight agents ran for 24 hours with a 300M-token cap, `CG_NO_WEB=1`, `CG_DISCOVERY=1` and `CG_SESSION_BUDGET_USD=25`.
- **Roles:** coordinator (Fable), four explorers (Opus), two referees (one Opus, one Fable) and a prover.
- **Recall probe:** both models gave a June 2026 cutoff and said they did not know Wang's result.

## Outcome

| | |
|---|---|
| Root | Open; 0 submissions, 0 Lean checks |
| Notes | 65: 45 refereed, 17 open, 3 refuted |
| Note kinds | 24 proof sketches, 17 lemma sketches, 10 dead ends, 6 conjectures, 5 ideas, 1 counterexample, 1 scope, 1 survey |
| Referee reports | 124: 116 pass, 7 gap, 1 fatal |
| Sandbox experiments | 726 |
| Briefs | 15: 3 succeeded, 8 retired, 3 still taken at the end, 1 open |
| Tokens | about 321M (268M Opus, 53M Fable), about $367 at API prices |

The prover never ran a session. It is correctly gated on a card existing below the root, and none was ever published.

### What the swarm established (refereed, not Lean-checked)

- **Reformulation and structure (#4, #13, #53):**
  - the root is equivalent to D(G) ≤ n₁ + ⋯ + n_r;
  - the gap is superadditive under direct sums, so it grows linearly with the rank;
  - gluing examples together can never produce a counterexample.
- **The conjecture holds in many small families:**
  - C₂ˢ ⊕ C_m for s ≤ 5 and every odd m (#5, #6, #14, #18), including the last rank-5 case, C₂⁴ ⊕ C₃₀ (brief 5);
  - rank 3 with n₁ ∈ {2, 3, 4} (#13, #26);
  - C₂ˢ ⊕ C₃² (#10), and C₃² ⊕ C₆² (#43);
  - every group of order ≤ 48, by exhaustive computation (#15).
- **The large-m theory for C₂^{s−1} ⊕ C_{2m}:**
  - L(s, m) − 2m is nondecreasing in odd m ≥ M₀(s) (#44);
  - λ(s) ≤ 2s − 3 (#52), which gives the root for every s once m ≥ M₀(s);
  - #59 extends the normal form to H ⊕ C_m for any H coprime to m: there, "gap bounded uniformly in m".
- **Lower bounds:**
  - a gap of slope ¼ in the rank is attained explicitly and machine-checked: length 19 in C₂¹¹ ⊕ C₆ (#48);
  - D(C₂^{4q} ⊕ C_{2m}) ≥ D* + q (#51).
- **Side results:**
  - Savchev–Chen rigidity for every cyclic group, proved without using a computer (#42). This is a known theorem (Savchev and Chen, 2007), which was not in the refs, so it is a rediscovery;
  - a refuted sub-conjecture (#33 refuted by the counterexample #54);
  - a lattice-torsion criterion for odd p (#60, #64).

I have not done a literature novelty check for the rest. Only #42 is identified as known.

## Comparison with Wang

Wang's gap is at least m: it grows with the cyclic orders at **fixed** rank, and it needs at least five factors of order m or more that grow together.

Every brief, and every refereed theorem in this run, studies H ⊕ C_m with H bounded and one large factor. In that setting the swarm proved the gap stays bounded in m (#44, #59), which is true there and consistent with Wang.

Three moments came close to the right axis without taking it:
- Note #4 showed a counterexample must make the gap grow faster than gluing allows.
- Note #51 noticed that its construction "stops at gap m − 1" for fixed m. That is the scale of Wang's gap, approached along the rank instead of the exponent.
- Brief 7 ("families without any obstruction", C₄ˢ ⊕ C_m) was retired without being taken. Its outcome says these families "remain a place where a counterexample could live", but it was folded into brief 13, which kept a single large factor.

I checked the refereed claims that are stated for general groups (#42, #59, #60, #64) only at the level of their statements. None of them asserts anything about groups with several large factors.

**Why the search narrowed.** The bibliography in `problems/blind_davenport/refs/` lists, as known positive-gap examples:
- Baayen's C₂⁴ ⊕ C₆;
- Geroldinger–Schneider;
- Mazur's C₂ˢ ⊕ C_{2m}.

All of these have one large factor. The first brief went straight to C₂ˢ ⊕ C_m, and the swarm never moved off that axis. This is a lesson about blind targets: the refs must not quietly define the search space. Run 1's refs had the same effect, more mildly.

## Isolation audit

Covering the 77 agent sessions in `~/.claude/projects/-home-kian-LeanBlind-davenport`:
- **Tool calls:** 4,236 Bash, 1,472 Edit, 1,085 Write, 410 Read, 27 Grep, 14 ToolSearch, 4 Monitor, 2 Glob and 1 TaskStop.
- **Zero** web calls, **zero** paths outside the blind project, and **zero** permission denials.
- No transcript mentions Wang, the arXiv id, or "Guoqing".

## Harness findings

**What worked:**
- **Scope checks.** Note #20 scoped the barriers before brief 1 was narrowed, and later briefs cite the scope ("no barrier applies"). This fixes the run-1 failure where brief B3 was wrongly retired.
- **Recorded outcomes.** Every retired brief carries a real outcome with its refereed notes.
- **Prover gate.** It kept the prover idle and cost nothing.

**What didn't:**
1. **The coordinator waited inside a session.** It used `Monitor` to wait about two hours at a time. Its last session started at 02:00 and was still waiting at 15:17, four hours past the deadline and long after every explorer had stopped. I ended the run by hand with `swarm.sh stop`, so `run.json` says "token cap".
   - **Fix:** remove `Monitor` and long sleeps from the coordinator's tools, and give `swarm.sh` a wall-clock limit per session, for example `timeout`.
2. **Brief budgets overshot again,** for example 31.3M spent of 20M on brief 9 (56% over). Sessions ran for hours (one of agent-4's lasted 15 hours), and budgets are only checked between sessions.
   - **Fix:** a per-session wall-clock limit also bounds this.
3. **Coordinator tokens are under-counted.** `cg tokens` shows agent-1 at 1.0M tokens, because the killed session never reported usage. Run `cg import-usage` to backfill it from the transcript.
4. **Nothing was promoted, for the second run in a row.** The coordinator says Lemma P and Theorem S are "Lean-ready" but are special cases, not steps of the root. That is correct under the promotion gate. It also means a disproof-shaped target gets no formal output unless the swarm finds the counterexample itself.
5. **The refs set the search space** (see above).
   - **Fix:** blind refs should present the known facts without singling out one family. The coordinator playbook should require at least one brief per independent parameter of the statement; here those were the rank, the number of large factors and the exponent.

## Sources

- Wang, arXiv 2609.29878 (v1, 24 Sep 2026).
- Gao and Geroldinger, Expo. Math. 24 (2006), Conjecture 3.7.
- Savchev and Chen, "Long zero-free sequences in finite cyclic groups", Discrete Math. 307 (2007).
- Run data: `~/LeanBlind/davenport/.cg/cards.db`. The audit script is `audit_dav.py` in this job's temp directory.
