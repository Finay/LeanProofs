# Sources consulted

Legend:
- **Full**: the relevant parts were read in full.
- **Partial**: specific sections were read.
- **Abstract**: only the abstract or landing page was read.
- **Secondhand**: known only from search-result summaries or another paper's citation.
- **Unavailable**: could not be read.

## Local (read-only)
- `README.md`, `CLAUDE.md`, `agents/SOLVER.md`, `scripts/swarm.sh`, `problems/README.md`, `problems/mst_nondet_lower_bound/{refs/blueprint.md, nl.md}`, `cg.json`, `cardgraph/escalation.py` (grep): **Full**. System design and escalation rules.
- `proofs/*/MANIFEST.json`, `PROOF-TREE.md` and `.cg/cards.db` (opened read-only): **Full**. Card counts, submission statuses and timings, session token totals [L0].

## Primary papers and posts
- Khanna, Putterman, Song, "A Deterministic Linear Time Algorithm for MST", https://arxiv.org/pdf/2611.31187: **Partial** (abstract and §1.3–1.4 AI Acknowledgments in full). Staged prompting details. *(Independently re-checked on 2026-12-07 against the arXiv HTML version: all six prompting claims confirmed; the paper names the model "Astra 6" / "6.2 Astra" and thanks OpenAI for the credits.)*
- https://github.com/Louiealbp/DLMST: **Partial**. Listed `IntermediateMSTs/` (10 PDFs) and `OptimalMSTs/` (7); README only.
- Anthropic, "Formalizing Fermat's Last Theorem", https://www.anthropic.com/research/formalizing-fermats-last-theorem: **Full** (via fetch). Numbers, the failed early attempts, Vinogradov note.
- Anthropic FLT timeline and reasoning excerpts PDF, https://assets.claude.com/9e431dff043da6538d99d6c2d231b670aa3da263.pdf: **Full**. Statement checking, false lemmas caught, size labels, recheck.
- https://github.com/anthropics/fermats-last-theorem (README): **Partial**. Build, comparator and nanoda statistics.
- Chen, Marwaha, Lu, Yuen, Peng, "Prove2Me", https://arxiv.org/abs/2608.28433: **Full**. Missions, read-back, sketches, milestones, Table 1.
- prove2me_workspace `SKILL.md`, `references/prove.md`, `mission_solver.md`, `campaigns.md` (https://github.com/prove2me/prove2me_workspace): **Partial**. Explanation rules, "gap in Mathlib is an opportunity", campaign templates.
- Anthropic, "Riemann zeta", https://www.anthropic.com/research/riemann-zeta: **Full** (via fetch). Prompting and agent statistics.
- "How the two-thirds argument was found" (Claude's process volume), https://assets.claude.com/d7f3ecf1d01392d887f8bc974ca187e2a121b1ed.pdf: **Partial** (coordinator chapter in full). Briefs, referees, control cases, ladder.
- Lamzouri, https://arxiv.org/pdf/2609.02882: **Secondhand**. Independent proof of the zeta bounds.
- Zhang et al., "An AI-Assisted Formalization of the Poincaré Conjecture", https://arxiv.org/abs/2610.08329: **Full**. Milestones, models, cost, interventions.
- Qin, Liao, Khaitan, Chow, https://arxiv.org/abs/2609.33842: **Abstract**. AI use not stated.
- Tan, "A Lean formalisation of the disproof of Ramaekers's conjecture", https://arxiv.org/abs/2610.16323: **Partial** (§1, §6). LLM-written n = 4 disproof validated; critique of LLM style; list of other LLM projects.
- Adamczewski repo https://github.com/tadamcz/n-conjecture-strong: **Unavailable** (not read).
- Gusev, Bernal Neira, "AI Agent Swarms as Researchers", https://arxiv.org/abs/2609.35719: **Partial** (§1–4, App. B prompts). Procedure, costs, zeta and Navier–Stokes summaries.
- Qi, Weber, "Choir", https://arxiv.org/abs/2609.31903: **Full**.
- Jana et al., "AIProver", https://arxiv.org/abs/2610.05367: **Partial** (abstract, intro, App. B, harness listings). Evolved hooks and their results.
- Kung et al., "LEAP", https://arxiv.org/abs/2606.03303: **Partial** (method, Putnam table, ablations).
- Tsoukalas et al., "AlphaProof Nexus" (Advancing Mathematics Research with AI-Driven Formal Proof Search), https://arxiv.org/abs/2605.22763: **Partial** (architecture, misformalization, failure analysis, cost, discussion).
- Gloeckle et al., "Automatic textbook formalization", https://arxiv.org/abs/2604.03071: **Partial** (§2.4–4.3). Roles and failure modes.
- Rammal et al., "Formalizing mathematics at scale" (AutoformBot/Atlas), https://arxiv.org/abs/2605.29955: **Partial** (architecture, results, ablations, takeaways).
- Urban, "130k lines of formal topology in two weeks", https://arxiv.org/abs/2601.03298: **Partial** (§1–3 including the full CLAUDE.md rules).
- Knuth, "Claude's Cycles", https://cs.stanford.edu/~knuth/papers/claude-cycles.pdf: **Full**.
- OpenAI, "On the Navier–Stokes Millennium Prize Problem", https://openai.com/index/navier-stokes-solution/: **Full** (via fetch summary).

## Secondhand / abstract-level
- Turing Agent, https://arxiv.org/abs/2611.21299: **Abstract**.
- FormaTheoria, https://arxiv.org/abs/2608.10894: **Abstract**.
- Pegden, Trellis, https://arxiv.org/abs/2606.09674: **Abstract**. Strong perfect graph theorem formalization (https://github.com/wpegden/spgt) only cited by Tan; not verified.
- Aristotle, https://arxiv.org/abs/2510.01346: **Abstract**.
- Ilin & Nugent, "Sorries Are Not the Hard Part", https://arxiv.org/abs/2606.13925: **Secondhand**.
- Seed-Prover, https://arxiv.org/abs/2507.23726 and https://seed.bytedance.com/en/blog/bytedance-seed-prover-achieves-silver-medal-score-in-imo-2025: **Secondhand**.
- AlphaProof (Nature), https://www.nature.com/articles/s41586-025-09833-y; https://deepmind.google/blog/ai-solves-imo-problems-at-silver-medal-level/: **Secondhand**.
- Gemini Deep Think IMO 2025, https://deepmind.google/blog/advanced-version-of-gemini-with-deep-think-officially-achieves-gold-medal-standard-at-the-international-mathematical-olympiad/: **Secondhand**.
- OpenAI IMO 2025, https://www.axios.com/2025/07/21/openai-deepmind-math-olympiad-ai: **Secondhand**.
- DeepSeek-Prover-V2, https://arxiv.org/abs/2504.21801: **Secondhand**.
- Goedel-Prover-V2 (also source of Kimina numbers), https://arxiv.org/abs/2508.03613: **Secondhand**.
- Math Inc. strong PNT, https://math-inc.github.io/strongpnt, plus the Lean Zulip thread https://leanprover-community.github.io/archive/stream/219941-Machine-Learning-for-Theorem-Proving/topic/Math.2C.20Inc.2C.20and.20Gauss.20discussion.html: **Secondhand**.
- Sphere packing, https://arxiv.org/abs/2604.23468; https://gwern.net/doc/math/2026-03-mathinc-completingtheformalproofofhigherdimensionalspherepacking.html; EPFL news: **Secondhand**.
- AlphaEvolve (Georgiev, Gómez-Serrano, Tao, Wagner), https://arxiv.org/abs/2511.02864: **Secondhand**.
- Equational Theories Project, https://arxiv.org/abs/2512.07087: **Secondhand**.
- Bubeck / GPT-5 Pro, https://arxiv.org/abs/2511.16072 and the critical note https://hackmd.io/@niloydebbarma/HkGxVPwFgx: **Secondhand**.
- Erdős problems and AI, https://arxiv.org/abs/2601.22401; https://techcrunch.com/2026/01/14/ai-models-are-starting-to-crack-high-level-math-problems/; eWeek (#397): **Secondhand**.
- Buckmaster–Alpöge, https://arxiv.org/abs/2609.10867, https://cims.nyu.edu/~tristanb/statement.pdf: **Secondhand**.
- Axiom Putnam 2025, https://github.com/AxiomMath/putnam2025: **Secondhand** (figures from the LEAP table).
- Cappello regular polytopes, https://github.com/Solarys431/lean-eval-platonic-classification: **Secondhand** (Tan).
- Vinogradov three-primes (Anthropic): **Secondhand**. One sentence in the FLT post; no separate write-up found.

## Not found or not verified
- A separate technical PDF for FLT agent prompts: none found beyond the excerpts PDF; the repo README does not describe the harness prompts.
- Hamilton three-manifold theorem (https://arxiv.org/abs/2608.21502): seen only in citations; not included as a row.
- The OpenAI claim of 100+ further open problems: announced, not published at time of the sources.
