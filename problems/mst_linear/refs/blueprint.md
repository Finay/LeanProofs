# Blueprint: deterministic comparison complexity of MSF is O(m)

Source: S. Khanna, A. Putterman, J. Song, *A Deterministic Linear Time Algorithm for Minimum Spanning Tree*, arXiv 2611.31187 (Nov 2026). The full text is in `paper.txt` in this folder. Section, lemma and page numbers below refer to it.

Linear *time* follows from the paper's theorem by Pettie–Ramachandran (JACM 2002, Thm 5.8). That reduction is cited, not formalized. The formal target is the paper's actual theorem: comparison complexity O(m).

## Model (fixed definitions: `Definitions.Def_MSTUB_Defs`)
- **Multigraph:** `ends : Fin m → Fin n × Fin n`, with loops and parallel edges allowed. Weights `w : Fin m → ℝ`, distinct (`Function.Injective w`).
- **Connectivity and MSF:** `Conn ends S u v` is connectivity using edges of `S`. `IsForest` means no loops, and every edge of `S` is a bridge of `S`. `IsSpanningForest` is a forest with the same components as the graph. `IsMSF` is a spanning forest of minimum total weight.
- **Supported edges:** `Supported ends w F e` means the endpoints of `e` are connected by edges of `F` of weight ≤ `w e` (paper §1.2). `unsupported` is the paper's `U(F)`. `OnPath ends F u v e` means `e` is on the `F`-path from `u` to `v`.
- **Decision trees:** `DTree m α` are comparison decision trees. `eval w` is the output, and `cost w` is the number of comparisons on the path taken. Comparison complexity is the worst case of `cost` over distinct-weight inputs.
- **Oracle trees:** `OTree m α` may also call an exact-MSF oracle (`msf n' k ends' idx cont`) on a multigraph whose edges are copies of input edges, via the embedding `idx : Fin k ↪ Fin m`. `cmps w` counts comparisons, and `oracleEdges w` is the total number of edges passed to the oracle (the `Σ|Eᵢ|` of Lemma 3.1).

## Cards
- **Rung 1 (live root):** `MSTUB.boruvka_bound`, cost ≤ C·m·(log₂ n + 1). This is classical Borůvka; it builds the MSF facts everything else needs.
- **Main root (opens after rung 1):** `MSTUB.linear`, cost ≤ C·m. Rung 1's full proof is written into this folder as `history_MSTUB_boruvka_bound.md` when it closes.
- **Milestones of `MSTUB.linear`** (also live roots, so they can be worked in parallel from the start):
  - `MSTUB.komlos`: Lemma 2.9 (Komlós 1985; also King 1997, Dixon–Rauch–Tarjan 1992). Path-maximum queries in a forest with O(n + q) comparisons.
  - `MSTUB.certificate`: Lemma 3.1 / Lemma 1.2, the certificate procedure (§3, pp. 12–25). This is the heart of the paper, and the place for a planner.
  - `MSTUB.compile_oracle`: inline oracle calls. If every MSF instance with fewer than M edges has a comparison tree of cost ≤ K·k, then an oracle tree whose calls total fewer than M edges becomes a plain tree of cost ≤ cmps + K·oracleEdges.

## Standard facts to build first (§2), as cards shared by everything
- **Uniqueness:** for distinct weights the MSF exists and is unique.
- **Fact 2.2, cut property:** the lightest edge crossing a cut is in the MSF.
- **Fact 2.3, cycle property:** the heaviest edge on a cycle is not in the MSF. In this model: an edge outside `F` that is `Supported` by a forest `F ⊆ E` is not in the MSF.
- **Fact 2.4, contraction property:** if `S ⊆ MSF(G)` then `MSF(G) = S ∪ MSF(G/S)`. This needs a contraction construction on `ends`; keep edge identities through a map back to the original edges.
- **Fact 2.5:** an MSF preserves connectivity at every weight threshold.
- **Borůvka step (Def. 2.8):** O(m) comparisons, `MSF(G) = S ∪ MSF(G/S)`, and the number of non-isolated vertices at least halves.
- **Fact 2.1:** log C(m+n, n) ≤ 2√(mn) (used inside §3).

## How the main theorem follows (§4, p. 25)
Fix ε = 1/8 and the constant C = C_{1/8} from `certificate`. Choose k with C·2^{(1−k)/2} ≤ 3/8. Prove `MSTUB.linear` by strong induction on m, with a constant K large enough for every step:
1. Run k Borůvka phases with O(k·m) comparisons. Collect the selected edges S, contract, and drop isolated vertices to get G′ with n′ ≤ n/2^k ≤ 2m/2^k vertices.
2. Run `certificate` on G′, giving F. Its comparisons are ≤ C·m, and |F| + |U(F)| + Σ|Eᵢ| ≤ m/8 + C·√(m n′) ≤ m/2.
3. Find U(F) with `komlos` in O(m) comparisons: query each edge's endpoints in F, and compare its weight with the path maximum.
4. By the cycle property, `MSF(G) = S ∪ MSF(G′[F ∪ U(F)])`. Recurse on F ∪ U(F), which has ≤ m/2 edges.
5. Every oracle call in step 2, and the recursion in step 4, is on fewer than m edges, so the induction hypothesis plus `compile_oracle` (with M = m) turns them into comparisons. The total is ≤ O(m) + K·(m/2) ≤ K·m for K large.

## Sizing advice
- **`certificate` is the bulk of the paper**, about 12 pages with interacting parts:
  - §3.1: Algorithm 1;
  - §3.2: batch processing, using linear-time selection [BFP+72];
  - §3.3: bounding unsupported edges;
  - §3.4: building the schedule;
  - §3.5: estimating preferred actions;
  - §3.6: putting the pieces together.

  Split it along those sections into milestone-sized cards before proving. Its statements mention spokes, portals, rounds and projection records, so it will need its own definitions (`cg add-def`).
- **`komlos` is classical but intricate.** King's 1997 simplification is often the easier route.
