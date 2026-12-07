# Proof tree for `MSTUB.compile_oracle`

Each card lists the natural-language statement it was published with. Lean checks only that the tree proves the root; whether each card means what its description says is for the reader to judge.

- **`MSTUB.compile_oracle`**: **Inlining MSF oracle calls.** Suppose every multigraph with $k < M$ edges has an MSF comparison tree using at most $Kk$ comparisons on distinct weights. Then any oracle tree whose oracle calls total fewer than $M$ edges on every distinct-weight input can be replaced by a plain comparison tree with the same output that makes at most (its comparisons) $+\,K\cdot$(its total oracle edges) comparisons. Used in the recursion of §4.
  - **`MSTUB.msf_unique`**: **Uniqueness of the minimum spanning forest.** Let a multigraph have injective (pairwise distinct) edge weights. Then any two minimum spanning forests coincide: if $S$ and $S'$ are both spanning forests of minimum total weight, then $S = S'$.
