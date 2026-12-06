# Proof tree for `MSTLB.nondet_lower_bound`

Each card lists the natural-language statement it was published with. Lean checks only that the tree proves the root; whether each card means what its description says is for the reader to judge.

- **`MSTLB.nondet_lower_bound`**: **Nondeterministic lower bound for minimum spanning trees (comparison model).** Let $G$ be a finite connected graph and $w$ a weighting with distinct edge weights. Let $C$ be a set of comparisons between edges that certifies the MST of $(G, w)$: every distinct-weight weighting $w'$ that agrees with $w$ on the outcome of each comparison in $C$ keeps every MST of $w$ minimum. Then the number of non-bridge edges of $G$ is at most $2|C|$.
