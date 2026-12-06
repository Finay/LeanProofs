# Blueprint: nondeterministic MST lower bound (comparison model)

Root card: `MSTLB.nondet_lower_bound`. Definitions: `Definitions.Def_MSTLB_Defs` (`MSTLB.weight`, `MSTLB.IsMST`, `MSTLB.Consistent`, `MSTLB.Certifies`, `MSTLB.nonBridgeCount`).

## Statement

Let $G$ be a finite connected graph and $w$ a weighting with distinct edge weights. Suppose $C$ is a set of comparisons (ordered pairs of edges) that *certifies* the MST of $(G, w)$: every weighting $w'$ with distinct weights on $E(G)$ that agrees with $w$ on the outcome of each comparison in $C$ has every MST of $w$ as an MST. Then
$$\#\{e \in E(G) : e \text{ is not a bridge}\} \le 2\,|C|.$$
For 2-edge-connected graphs this says a nondeterministic comparison algorithm needs at least $m/2$ comparisons. Linear-time verification (Komlós 1985; King 1997) shows $O(m)$ comparisons suffice, so the nondeterministic comparison complexity of MST is $\Theta(m)$ on such graphs.

## Proof outline

**Lemma A (MST exists).** If $G$ is finite and connected, then for every $w$ some $T$ satisfies `IsMST G w T`. There are finitely many subgraphs $T \le G$, at least one is a tree (Mathlib: `SimpleGraph.Connected.exists_isTree_le`), so take one of minimum weight.

**Lemma B (each non-bridge edge must be compared).** Let $e$ be a non-bridge edge of $G$ that occurs in no pair of $C$ (neither coordinate). Then $C$ does not certify $(G, w)$. Take an MST $T$ of $w$ (Lemma A) and modify $w$ only at $e$:

- *Case $e \in T$.* Set $w'(e) = M$ with $M$ larger than every $|w(f)|$, $f \in E(G)$. Deleting $e$ splits $T$ into two components. Because $e$ is not a bridge of $G$, some other edge $f \ne e$ of $G$ joins the two components (cut property). Then $T - e + f$ is a spanning tree with $w'$-weight $= \mathrm{wt}(T) - M + w(f) < \mathrm{wt}(T)$, so $T$ is not an MST for $w'$.
- *Case $e \notin T$.* Set $w'(e) = -M$. Adding $e$ to $T$ creates a unique cycle through $e$, and it contains some edge $f \ne e$ of $T$ (cycle property). Then $T + e - f$ is a spanning tree with $w'$-weight $< \mathrm{wt}(T)$.

In both cases $w'$ is injective on $E(G)$ (by the choice of $M$) and `Consistent C w w'` holds, because $e$ occurs in no comparison and $w' = w$ elsewhere. So `Certifies` fails.

**Lemma C (counting).** The set of edges occurring in some pair of $C$ has at most $2|C|$ elements (each pair contributes at most two). By Lemma B, every non-bridge edge is in that set.

Suggested cards: the two tree-exchange facts (cut property and cycle property for subgraph trees, stated with Mathlib's `IsTree`, `IsBridge` and `deleteEdges`), Lemma A, Lemma B (one card per case is natural), and Lemma C.

## Sources

- J. Komlós, "Linear verification for spanning trees", *Combinatorica* 5 (1985) 57–65. Upper bound: $O(m)$ comparisons verify an MST.
- S. Pettie and V. Ramachandran, "An optimal minimum spanning tree algorithm", *J. ACM* 49(1) (2002) 16–34, §2. Decision-tree model; the trivial $\Omega(m)$ lower bound.
- R. E. Tarjan, *Data Structures and Network Algorithms* (SIAM, 1983), ch. 6. Cut and cycle properties ("blue and red rules").
