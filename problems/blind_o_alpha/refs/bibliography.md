# Background: deterministic minimum spanning tree algorithms (literature up to 2025)

Curated for a blinded discovery run. It lists **published results only**, as stated by their authors, with no proposals for how to go further. The target card is `MSTB.sub_alpha`. Its question is whether the deterministic comparison complexity of the minimum spanning forest problem is $o(m\,\alpha(m,n))$. As of 2025 this was **open**: the best deterministic bound was $O(m\,\alpha(m,n))$, and no matching lower bound beyond the trivial $\Omega(m)$ was known.

## Models
- **Comparison model:** weights are accessed only by pairwise comparisons. The *decision-tree complexity* $T^*(m,n)$ is the depth of an optimal comparison decision tree that computes the MSF for every weighting of a fixed graph. The formal target in this project is about this quantity. Its definitions are `MSTB.DTree`, `.eval` and `.cost`, and `MSTB.IsMSF`.
- Time bounds below are on a pointer machine or RAM with comparison-based weights, unless noted.

## Classical algorithms
- **O. Borůvka (1926):** each phase picks, for every component, its lightest incident edge. That takes $O(m)$ comparisons per phase and at least halves the number of components, giving $O(m \log n)$ in total.
- **J. B. Kruskal (1956); R. C. Prim (1957), V. Jarník (1930):** $O(m \log n)$ with sorting or binary heaps.
- **A. C. Yao (1975):** $O(m \log\log n)$.
- **D. Cheriton, R. E. Tarjan (1976):** $O(m \log\log_{d} n)$ for $d = \max(m/n, 2)$, and linear on planar graphs and graph classes closed under contraction.
- **M. L. Fredman, R. E. Tarjan (1987):** Fibonacci heaps give $O(m\,\beta(m,n))$, where $\beta(m,n) = \min\{i : \log^{(i)} n \le m/n\}$.
- **H. N. Gabow, Z. Galil, T. Spencer, R. E. Tarjan (1986):** $O(m \log \beta(m,n))$.

## Inverse-Ackermann bounds and optimality
- **B. Chazelle (2000)**, *A minimum spanning tree algorithm with inverse-Ackermann type complexity*, J. ACM 47(6):1028–1047. Deterministic $O(m\,\alpha(m,n))$ time, using the **soft heap**.
- **B. Chazelle (2000)**, *The soft heap: an approximate priority queue with optimal error rate*, J. ACM 47(6):1012–1027. For any error rate $0<\varepsilon\le 1/2$, insert takes amortized $O(\log 1/\varepsilon)$ and the other operations $O(1)$, with at most $\varepsilon N$ items "corrupted" (their keys raised). Simplified by H. Kaplan, R. E. Tarjan, U. Zwick (2013).
- **S. Pettie, V. Ramachandran (2002)**, *An optimal minimum spanning tree algorithm*, J. ACM 49(1):16–34. A deterministic algorithm whose running time is $O(T^*(m,n))$, the decision-tree complexity, which is itself unknown. It lies between $\Omega(m)$ and $O(m\,\alpha(m,n))$. So any bound on $T^*$ is automatically a time bound.
- **S. Pettie (2005/2006)**, *An inverse-Ackermann type lower bound for online minimum spanning tree verification*, Combinatorica 26. A lower bound in an *online verification* setting. It does not bound $T^*$.

## Randomized and restricted settings (linear time known)
- **D. R. Karger, P. N. Klein, R. E. Tarjan (1995)**, *A randomized linear-time algorithm to find minimum spanning trees*, J. ACM 42(2). Expected $O(m)$ time.
  - **Sampling lemma:** let $F$ be the MSF of a random half of the edges. Then the expected number of edges that are not "$F$-heavy" is $\le 2n$. An edge $e$ is $F$-heavy when its endpoints are connected in $F$ by a path whose edges are all lighter than $e$.
  - **Cycle property:** $F$-heavy edges are not in the MSF.
- **M. L. Fredman, D. E. Willard (1994):** $O(m)$ for integer weights on a word RAM.
- **S. Pettie, V. Ramachandran (2008):** randomized MST using exponentially fewer random bits.

## MST verification and path maxima
- **J. Komlós (1985)**, *Linear verification for spanning trees*, Combinatorica 5:57–65. Given a forest on $n$ vertices and $q$ query pairs, the maximum edge weight on each forest path can be found with $O(n + q)$ comparisons (and $O(n\log\frac{n+q}{n})$ in a sharper form).
- **B. Dixon, M. Rauch, R. E. Tarjan (1992); V. King (1997):** linear-*time* verification. King's version builds a Borůvka tree of the forest so that path maxima reduce to a fully branching tree.

## Standard facts (distinct weights)
- **Cut property:** the lightest edge across a cut is in the MSF.
- **Cycle property:** the heaviest edge on a cycle is not.
- **Contraction:** if $S \subseteq \mathrm{MSF}(G)$, then $\mathrm{MSF}(G) = S \cup \mathrm{MSF}(G/S)$.
- **Uniqueness:** with distinct weights the MSF is unique.
