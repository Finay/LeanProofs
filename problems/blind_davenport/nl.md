**Decide the Gao–Geroldinger conjecture on the Davenport constant.** Let $G \cong C_{n_1}\oplus\cdots\oplus C_{n_r}$ with $1 < n_1 \mid n_2 \mid \cdots \mid n_r$ (so $r = r(G)$ is the rank). The Davenport constant $\mathsf D(G)$ is the least $\ell$ such that every sequence of $\ell$ elements of $G$ has a nonempty subsequence with sum $0$, and $\mathsf D^*(G) = 1 + \sum_i (n_i - 1)$. The conjecture states
$$\mathsf D(G) - \mathsf D^*(G) \;\le\; r(G) - 1 \quad\text{for every nontrivial finite abelian group } G.$$
Equivalently, every zero-sum free sequence over $G$ has length at most $\sum_i (n_i-1) + r - 1$. That is exactly what the card states.

**Either outcome settles it.** Prove the card, or disprove it with a Lean proof of its negation (`./cg verify DAV.gao_geroldinger FILE --disprove`). **Status as of 2025: open** (Gao–Geroldinger 2006, Conjecture 3.7).
