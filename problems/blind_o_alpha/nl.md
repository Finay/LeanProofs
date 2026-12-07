**Is MST comparison complexity $o(m\,\alpha(m,n))$?** For every $\varepsilon > 0$ there is a constant $C_\varepsilon$ such that every multigraph with $n$ vertices and $m$ edges has a comparison decision tree that, for every assignment of distinct real weights, outputs its minimum spanning forest using at most
$$\varepsilon\, m\, \alpha(m,n) + C_\varepsilon\, m$$
weight comparisons. In other words, the deterministic decision-tree complexity of the MSF problem is $o(m\,\alpha(m,n))$: asymptotically better than Chazelle's $O(m\,\alpha(m,n))$.

**Status as of 2025: open.** No deterministic bound below $O(m\,\alpha(m,n))$ was known. Here $\alpha(m,n) = \min\{i : \log_2 n < A(i, \lfloor m/n\rfloor + 1)\}$, with $A$ the Ackermann function (Mathlib's `ack`).
