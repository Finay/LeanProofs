# Background (state of knowledge as of 2025)

- **The problem.** For $k$-connected graphs with $n$ vertices and independence number $\alpha$, the least number of edges $f(n,\alpha,k)$ has been studied as an extremal problem. The trivial bound $f \ge \lceil nk/2\rceil$ comes from minimum degree $\ge k$. Bougard and Joret determined $f$ in some ranges and conjectured $f(n,\alpha,k) = \lceil nk/2 \rceil$ in the regime $n \le k\alpha$ (with $\alpha\ge2$, $k\ge3$, $n\ge2\alpha$, $n\ge\alpha+k$). For $n > k\alpha$, more edges are needed and the answer is different.
- **Tools.**
  - Menger's theorem.
  - Harary graphs: $k$-connected graphs with $\lceil nk/2\rceil$ edges for every $n > k$.
  - Complements of regular graphs.
  - Joins $\overline{K_a} \vee H$.
  - The independence number of a $k$-regular graph is at most $n/2$.
  - Vertex cuts in near-regular graphs.
- **Computation.** The sandbox has Python. Small cases are cheap to search exhaustively, since $k$-connectivity and the independence number are easy to compute for $n \le 10$. Numerical checks are evidence, not proof.
