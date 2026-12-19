# Background

- **Source:** E. DeLaVina, *Written on the Wall II* (conjectures of the program Graffiti.pc), conjecture 384b. Graffiti conjectures are machine-generated inequalities between graph invariants. Many have been settled, some by small counterexamples and others by short structural proofs.
- **2-domination** (Fink and Jacobson, 1985): a set $D$ is 2-dominating if every vertex outside $D$ has at least two neighbours in $D$. Standard facts:
  - $\gamma_2(G) \ge \gamma(G)$;
  - every vertex of degree at most 1 lies in every 2-dominating set;
  - $\gamma_2(G) \le n$ trivially.
- **Total domination** (Cockayne, Dawes and Hedetniemi, 1980): $\gamma_t(G) \le 2n/3$ for connected $G$ on $n \ge 3$ vertices.
- **Computation:** the sandbox has Python. Exhaustive search over small graphs is cheap, so look for counterexamples first among structured families: trees, cycles, complete multipartite graphs, graphs with pendant vertices, and graphs with all vertices of equal degree.
