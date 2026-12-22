# Background (state of knowledge as of 2025)

- **List Total Colouring Conjecture** (Borodin, Kostochka and Woodall, 1997): $\chi''_\ell(G) = \chi''(G)$ for every graph. It is the total-colouring analogue of the List (Edge) Colouring Conjecture $\chi'_\ell = \chi'$. Galvin proved the edge version for bipartite graphs (1995).
- **Total Colouring Conjecture** (Behzad; Vizing): $\chi''(G) \le \Delta(G) + 2$. It is known for $\Delta \le 5$ and in many classes. For a $t$-regular graph, $\chi''(G) \in \{t+1, t+2, \dots\}$.
- **Tools.**
  - Alon's Combinatorial Nullstellensatz and graph polynomials, for proving choosability.
  - To show non-choosability, construct a bad list assignment and argue that every choice fails, often by parity or a local gadget forcing colours.
  - Kernel methods (Galvin).
  - Gadget replacement: replace each vertex by a small graph to preserve regularity while transferring a local obstruction.
- **Computation.** The sandbox has Python. Total colourings and list colourings of small graphs can be searched exhaustively or with a SAT-style backtracker. Numerical checks are evidence, not proof.
