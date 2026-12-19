**Prove or disprove Graffiti (Written on the Wall II) Conjecture 384b.** For a connected simple graph $G$ on $n > 2$ vertices,
$$\gamma_2(G) \le \left\lfloor n - \tfrac{|T(G)|}{2} \right\rfloor,$$
where $\gamma_2$ is the 2-domination number (least $|D|$ such that every vertex outside $D$ has at least two neighbours in $D$), and $T(G)$ is the set of distinct values of $t(v)$, the number of triangles containing $v$. Because $\gamma_2$ is an integer, this is equivalent to $2\gamma_2(G) + |T(G)| \le 2n$, which is the form the card states (`WOW.gamma2`, `WOW.triangleCounts`).

**Either outcome settles it:** prove the card, or disprove it with a Lean proof of its negation (`./cg verify WOW.conjecture384b FILE --disprove`). **Status: open** (listed as open in DeLaVina's *Written on the Wall II* register, as of December 2026). An exhaustive operator check found no counterexample among the connected graphs on at most 7 vertices, or in random graphs on 8–9 vertices.
