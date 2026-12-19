**Prove or disprove Graffiti (Written on the Wall II) Conjecture 402.** For a connected simple graph $G$ on $n > 2$ vertices,
$$\gamma_2(G) \le 2\left(\mathrm{iso}(G[A_\delta]) + |\{v : |N(v) \cap A_\Delta| = 1\}| + \gamma_t(G)\right),$$
where:
- $\gamma_2$ is the 2-domination number;
- $A_\delta$ and $A_\Delta$ are the sets of vertices of minimum and maximum degree;
- $\mathrm{iso}(G[A_\delta])$ is the number of vertices of $A_\delta$ with no neighbour in $A_\delta$;
- $\gamma_t$ is the total domination number.

The card states exactly this (`WOW.gamma2`, `WOW.isolatesMinDeg`, `WOW.oneMaxNbr`, `WOW.gammaT`).

**Either outcome settles it:** prove the card, or disprove it with a Lean proof of its negation (`--disprove`). **Status: open** (DeLaVina's *Written on the Wall II* register, December 2026). An exhaustive operator check found no counterexample among connected graphs on at most 7 vertices, or in random graphs on 8–9 vertices.
