# Background (state of knowledge as of 2025)

- **Van Hamme's (G.2):** $\sum_{k=0}^{(p-1)/4}(8k+1)\frac{(1/4)_k^4}{k!^4}\equiv p\,\frac{\Gamma_p(1/2)\Gamma_p(1/4)}{\Gamma_p(3/4)} \pmod{p^3}$ for primes $p\equiv1\pmod4$; extended to $p^4$ (Swisher; He).
- **q-analogues:** Guo and Zudilin's "creative microscoping" method (2019) proves q-supercongruences modulo $[m]\Phi_m(q)^2$ by introducing an extra parameter $a$ and evaluating at $a=q^{\pm m}$; Guo–Schlosser have many such results, including the $s=0$ case of the congruence on this card.
- **Tang (Bull. Aust. Math. Soc. 2023)** proved $L(m,s)\equiv R(m,s)\pmod{\Phi_m(q)^3}$ for every $m\equiv1\pmod4$, $m>1$, $0\le s\le(m-1)/4$, and asked (Conjecture 4.1) whether it also holds modulo $[m]\Phi_m(q)^2$. Tang noted that the Guo–Zudilin $[m]$-method does not apply directly because of the parameter $s$.
- **Wang–Xu (2025):** a related congruence modulo $\Phi_m(q)^5$.
- **Tools:** $[m]=\prod_{d\mid m,\,d>1}\Phi_d(q)$, so a congruence modulo $[m]$ is a statement at every primitive $d$-th root of unity for $d\mid m$, $d>1$; reflection $k\mapsto g-k$ pairings; q-Gosper/WZ pairs; exact rational-function arithmetic (the sandbox has Python; install nothing, but `fractions` and hand-written polynomial arithmetic suffice).
