**Prove a congruence for a reciprocal central binomial sum.** For every prime $p > 5$,
$$\sum_{k=1}^{p-1} \frac{1}{k^4\binom{2k}{k}} \;\equiv\; \frac{H_{p-1}}{p^3} \;-\; \frac{7}{45}\,p\,B_{p-5} \pmod{p^2},$$
where $H_{p-1} = \sum_{j=1}^{p-1} 1/j$ and $B_n$ is the $n$-th Bernoulli number. Both sides are rationals with $p$ in the denominator; the congruence means that $p^2$ divides their difference in $\mathbb Z_{(p)}$, i.e. the $p$-adic valuation of the difference is at least $2$ (or the difference is $0$). That is exactly what the card states, with `SUN.QCong` and `SUN.harm` from the definitions module and Mathlib's `bernoulli`.

The statement's parameters: the prime $p$, the power $k^4$ in the denominator (the weight), and the modulus $p^2$. **Status as of 2025: open** (a conjecture of Z.-W. Sun; see refs/bibliography.md).
