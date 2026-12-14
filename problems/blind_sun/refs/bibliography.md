# Background (state of knowledge as of 2025)

Notation: $p$ is a prime, $H_n^{(m)} = \sum_{j=1}^n j^{-m}$, $H_n = H_n^{(1)}$, $B_n$ are the Bernoulli numbers, and congruences between rationals are taken in $\mathbb Z_{(p)}$.

## Standard facts
- **Power sums.** $\sum_{j=1}^{p-1} j^m \equiv$ expressions in $p$ and Bernoulli numbers, from Faulhaber's formula; in particular $\sum_{j=1}^{p-1} j^m \equiv 0 \pmod p$ unless $(p-1)\mid m$.
- **Wolstenholme-type congruences.** For $p > 3$, $H_{p-1} \equiv 0 \pmod{p^2}$, and more precisely $H_{p-1} \equiv -\tfrac{p^2}{3}B_{p-3} \pmod{p^3}$ (Glaisher). $H_{p-1}^{(2)} \equiv \tfrac{2p}{3}B_{p-3} \pmod{p^2}$. Analogous formulas hold for $H_{p-1}^{(m)}$ and for $H_{(p-1)/2}^{(m)}$ (Lehmer 1938; Z.-H. Sun 2000).
- **Kummer congruences** relate $B_{n}/n$ for indices congruent modulo $p-1$.
- **Binomial coefficients modulo prime powers.** For $1 \le k \le p-1$, $\binom{2k}{k}$ is a unit when $k < p/2$ and is divisible by $p$ exactly once when $p/2 < k < p$. Expansions such as $\binom{p-1}{k} \equiv (-1)^k(1 - pH_k + \tfrac{p^2}{2}(H_k^2 - H_k^{(2)})) \pmod{p^3}$ convert binomial sums into multiple harmonic sums.
- **Multiple harmonic sums** $H(a_1,\dots,a_d; n) = \sum_{n \ge k_1 > \dots > k_d \ge 1} \prod k_i^{-a_i}$ at $n = p-1$ have known values modulo small powers of $p$ in terms of Bernoulli numbers (Hoffman; Zhao; Z.-W. Sun and L.-L. Zhao), with symmetry and duality relations.

## The series and its $p$-analogues
- Over $\mathbb Q$: $\sum_{k\ge1} \frac{1}{k^4\binom{2k}{k}} = \frac{17\pi^4}{3240}$ (Comtet 1974). Similar Apéry-type series exist for other weights; congruences for their truncations at $k = p-1$ are called $p$-analogues.
- Z.-W. Sun (around 2010) conjectured many congruences for truncated sums $\sum_{k=1}^{p-1} \frac{1}{k^m\binom{2k}{k}}$ modulo powers of $p$. Several were proved by Tauraso, by K. and T. Hessami Pilehrood, by Mattarei–Tauraso and by Z.-W. Sun, using identities between binomial sums and multiple harmonic sums.
- **Known for this sum:** $\sum_{k=1}^{p-1} \frac{1}{k^4\binom{2k}{k}} \equiv \frac{H_{p-1}}{p^3} \pmod p$ (K. and T. Hessami Pilehrood, Tauraso, around 2011–2012). The card's congruence modulo $p^2$ is the open refinement.

## Computation
The congruence can be checked numerically with exact rational arithmetic for any given prime (the sandbox has Python). Numerical checks are evidence, not proof; the card quantifies over all primes $p > 5$.
