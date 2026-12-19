# Background (state of knowledge as of 2025)

Notation: $[N] = \{1,\dots,N\}$; $A$ is *admissible* if $\prod_{a\in S} a = \prod_{b \in T} b$ for $S, T \subseteq A$ implies $|S| = |T|$.

## The problem
- Erdős Problem #786 (erdosproblems.com) asks (i) whether for every $\varepsilon>0$ there is an admissible infinite $A \subseteq \mathbb N$ of density $> 1-\varepsilon$, and (ii) whether there is an admissible $A \subseteq [N]$ with $|A| = (1-o(1))N$. The card is question (ii).
- The variant in which repeated factors are allowed (multiplicative relations with multiplicity) was studied by Erdős, by Ruzsa and Sárközy, and by Granville and Soundararajan, and answered negatively there.

## Standard facts and tools
- **Constructions.** Primes are admissible. A set of integers lying in a short multiplicative window $(x, x^{1+\delta}]$ with $\delta$ small is admissible, because products of different numbers of its elements fall in disjoint ranges.
- **Prime factorisation as linear algebra:** an integer is a vector of exponents; an equal-product relation $\prod_S a = \prod_T b$ is a linear relation $\sum_{S} v(a) = \sum_T v(b)$ with 0/1 coefficients. Admissibility says every such relation is balanced.
- **Smooth and rough numbers:** the count of $y$-smooth numbers up to $N$ is $N\rho(\log N/\log y)$ (Dickman); almost all integers up to $N$ have $\sim \log\log N$ prime factors (Hardy–Ramanujan, Erdős–Kac).
- **Mertens:** $\sum_{p\le x} 1/p = \log\log x + O(1)$; $\sum_{n \le N} 1/n = \log N + O(1)$.

## Computation
The sandbox has Python; small cases can be searched exhaustively (the largest admissible subset of $[N]$ for small $N$ is cheap to compute). Numerical checks are evidence, not proof.
