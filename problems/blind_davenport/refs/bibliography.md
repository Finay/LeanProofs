# Background: the Davenport constant (literature up to 2025)

Curated for a blinded discovery run. It lists **published results only**, as stated by their authors, with no hints about the target's truth value. The target card `DAV.gao_geroldinger` states the Gao–Geroldinger conjecture $\mathsf D(G) - \mathsf D^*(G) \le r(G) - 1$, which was **open** as of 2025.

## Notation
- $G \cong C_{n_1}\oplus\cdots\oplus C_{n_r}$ with $1<n_1\mid\cdots\mid n_r$. Here $r(G)=r$ is the rank, $\exp(G)=n_r$ the exponent, and $|G|=\prod n_i$.
- A *sequence* over $G$ is a finite multiset of elements. It is *zero-sum free* if no nonempty subsequence sums to $0$.
- $\mathsf D(G)$, the Davenport constant, is one more than the maximal length of a zero-sum free sequence. $\mathsf D^*(G) = 1+\sum_i (n_i-1)$.
- In the Lean definitions (`Definitions.Def_DAV_Defs`): `DAV.Grp n` is $\prod_i \mathbb Z/n_i$, `DAV.ZeroSumFree`, `DAV.dstar` and `DAV.davenport`.

## Basic facts
- **Lower bound.** $\mathsf D(G)\ge \mathsf D^*(G)$. With $e_i$ the generator of the $i$-th summand, the sequence $e_1^{\,n_1-1}\cdots e_r^{\,n_r-1}$ is zero-sum free.
- **Direct sums.** $\mathsf D(G\oplus H)\ge \mathsf D(G)+\mathsf D(H)-1$, because the concatenation of zero-sum free sequences from the two summands is zero-sum free.
- **Cyclic groups.** $\mathsf D(C_n)=n$.
- **Upper bound** (van Emde Boas–Kruyswijk 1969; Meshulam 1990): $\mathsf D(G)\le \exp(G)\bigl(1+\log\tfrac{|G|}{\exp(G)}\bigr)$.

## Where $\mathsf D = \mathsf D^*$
- **J. E. Olson (1969)**, *A combinatorial problem on finite abelian groups I, II*, J. Number Theory 1. $\mathsf D(G)=\mathsf D^*(G)$ for $p$-groups (via the group ring $\mathbb F_p[G]$) and for groups of rank at most 2.
- It is conjectured that $\mathsf D(G)=\mathsf D^*(G)$ for groups of rank 3 and for $G=C_n^r$. Both were open as of 2025.

## Where $\mathsf D > \mathsf D^*$
- **P. van Emde Boas, D. Kruyswijk; P. C. Baayen (1967–1969):** the first groups with $\mathsf D(G)>\mathsf D^*(G)$, for example $C_2^4\oplus C_6$ (rank 5), where $\mathsf D(G)=\mathsf D^*(G)+1$.
- **A. Geroldinger, R. Schneider (1992)**, *On Davenport's constant*, J. Combin. Theory Ser. A 61. Infinite families with $\mathsf D(G)>\mathsf D^*(G)$, including groups of rank 4.
- **M. Mazur (1992)**, *A note on the growth of Davenport's constant*, Manuscripta Math. 74. For groups of the form $C_2^{\,r-1}\oplus C_{2k}$, the gap $\mathsf D(G)-\mathsf D^*(G)$ grows at least logarithmically in the rank $r$.

## The conjecture
- **W. Gao, A. Geroldinger (2006)**, *Zero-sum problems in finite abelian groups: a survey*, Expo. Math. 24, 337–369, Conjecture 3.7: $\mathsf D(G)-\mathsf D^*(G)\le r(G)-1$ for every nontrivial finite abelian group $G$. Open as of 2025.
- **Background monograph:** A. Geroldinger, F. Halter-Koch (2006), *Non-Unique Factorizations*, Chapman & Hall/CRC, Chapter 5 (zero-sum theory).
