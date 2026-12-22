# Background (state of knowledge as of 2025)

- **Feige (SIAM J. Comput. 2006)** proved that for independent nonnegative $X_i$ with $\mathbb{E}X_i\le1$, $\Pr[\sum X_i < n+\delta] \ge \min(\delta/(1+\delta), 1/13)$, and conjectured that $1/13$ can be replaced by $1/e$. The case $\delta=1$, $\mathbb{E}X_i=1$ (this card) is the central case.
- **Improvements of the constant:** He–Zhang–Zhang (2010, fourth-moment method) $1/8$; Garnett (2020) $0.14$; Guo–He–Ling–Liu (2020) about $0.1798$. Special cases: identically distributed variables, discrete log-concave distributions (Alqasem–Aravinda–Marsiglietti–Melbourne 2024), small $n$.
- **Standard reductions:** by convexity it suffices to treat each $X_i$ supported on at most two points (one of them can be taken in $[0,1)$ or $0$); the extremal candidate is $X_i\in\{0,n+1\}$. Tools used in the literature: moment methods, Chebyshev/Markov-type bounds, conditioning on the largest variable, "Bernstein-type" estimates.
- The sandbox has Python for numerical optimisation over two-point distributions.
