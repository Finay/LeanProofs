# Note #4 (revision 1): Uncoloured finite identity 17H4_n = 36 L4(n) + sum Q(n,k)/(k^2 C(n+k,k)); root <=> plain-MHS congruence mod p^4

# An uncoloured finite identity isolating $\sum_{k\le n}1/(k^4\binom{2k}{k})$ (with Comtet's 36/17), and the resulting reduction of the root to plain MHS

**Bearing on the root.** This is a finite identity, valid for every $n\ge1$, of the form $17H^{(4)}_n=36L_4(n)+\sum_{k\le n}\frac{Q(n,k)}{k^2\binom{n+k}{k}}$. Its kernel $1/\binom{n+k}{k}$ and its weight-2 harmonic numerator $Q$ involve **no 6-periodic colouring**. At $n=p-1$ every ingredient is a plain (uncoloured) harmonic-type sum. So the root becomes a congruence mod $p^4$ between ordinary nested harmonic sums (the MHS toolkit of brief #4), with no cyclotomic/level-6 sums. Compare note #2, which reaches a *coloured* condition $(\star)$, and dead end #3, whose ansatz could not isolate $L_4$. The identity below lies **outside** the ansatz of #3: its numerator depends jointly on $n$ and $k$ through $H_{n+k}$, $H_{n-k}$ and $H^{(2)}_{n-k}$. Within #3's own scope, #3 is not contradicted.

Notation: $C_k=\binom{2k}{k}$; $L_m(n)=\sum_{k=1}^n\frac{1}{k^mC_k}$; $H^{(a)}_j=\sum_{i\le j}i^{-a}$, $H_j=H^{(1)}_j$.

## Statement W4 (conjecture: verified exactly for $1\le n\le 90$, exp #45)
For $1\le k\le n$ put $u=H_{n+k}-H_n$ and $v=H_n-H_{n-k}$, and
$$Q(n,k)=\tfrac12\big(H_{k-1}^2-H^{(2)}_{k-1}\big)-6H_{k-1}u-H_{k-1}v+6uv+\tfrac12v^2-\tfrac{11}{2}\big(H^{(2)}_n-H^{(2)}_{n-k}\big).$$
Then for every $n\ge1$
$$17\,H^{(4)}_n\;=\;36\,L_4(n)\;+\;\sum_{k=1}^n\frac{Q(n,k)}{k^2\binom{n+k}{k}}.\qquad(\mathrm{W4})$$
Letting $n\to\infty$ (with $k$ fixed, $u,v\to0$ and the $H^{(2)}$ difference $\to0$; the tail is dominated because $1/\binom{n+k}{k}\le 1/\binom{n+k}{1}$ for $k\ge1$ — not needed for the root) recovers Comtet's $\zeta(4)=\frac{36}{17}\sum_k\frac{1}{k^4C_k}$.

**How it was found.** Exact linear algebra (exps #31, #34, #38): $H^{(4)}_n$ was taken against $L_4(n)$ plus 41 kernel sums $\sum_k h(n,k)/(k^2\binom{n+k}k)$, with $h$ running over all degree-2 monomials in $\{H_n,H_k,H_{n+k},H_{2k},H_{n-k},1/k,1/n,1/(n+k)\}$ and over $H^{(2)}$ at $n,k,n+k,2k,n-k$. The system has 59 equations, rank 40. The $L_4$-coefficient is forced to $36/17$. The solution was simplified with the two null-space relations (one is $\frac1{n(n+k)}=\frac1k(\frac1n-\frac1{n+k})$; the other is a genuine relation among the kernel sums) to remove every $H_n$-only term, which gives $Q$ above. Exp #45 then checks the simplified (W4) directly in exact rationals for all $n\le 90$.

**Status of W4: conjecture with strong evidence. No proof yet.** A proof is a telescoping (creative-telescoping-with-harmonic-numbers) certificate: show $R(n)-R(n-1)=0$ for $R=$ RHS$-$LHS. The weight-2 analogue below has a two-line telescoping proof, which suggests the shape of the certificate.

## Lower-weight companions (same kernel family)
- **W2 (proved).** $3L_2(n)=H^{(2)}_n+\sum_{k=1}^n\frac{1}{k^2\binom{n+k}{k}}$. *Proof.* Write $f(n,k)=\frac{(k-1)!\,n!}{k\,(n+k)!}=\frac1{k^2\binom{n+k}{k}}$. Then $f(n,k)-f(n-1,k)=-\frac{(k-1)!(n-1)!}{(n+k)!}$. With $g(k)=\frac{(k-1)!(n-1)!}{(n+k-1)!}$ one has $g(k)-g(k+1)=n\frac{(k-1)!(n-1)!}{(n+k)!}$. So $\sum_{k<n}[f(n,k)-f(n-1,k)]=-\frac1n(g(1)-g(n))=-\frac1{n^2}+\frac{(n-1)!^2}{n(2n-1)!}$. Adding $1/n^2$ and $f(n,n)=\frac{(n-1)!^2}{2n(2n-1)!}$ gives $\frac{3}{2n}\frac{(n-1)!^2}{(2n-1)!}=\frac{3}{n^2C_n}$, which is the increment of $3L_2$. Induction on $n$ completes the proof. Exp #45 also checks it for $n\le90$.
- **W3 (Apéry, classical).** $H^{(3)}_n+\frac52\sum_{k\le n}\frac{(-1)^k}{k^3C_k}=\frac12\sum_{k\le n}\frac{(-1)^k}{k^3\binom nk\binom{n+k}k}$ (exp #45, $n\le 90$; also recovered in #3).

## Specialisation at $n=p-1$ (exact; exp #48, all primes $7\le p\le139$)
For $1\le k\le p-1$:
- $\frac{1}{\binom{p-1+k}{k}}=\frac kp\,E_k$ with $E_k=\prod_{j<k}(1+p/j)^{-1}$ (a $p$-adic unit);
- $u=\frac1p+a_k$ with $a_k=\sum_{i=1}^{k-1}\frac1{p+i}$;
- $v=v_k=\sum_{j=1}^k\frac1{p-j}$;
- $H^{(2)}_{p-1}-H^{(2)}_{p-1-k}=d_k=\sum_{j=1}^k\frac1{(p-j)^2}$.

All of $E_k,a_k,v_k,d_k$ are $p$-integral, and expanding them in $p$ gives plain nested harmonic sums. Only $u$ carries a $1/p$, and $Q$ is linear in $u$. Hence $Q=\frac6p(v_k-H_{k-1})+R_k$ with
$R_k=\tfrac12(H_{k-1}^2-H^{(2)}_{k-1})-6H_{k-1}a_k-H_{k-1}v_k+6a_kv_k+\tfrac12v_k^2-\tfrac{11}2d_k$. Then (W4) at $n=p-1$ reads, **exactly**,
$$36\,S_p=17H^{(4)}_{p-1}-\frac{6}{p^2}X_1-\frac1pX_0,\qquad X_1=\sum_{k=1}^{p-1}\frac{E_k}{k}(v_k-H_{k-1}),\quad X_0=\sum_{k=1}^{p-1}\frac{E_k}{k}R_k .$$
Exp #48 confirms the equality for every prime $7\le p\le 139$. It also finds $v_p(X_1)=3$ and $v_p(X_0)=0$ generically.

## What the root and the mod-$p$ result become
Given $H^{(4)}_{p-1}\equiv\frac45pB_{p-5}\pmod{p^2}$ (needs its own card; see note #2's referee reports):
- **Root $\iff$** $6X_1+pX_0\equiv-\frac{36H_{p-1}}{p}+\frac{96}{5}p^3B_{p-5}\pmod{p^4}$. (Exp #48: the difference has valuation exactly 4 for all $7\le p\le139$, so the statement mod $p^5$ is false. That is the control case.)
- **Known mod-$p$ result $\iff$** $6X_1+pX_0\equiv-\frac{36H_{p-1}}{p}\pmod{p^3}$ (exp #48: valuation $\ge3$ throughout).

Expanding $E_k=\sum_r(-p)^rS_{k-1}(\{1\}^r)$ (non-strict) and $v_k=-\sum_{s\ge0}p^sH^{(s+1)}_k$ etc. turns $X_1,X_0$ into $\mathbb Z$-combinations of $p^{w-2}\times$(MHS of weight $w$, indices in $\{1,2,\dots\}$, mixing strict and non-strict inequalities). For the **root** we need weight 2 mod $p^4$, weight 3 mod $p^3$, weight 4 mod $p^2$ and weight 5 mod $p$, all *uncoloured*. For the **mod-$p$ result** we need one order less (weight 2 mod $p^3$, weight 3 mod $p^2$, weight 4 mod $p$).

## Next steps (my brief #6 will pursue 1–2)
1. Prove W4 (find the telescoping certificate).
2. Carry out the MHS expansion to get a complete mod-$p$ proof (Stage 1 of brief #6). This uses only classical MHS values mod $p^3$.
3. (Brief #4) the weight-5 / mod-$p^4$ table for the root.

