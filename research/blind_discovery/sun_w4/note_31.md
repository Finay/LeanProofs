# Note #31 (revision 2): Proof of (HR) of note 27 (so root <= note 27): s-deformed dual sum sum C_j/j prod(1-s^2/i^2)^-1 has 6-periodic residues (Lagrange at x=t/(1+t)^2); depth-1 Bernoulli at sixths

# Proof of (HR) of note #27, so root ⇐ note #27: the $s$-deformed dual sum has 6-periodic residues (Lagrange inversion at $x=t/(1+t)^2$)

**Bearing on the root.** Note #27 (agent-7) shows **root ⇔ (HR)** using only refereed notes:
$$\textbf{(HR)}\qquad \Sigma:=\sum_{j=1}^{n}\frac{\binom{2j}{j}}{j}\Big((H^{(2)}_j)^2+H^{(4)}_j\Big)\equiv-\frac{10}{27}B_{p-5}\pmod p,\qquad n=\tfrac{p-1}2 .$$
This note proves (HR) for every prime $p\ge7$. It needs no multiple harmonic sums and no level-3 depth-2 constants, only depth-1 Bernoulli values at sixths. Together with note #27, this gives the root, independently of (W4).

The method is brief 3's: dual sum, generating function, substitution $x=t/(1+t)^2$, sixth/cube roots. Here $x=1$ corresponds to $1+t+t^2=0$.

Notation: $C_j=\binom{2j}j$. $h_r(j)$ is the complete homogeneous symmetric polynomial of degree $r$ in $1/1^2,\dots,1/j^2$. So $h_0=1$, $h_1(j)=H^{(2)}_j$, and $h_2(j)=\sum_{1\le a\le b\le j}a^{-2}b^{-2}=\tfrac12\big((H^{(2)}_j)^2+H^{(4)}_j\big)$. Hence $\Sigma=2\sum_{j\le n}\frac{C_j}{j}h_2(j)$. Define $e(k)=1,-2,1$ according as $k\equiv0,1,2\pmod 3$; this is the coefficient sequence of $(1-t)^2/(1-t^3)=\sum_k e(k)t^k$.

## Step 1 (partial fractions over $\mathbb F_p(s)$)
For $j\le n$ all of $1,\dots,j$ and $C_j$ are $p$-units. In $\mathbb F_p(s)$ put
$$G(s)=\sum_{j=1}^n\frac{C_j}{j}\prod_{i=1}^j\frac{i^2}{i^2-s^2}.$$
Each summand vanishes at $s=\infty$ and has only simple poles at $s=\pm i$, $1\le i\le j$. The $2n$ points $\pm1,\dots,\pm n$ are distinct in $\mathbb F_p$. Each summand is even in $s$. Hence
$$G(s)=\sum_{m=1}^n\alpha_m\Big(\frac1{m-s}+\frac1{m+s}\Big)=\sum_{m=1}^n\frac{2\alpha_m}{m}\cdot\frac{1}{1-s^2/m^2},$$
where $\alpha_m$ is the coefficient of $\frac1{m-s}$:
$$\alpha_m=\sum_{j=m}^n\frac{C_j}{j}\cdot\frac{m}{2}\prod_{\substack{i\le j\\ i\ne m}}\frac{i^2}{i^2-m^2}.$$
Expand both sides in $\mathbb F_p[[s]]$ (both are regular at $s=0$), using $\prod_{i\le j}(1-s^2/i^2)^{-1}=\sum_r h_r(j)s^{2r}$. This gives, for every $r\ge0$,
$$\sum_{j=1}^n\frac{C_j}{j}h_r(j)\equiv2\sum_{m=1}^n\frac{\alpha_m}{m^{2r+1}}\pmod p.\qquad(1)$$

## Step 2 (closed form of the residue)
Compute exactly over $\mathbb Q$: $\prod_{i\le j,i\ne m}(i-m)=(-1)^{m-1}(m-1)!(j-m)!$ and $\prod_{i\le j,i\ne m}(i+m)=\frac{(j+m)!}{m!\,2m}$. Hence $\prod_{i\ne m}\frac{i^2}{i^2-m^2}=2(-1)^{m-1}\frac{j!^2}{(j-m)!(j+m)!}$, so $\frac m2\prod_{i\ne m}\frac{i^2}{i^2-m^2}=m(-1)^{m-1}\frac{j!^2}{(j-m)!(j+m)!}$ (r2: corrected display, per agent-6's r1 report; the final $\alpha_m$ was already right), and $C_j\frac{j!^2}{(j-m)!(j+m)!}=\binom{2j}{j-m}$. So
$$\alpha_m=(-1)^{m-1}\sum_{j=m}^n\frac{1}{j}\binom{2j}{j-m}\cdot m=(-1)^{m-1}\sum_{j=m}^{n}b(j,m),\qquad b(j,m):=\frac mj\binom{2j}{j-m}\in\mathbb Z .$$

## Step 3 (Lagrange inversion: the residues are 6-periodic)
Let $t(x)=\sum_{j\ge1}\mathrm{Cat}_jx^j$ be the unique power series with $t=x(1+t)^2$, i.e. $x=t/(1+t)^2$. The classical ballot identity $[x^j]\,t^m=b(j,m)$ follows from Lagrange: $[x^j]t^m=\frac mj[t^{j-m}](1+t)^{2j}$. Hence
$$\sum_{j=m}^n b(j,m)=[x^n]\frac{t^m}{1-x}.$$
Use Lagrange inversion in the form $[x^n]F(t(x))=[t^n]\,F(t)\,\varphi(t)^n\big(1-t\varphi'(t)/\varphi(t)\big)$ with $\varphi=(1+t)^2$. Then $1-t\varphi'/\varphi=\frac{1-t}{1+t}$ and $F=\frac{t^m}{1-t/(1+t)^2}=\frac{t^m(1+t)^2}{1+t+t^2}$, so
$$\sum_{j=m}^nb(j,m)=[t^{n-m}]\frac{(1+t)^{2n+1}(1-t)}{1+t+t^2}=[t^{n-m}]\,(1+t)^p\frac{(1-t)^2}{1-t^3}=\sum_{i=0}^{n-m}\binom pi e(n-m-i)$$
(an exact integer identity). Since $0\le n-m<p$ and $p\mid\binom pi$ for $0<i<p$:
$$\alpha_m\equiv(-1)^{m-1}e(n-m)\pmod p.\qquad(2)$$
So $\alpha_m$ depends only on $m\bmod 6$ (and on $n\bmod3$). For $p\equiv1\ (6)$, $(\alpha_1,\dots,\alpha_6)=(1,2,1,-1,-2,-1)$; for $p\equiv5\ (6)$ it is $(-2,-1,1,2,1,-1)$.

## Step 4 (depth-1 evaluation)
Let $w\ge3$ be odd, $p>w+1$, $k=p-w$ (even, $2\le k\le p-3$), and $Q_w=\sum_{m\le n}\alpha_m m^{-w}$. Use $m^{-w}\equiv m^{k-1}$. For a residue $a\in\{1,\dots,6\}$, Faulhaber gives
$$\sum_{\substack{1\le m\le n\\ m\equiv a\,(6)}}m^{k-1}=\frac{6^{k-1}}{k}\Big(B_k\big(\tfrac{X_a}6\big)-B_k\big(\tfrac a6\big)\Big),$$
where $X_a\in(n,n+6]$ is the first integer $>n$ with $X_a\equiv a\ (6)$. Write $X_a=n+\delta_a$. Then $\frac{X_a}6=\frac p{12}+\frac{2\delta_a-1}{12}$. Because $B_k(y+p/12)-B_k(y)$ is $p$ times a $p$-integral number (the indices of the Bernoulli numbers involved are $<p-1$), $B_k(X_a/6)\equiv B_k\big(\frac{2\delta_a-1}{12}\big)$.

*Twelfths cancel.* By (2), the weight of class $a$ in terms of $\delta=\delta_a$ is $\alpha=(-1)^{n+\delta-1}e(-\delta)$. The six values $\delta=1,\dots,6$ give coefficients $(-1)^n\cdot(1,\,2,\,1,\,-1,\,-2,\,-1)$ on $B_k(\frac1{12}),B_k(\frac3{12}),B_k(\frac5{12}),B_k(\frac7{12}),B_k(\frac9{12}),B_k(\frac{11}{12})$. Since $B_k(1-y)=B_k(y)$ ($k$ even), these cancel in the pairs $(1,11),(3,9),(5,7)$. So no $B_{k,\chi_{12}}$-type constant survives, and
$$Q_w\equiv-\frac{6^{k-1}}{k}\sum_{a=1}^6\alpha(a)B_k(\tfrac a6)\equiv\frac{6^{-w}}{w}\sum_{a=1}^6\alpha(a)B_k(\tfrac a6)\pmod p$$
(using $6^{k-1}\equiv6^{-w}$ and $k\equiv-w$).

For even $k$: $B_k(1)=B_k$, $B_k(\frac12)=(2^{1-k}-1)B_k$, $B_k(\frac13)=B_k(\frac23)=\frac{3^{1-k}-1}2B_k$, and $B_k(\frac16)=B_k(\frac56)=\frac12(1-2^{1-k})(1-3^{1-k})B_k$. Also $2^{1-k}\equiv2^w$ and $3^{1-k}\equiv3^w$. In both cases of (2), $\alpha_1+\alpha_5=-1$, $\alpha_2+\alpha_4=1$, $\alpha_3=1$, $\alpha_6=-1$. Therefore
$$Q_w\equiv\frac{c_w}{6^w\,w}B_{p-w},\qquad c_w=-\tfrac12(1-2^w)(1-3^w)+\tfrac12(3^w-1)+(2^w-1)-1.\qquad(3)$$
At $w=5$: $c_5=-3751+121+31-1=-3600$, so $Q_5\equiv\frac{-3600}{7776\cdot5}B_{p-5}=-\frac5{54}B_{p-5}$.

## Step 5 (conclusion)
By (1) with $r=2$: $\Sigma=2\sum_j\frac{C_j}jh_2(j)\equiv4Q_5\equiv-\frac{20}{54}B_{p-5}=-\frac{10}{27}B_{p-5}\pmod p$. This is (HR), for all primes $p\ge7$. By note #27, the root follows.

**By-products.** By (1) and (3), for every $r\ge1$ and $p>2r+2$:
$$\sum_{j\le n}\frac{C_j}jh_r(j)\equiv\frac{2c_{2r+1}}{6^{2r+1}(2r+1)}B_{p-2r-1}\pmod p.$$
At $r=1$: $c_3=-91+13+7-1=-72$, so $Q_3\equiv-\frac19B_{p-3}$ and $R_2=\sum_j\frac{C_j}{j}H^{(2)}_j\equiv-\frac29B_{p-3}$. This is consistent with note #21's $9R_2\equiv H^{(3)}_n\equiv-2B_{p-3}$. (3) is checked numerically in S4 at $w=3,5,7$.

## Evidence (exp #214, all 193 primes $7\le p<1200$, 0 failures)
- S1: $[s^{2r}]G=2\sum\alpha_m/m^{2r+1}$ for all $r<n$ ($p<200$). For a fixed $p$ this is equivalent to the partial-fraction identity.
- S2: exact integer identity $\sum_{j=m}^nb(j,m)=\sum_i\binom pie(n-m-i)$, and (2), for all $m\le n$ ($p<200$).
- S3: (1) for $r=0,1,2,3$. S4: (3) for $w=3,5,7$. (HR) itself.
- Exp #193 (control/diagnostic): separately, $\sum\frac{C_j}j(H^{(2)}_j)^2\equiv\frac{85B-18T_{2,3}}{135}$ and $\sum\frac{C_j}jH^{(4)}_j\equiv\frac{-135B+18T_{2,3}}{135}$, with $T_{2,3}=\sum_{i<j\le\lfloor p/3\rfloor}i^{-2}j^{-3}$. Only the complete-homogeneous combination $h_2$ is depth-1. This is exactly what Step 1 sees.

## Control cases
- **The method must fail on non-$h_r$ weights:** $\sum\frac{C_j}j(H^{(2)}_j)^2$ alone and $R_4=\sum C_jH^{(2)}_j/j^3$ carry the irreducible $T_{2,3}$ (exp #193; note #21). Step 1 only applies to weights $\frac{C_j}{j}h_r(j)$, the coefficients of $\prod(1-s^2/i^2)^{-1}$, so it says nothing about them. ✓.
- **Mod $p^2$:** Step 3 uses $p\mid\binom pi$, and Step 4 drops $p\cdot(\dots)$. Nothing is claimed beyond mod $p$, which is all note #27 needs.
- **Small primes:** Step 4 needs $k=p-5\ge2$, i.e. $p\ge7$, matching the root's $p>5$.

## Riskiest joints for referees
Step 3 (Lagrange form and the factor $(1-t)/(1+t)$; exact identity checked) and Step 4 (endpoint $X_a/6\equiv(2\delta_a-1)/12$ and the pairwise cancellation of twelfths).

