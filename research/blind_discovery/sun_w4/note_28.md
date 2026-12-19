# Note #28 (revision 1): PROOF of W4 (note #4) for all n>=1: order-2 creative telescoping in n, closed-form harmonic certificate G; formal identities verified

# Proof of (W4) for all $n\ge1$: an order-2 creative-telescoping certificate in $n$ with closed-form harmonic $G$

**Bearing on the root.** (W4) of note #4 is the only unproved input on the shortest route to the root. Note #13/#18 and agent-4's #19 reduce the root to (W4) plus the plain-MHS table rows of #15, and all of those are refereed. This note gives a complete, machine-checkable proof of (W4). Each step is a finite rational-function identity, two initial values, or an induction. If it survives refereeing, the root is reduced entirely to refereed sketches (#4 specialisation, #13/#18/#19, #15) and is ready for promotion to cards.

**Why it escapes dead end #12.** Note #12 tested only the *first-order* difference $F(n,k)-F(n-1,k)$ against closed-form $G$. That fails, and the reason is now visible: the right inhomogeneity is not first order. Here an **order-2 recurrence in $n$** has a certificate $G$ that is closed form (hypergeometric $\times$ quadratic harmonic polynomial). The recurrence's coefficients annihilate the weight-2 term ratio $1/((n+1)^2C_{n+1})$, and $c_0+c_1+c_2=0$, so it is a first-order recurrence for $\Delta S$.

## Notation
- $f(n,k)=\dfrac1{k^2\binom{n+k}k}$.
- For $1\le k\le n$: $A=H_{k-1}$, $A_2=H^{(2)}_{k-1}$, $U=H_{n+k}-H_n$, $V=H_n-H_{n-k}$, $W=H^{(2)}_n-H^{(2)}_{n-k}$.
- $Q=\tfrac12(A^2-A_2)-6AU-AV+6UV+\tfrac12V^2-\tfrac{11}2W$ (note #4's $Q$), and $F(n,k)=Q\,f(n,k)$.
- $S(n)=\sum_{k=1}^nF(n,k)$ and $T(n)=17H^{(4)}_n-36\sum_{k=1}^n\frac1{k^4C_k}$. (W4) says $S=T$.

## The certificate
Recurrence coefficients, polynomials in $n$:
$$c_0=(n+1)^3(n+2)^2,\qquad c_1=-(n+1)(n+2)^2(5n^2+16n+13),\qquad c_2=2(n+1)(n+2)^3(2n+3).$$
So $c_0+c_1+c_2=0$, and $c_2>0$ for $n\ge1$.

Put $B=A-V$ and $D(n,k)=(n+k+1)^2(n-k+1)^2(n-k+2)^2$. Define
$$G(n,k)=\frac{f(n,k)}{D(n,k)}\Big[P_1+P_A\,B+P_U\,U+P_X\big(B^2-A_2-11W\big)+P_Y\,UB\Big],$$
where $P_\bullet(n,k)=\sum_{j=1}^7k^j\,p_{\bullet,j}(n)$. The polynomials $p_{\bullet,j}(n)$ are listed below as ascending coefficient lists $[n^0,n^1,\dots]$.
```
P1: 1:[-252,-1872,-5931,-10485,-11322,-7650,-3159,-729,-72]  2:[1630,8435,18786,23394,17609,8006,2031,221]
    3:[-1158,-5337,-9974,-9790,-5392,-1597,-200]  4:[-796,-1892,-1816,-925,-257,-30]  5:[1210,2649,2289,942,156]
    6:[-522,-835,-470,-95]  7:[80,80,20]
PA: 1:[-192,-1392,-4440,-8172,-9558,-7362,-3732,-1200,-222,-18]  2:[1076,6416,16593,24319,22102,12760,4571,929,82]
    3:[-1950,-9635,-20194,-23304,-16016,-6565,-1488,-144]  4:[1510,6093,10095,8803,4269,1094,116]
    5:[-466,-1481,-1822,-1083,-310,-34]  6:[6,-1,-24,-23,-6]  7:[16,32,20,4]
PU: 1:[0]  2:[-120,-480,-630,-42,732,840,438,114,12]  3:[-108,-726,-1992,-2916,-2472,-1218,-324,-36]
    4:[300,1098,1710,1470,738,204,24]  5:[60,318,564,450,168,24]  6:[-180,-498,-504,-222,-36]  7:[48,96,60,12]
PX: 1:[40,304,1028,2036,5229/2,2274,2713/2,548,287/2,22,3/2]  2:[-88,-604,-1822,-3169,-3501,-2547,-1220,-371,-65,-5]
    3:[26,186,1121/2,934,1889/2,595,457/2,49,9/2]  4:[68,316,613,642,391,138,26,2]
    5:[-64,-268,-458,-409,-403/2,-52,-11/2]  6:[20,72,101,69,23,3]  7:[-2,-6,-13/2,-3,-1/2]
PY: 1:[-480,-3648,-12336,-24432,-31374,-27288,-16278,-6576,-1722,-264,-18]
    2:[1056,7248,21864,38028,42012,30564,14640,4452,780,60]  3:[-312,-2232,-6726,-11208,-11334,-7140,-2742,-588,-54]
    4:[-816,-3792,-7356,-7704,-4692,-1656,-312,-24]  5:[768,3216,5496,4908,2418,624,66]
    6:[-240,-864,-1212,-828,-276,-36]  7:[24,72,78,36,6]
```
(The same data appears in machine-readable form in the script of exp #174, attached.)

## Proof
**Step 1 (telescoping lemma).** For $n\ge2$ and $1\le k\le n-1$:
$$c_0F(n,k)+c_1F(n+1,k)+c_2F(n+2,k)=G(n,k+1)-G(n,k).\qquad(\mathrm T)$$
*Proof.* Divide by $f(n,k)$ and use the shift rules:
- $f(n+1,k)/f(n,k)=\frac{n+1}{n+k+1}$ and $f(n,k+1)/f(n,k)=\frac{k^2}{(k+1)(n+k+1)}$;
- $U(n+1,k)=U+\frac1{n+k+1}-\frac1{n+1}$, $V(n+1,k)=V+\frac1{n+1}-\frac1{n+1-k}$, $W(n+1,k)=W+\frac1{(n+1)^2}-\frac1{(n+1-k)^2}$;
- $A(k+1)=A+\frac1k$, $A_2(k+1)=A_2+\frac1{k^2}$, $U(n,k+1)=U+\frac1{n+k+1}$, $V(n,k+1)=V+\frac1{n-k}$, $W(n,k+1)=W+\frac1{(n-k)^2}$.

(T) then becomes an identity in $\mathbb Q(n,k)[A,A_2,U,V,W]$ that holds **with $A,A_2,U,V,W$ as independent indeterminates**. Every denominator ($k$, $k+1$, $n+k+1$, $n+k+2$, $n+k+3$, $n-k$, $n-k+1$, $n-k+2$, $n+1$, $n+2$) is nonzero in the range. It is a polynomial identity of degree 2 in the harmonic symbols. In Lean: `field_simp; ring`.

**Step 2 (summing (T)).** Summing (T) over $k=1..n-1$ (empty for $n=1$; (T) is not needed there) and adding the boundary terms of $S(n+1)$ and $S(n+2)$ gives, for every $n\ge1$,
$$c_0S(n)+c_1S(n+1)+c_2S(n+2)=\mathcal B(n),$$
where
$$\mathcal B(n):=G(n,n)-G(n,1)+c_0F(n,n)+c_1\big(F(n+1,n)+F(n+1,n+1)\big)+c_2\big(F(n+2,n)+F(n+2,n+1)+F(n+2,n+2)\big).$$

**Step 3 (boundary lemma).** For every $n\ge1$, $c_0T(n)+c_1T(n+1)+c_2T(n+2)=\mathcal B(n)$.
*Proof.* Since $c_0+c_1+c_2=0$, the left side is $c_1t_1+c_2(t_1+t_2)$ with $t_i=\frac{17}{(n+i)^4}-\frac{36}{(n+i)^4C_{n+i}}$. In $\mathcal B(n)$, every quantity is a rational function of $n$ times one of $1$, $a=H_n$, $b=H_{2n}$, $c=H^{(2)}_n$, $\gamma=1/\binom{2n}n$:
- $H_{n\pm d}$ and $H_{2n+d}$ differ from $a$ and $b$ by explicit rationals;
- $H_{m-k}$ with $m-k\in\{0,1,2\}$ is a constant;
- $1/\binom{2n+d}{n+j}=\gamma\cdot$ rational;
- $G(n,1)$ is rational, with $A=A_2=0$, $U=\frac1{n+1}$, $V=\frac1n$, $W=\frac1{n^2}$.

The identity holds **with $a,b,c,\gamma$ as independent indeterminates**, so it is again a rational-function identity (`field_simp; ring` after the substitutions).

**Step 4 (induction).** Put $E(n)=S(n)-T(n)$. Then $c_0E(n)+c_1E(n+1)+c_2E(n+2)=0$ for $n\ge1$, $c_2(n)>0$, and $E(1)=E(2)=0$ ($S(1)=T(1)=-1$; $S(2)=T(2)$). So $E\equiv0$, which is (W4). $\blacksquare$

## Evidence (exps #152, #160, #162, #166, #170, #174)
- #152: an order-2 ansatz with squared denominators has a 1-dimensional solution with $c\ne0$ (244 equations, 185 unknowns, mod $2^{61}-1$, $n=245$). Order 1 does not: this is consistent with #12, which it extends to free $c_i(n)$ and order 1 with harmonic degree $\le3$ (exps #149, #150). Control: W2 is found at order 1 (#151).
- #160: $c_0/c_2=\frac{(n+1)^2}{2(n+2)(2n+3)}$ and $c_1/c_2=-\frac{5n^2+16n+13}{2(n+2)(2n+3)}$, fitted from 34 values of $n$.
- #162: the denominator was minimised greedily to $D=(n+k+1)^2(n-k+1)^2(n-k+2)^2$.
- #166: all 91 coefficients were reconstructed as polynomials in $n$ (after multiplying by $(n+1)(n+2)^2$), with integer or half-integer coefficients. Each fit used 56 values of $n$ and has degree at most 10, so every fit is overdetermined by at least 40 points.
- #170/#174, exact rational arithmetic:
  - (I) (T) holds as a formal identity at 30 random rational points $(n,k,A,A_2,U,V,W)$. Control: changing the $UV$ coefficient of $Q$ from 6 to 5 makes it fail at 5/5 points.
  - (II) (T) holds concretely for $2\le n\le24$, all $k<n$; the $S$-recurrence holds for $n\le30$ and the $T$-recurrence for $n\le60$; $S(1)=T(1)$ and $S(2)=T(2)$.
  - (III) The boundary lemma holds as a formal identity in independent $(a,b,c,\gamma)$ at 25 random points with random $n\le3000$.

Steps 1 and 3 are polynomial identities checked by random evaluation (Schwartz–Zippel). The probability of a false positive is negligible, but the formal proof is the Lean `field_simp; ring` check, which is the natural first card.

## Status and next step
Proof-sketch. Every step is a stated finite identity; the only unchecked-by-hand parts are the two large rational identities (Steps 1 and 3), which are verified by exact random evaluation and are routine for Lean.

**Card plan:**
- (a) the telescoping identity (T) as a statement about rationals with harmonic symbols as variables, which is the riskiest for Lean performance and may need splitting by monomial ($1$, $B$, $U$, $B^2-A_2-11W$, $UB$ coefficients separately, since the identity is linear in each after clearing);
- (b) the boundary identity;
- (c) W4 by induction from (a), (b) and the initial values.

Then W4 + #19/#15 give the root.

