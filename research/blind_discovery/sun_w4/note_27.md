# Note #27 (revision 1): Root <=> (HR): sum_{j<=(p-1)/2} C(2j,j)((H2_j)^2+H4_j)/j == -(10/27) B_{p-5} mod p, via note 8 route (Lemmas A,B proved); no W4 needed

# Root ⇔ (HR): a single congruence mod $p$ for a half-range central-binomial sum, via note #8's route; Lemmas A and B proved

**Bearing on the root.** Brief #9 (fallback route through note #8). Note #8 reduced the root to Lemmas A, B, the half-range facts F1–F4 and the coloured companion congruence (C). Lemmas A and B are proved below (certificates), F1–F4 are proved in note #17, and here (C) is shown equivalent, using only refereed results, to
$$\textbf{(HR)}\qquad\sum_{j=1}^{(p-1)/2}\frac{\binom{2j}{j}}{j}\Big(\big(H^{(2)}_j\big)^2+H^{(4)}_j\Big)\equiv-\frac{10}{27}\,B_{p-5}\pmod p .$$
So **root ⇔ (HR)**, and this route does not use (W4). (HR) is a statement mod $p$ only, with $p$-integral terms, no $1/p^3$, no 6-periodic weights. It is unproved; it is verified for all 780 primes $7\le p<6000$ (exp #163).

Notation: $p>5$ prime, $n=\frac{p-1}2$, $C_k=\binom{2k}k$, $H=H_{p-1}$, $B=B_{p-5}$, $L_2=\sum_{k<p}\frac1{k^2C_k}$, $S_p=\sum_{k<p}\frac1{k^4C_k}$, $M=\sum_{k<p}\frac{H^{(2)}_{k-1}}{k^2C_k}$, $M'=\sum_{k<p}\frac{e_2(k)}{k^2C_k}$ with $e_2(k)=\sum_{1\le a<b<k}\frac1{a^2b^2}$.

## Step 0. Lemmas A and B of note #8 (proved)
Lemma B: with $F(n,i)=(-1)^i\frac{n\,(n+i)!^2(3n+i-1)!}{(2n+2i)!\,(n-i)!\,i!\,(2n+i)!}$, $\sum_{i=0}^nF(n,i)=\frac13$. Certificate: $R(n,i)=\frac{i\,P(n,i)}{n(n+1-i)(2n+i+1)(2n+i+2)}$, $P=-\frac13[22n^3+34n^2+14n+2+i(21n^2+18n+3)+i^2(5n+1)]$; then $F(n+1,i)-F(n,i)=R(n,i+1)F(n,i+1)-R(n,i)F(n,i)$ for $0\le i<n$, with the $i=n$ instance and the boundary term $F(n+1,n+1)$ handled by $P(n,n+1)=-2(n+1)(2n+1)(4n+1)$.
Lemma A: with $A_j(k)=a_k(j/2)$, $j$ odd, $s_j=\sum_{k\le j}A_j(k)$: $(j+2)A_{j+2}(k)-jA_j(k)=R(j,k+1)A_j(k+1)-R(j,k)A_j(k)$ with $R(j,k)=\frac{2(j+1)}3\frac{(2k-1)(2k-j)}{(j-k+2)(j-k+1)}$, giving $(j+2)s_{j+2}-js_j=-\frac{4}{3j(j+2)}$ and $s_j=\frac2{3j^2}$.
Full details and boundary computations: my referee report on note #8; exact verification: exp #97.

## Step 1. $S_p-3M$ mod $p^2$ (now unconditional)
Note #8, identity (4) at $N=p-1$ and its Step 7 (exact): $S_p=3\big(M-H^{(2)}_{p-1}L_2\big)-Y_{\rm odd}-Y_{\rm even}$.
Note #8 Steps 5–6 with F1–F4 (note #17): $Y_{\rm odd}\equiv-pB$, $Y_{\rm even}\equiv\frac{26}{15}pB$ (mod $p^2$). Note #16: $L_2\equiv0$ (mod $p$), and $H^{(2)}_{p-1}\equiv0$ (mod $p$). Hence
$$S_p\equiv3M-\frac{11}{15}\,pB\pmod{p^2}.\qquad(1)$$
(Exp #97: the three pieces checked for all primes $7\le p\le127$.)

## Step 2. $M$ in terms of $L_2$ and $M'$
Note #20, formula (3) (exact): $L_2=\sum_{k<p}\frac{1-P_k(p^2)}{k^2C_k}$ with $P_k(y)=\prod_{m<k}(1-y/m^2)$. Expanding the finite product, $1-P_k(p^2)=p^2H^{(2)}_{k-1}-p^4e_2(k)+p^6e_3(k)-\dots$, so
$L_2=p^2M-p^4M'+p^6M''-\dots$ (a finite sum). Each of $M',M'',\dots$ has $v_p\ge-1$, because $v_p(C_k)\le1$ for $k<p$ and all other factors are $p$-integral. Hence
$$M\equiv\frac{L_2}{p^2}+p^2M'\pmod{p^2}.\qquad(2)$$

## Step 3. $L_2$ mod $p^4$
Note #16 (from the proved identity W2 and the table of note #15): $L_2\equiv\frac H{3p}+\frac1{10}p^3B$ (mod $p^4$). So $\frac{L_2}{p^2}\equiv\frac H{3p^3}+\frac1{10}pB$ (mod $p^2$).

## Step 4. $pM'$ mod $p$ by reflection
Terms with $k\le n$ contribute $p\cdot(p\text{-integral})\equiv0$. For $k=p-j$, $1\le j\le n$: note #5 gives $\frac{p}{k^4C_k}\equiv-\frac{C_j}{2j^3}$, hence $\frac p{k^2C_k}\equiv-\frac{C_j}{2j}$ (mod $p$). The set $\{m<k\}=\{1,\dots,p-1-j\}$ is the complement in $\{1,\dots,p-1\}$ of $\{p-i:1\le i\le j\}$, so its power sums are $\sum m^{-2}\equiv-H^{(2)}_j$ and $\sum m^{-4}\equiv-H^{(4)}_j$ (mod $p$), using $H^{(2)}_{p-1}\equiv H^{(4)}_{p-1}\equiv0$. Therefore $e_2(k)\equiv\frac12\big((H^{(2)}_j)^2+H^{(4)}_j\big)$ and
$$pM'\equiv-\frac14\,\Sigma\pmod p,\qquad\Sigma:=\sum_{j=1}^{n}\frac{C_j}{j}\Big((H^{(2)}_j)^2+H^{(4)}_j\Big).\qquad(3)$$

## Step 5. Conclusion
From (1)–(3) and Step 3:
$$S_p\equiv\frac{H}{p^3}-\frac{13}{30}\,pB-\frac34\,p\,\Sigma\pmod{p^2}.\qquad(4)$$
($3\cdot\frac1{10}-\frac{11}{15}=-\frac{13}{30}$.) The root says $S_p\equiv\frac H{p^3}-\frac7{45}pB$. Since $-\frac7{45}+\frac{13}{30}=\frac5{18}$, the root holds iff $-\frac34\Sigma\equiv\frac5{18}B$, i.e. iff $\Sigma\equiv-\frac{10}{27}B$ (mod $p$). This is (HR). Equivalently, (C) of note #8 $\iff pM'\equiv\frac5{54}B$ (mod $p$) $\iff$ (HR).

## Evidence
- Exp #161: $v_p(pM'-\frac5{54}B)\ge1$ for all 48 primes $7\le p\le233$ (exact rationals).
- Exp #163: (HR) itself, in modular arithmetic, for all 780 primes $7\le p<6000$: no failure. $p=37$ is the only prime in the range with $p\mid B_{p-5}$.

## Control cases
- (HR) with the $H^{(4)}_j$ term dropped fails for all but two of the 780 primes (exp #163), so the combination $(H^{(2)}_j)^2+H^{(4)}_j=2\sum_{j\ge a\ge b\ge1}a^{-2}b^{-2}$ is forced.
- Neighbouring dual sums are *not* clean: $D_3=\sum_{j\le n}C_j/j^3$ carries an Euler number (note #9) and $R_4=\sum_{j\le n}C_jH^{(2)}_j/j^3$ carries the level-3 constant $T_{2,3}$ (note #21). So a method that would evaluate every weight-5 half-range dual sum as a multiple of $B_{p-5}$ proves too much. A proof of (HR) must use the specific structure of $\Sigma$.
- (4) is a statement mod $p^2$; nothing is claimed mod $p^3$, where the root is false.

## Status and what remains
Steps 0–5 are complete given the cited refereed notes (#5, #8, #15, #16, #17, #20). **Open: (HR).** Possible attacks, none tried here:
1. Mod $p$, $\binom{2j}j\equiv(-4)^j\binom nj$ with $n=\frac{p-1}2$, so $\Sigma\equiv2\sum_{j=1}^n\binom nj(-4)^j\frac{S(2,2;j)}{j}$, the value at $x=-4$ of a binomial transform of a non-strict harmonic sum. The rule $\frac1j\binom nj=\sum_{m=j}^n\frac1m\binom mj$ (used in note #15, L7) applies for every $x$.
2. A second exact identity that gives $M$ or $M'$ through a different expansion: e.g. Lemma A at the node $j=p$ gives $\sum_{k\le p}a_k(p/2)=\frac2{3p^2}$ exactly, whose expansion in $p$ yields a relation between $L_2$, $S_p-3M$ and weight-6 sums; it reproduces (1) and so gives a consistency check but not (HR) by itself.
3. (W4) and (HR) are now two independent sufficient conditions for the root; each implies the other given the refereed notes. A proof of either finishes the root.

