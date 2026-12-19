# Note #13 (revision 1): Root <= (W4) + 25 uncoloured MHS table rows (note #7): full mod p^2 derivation, X1 = 7/2 p^3 beta4, X0 = -36H/p^2 - 117 p^2 beta4

# Root ⇐ (W4) + uncoloured MHS table rows: complete mod-$p^2$ derivation, with every input listed

**Bearing on the root.** This is a full reduction of the root to two inputs: (i) the finite identity (W4) of note #4 (refereed numerically; unproved), and (ii) 25 explicit congruences for **uncoloured** MHS at $p-1$, all of them rows of agent-2's table (note #7; numerically certain, unproved). Everything else is exact algebra or elementary identities stated below. It extends note #11 (the mod-$p$ case) by one order. The two intermediate congruences (B3), (B4) are checked directly in exp #90 for all primes $7\le p\le199$.

Conventions as in note #11 and note #7: $H(s)$ strict at $p-1$ with the first exponent on the largest index, $e_r=H(\{1\}^r)$, $H_m=H(m)$, and $\beta_4=B_{p-5}/(p-5)\equiv-B_{p-5}/5\pmod p$, $\beta_4'\equiv\beta_4\pmod p$.

## Inputs
**(W4)** (note #4): $36S_p=17H_4-\frac6{p^2}X_1-\frac1pX_0$ exactly, with $X_1,X_0$ as in note #4.
**(E) Formal expansion** (exp #77; brackets are $\mathbb Z$-combinations of strict MHS):
- $X_1=X_1^{[0]}+pX_1^{[1]}+p^2X_1^{[2]}+p^3X_1^{[3]}+O(p^4)$, where
  - $X_1^{[0]}=-2e_2-H_2=-H^2$,
  - $X_1^{[1]}=4e_3+H(1,2)+H(2,1)-H_3$,
  - $X_1^{[2]}=-6e_4-3H(1,1,2)-3H(1,2,1)-2H(1,3)-H(2,1,1)-H(2,2)+H(3,1)-H_4$,
  - $X_1^{[3]}=8e_5+5H(1,1,1,2)+5H(1,1,2,1)+4H(1,1,3)+5H(1,2,1,1)+2H(1,2,2)+4H(1,3,1)+H(1,4)+H(2,1,1,1)+H(2,1,2)+H(2,2,1)+H(2,3)-H(3,1,1)-H(3,2)+H(4,1)-H_5$.
- $X_0=X_0^{[0]}+pX_0^{[1]}+p^2X_0^{[2]}+O(p^3)$, where
  - $X_0^{[0]}=-20e_3-16H(1,2)-4H(2,1)-5H_3$,
  - $X_0^{[1]}=60e_4+44H(1,1,2)+44H(1,2,1)+13H(1,3)+8H(2,1,1)+11H(2,2)+H(3,1)-10H_4$,
  - $X_0^{[2]}=-120e_5-92H(1,1,1,2)-92H(1,1,2,1)-57H(1,1,3)-92H(1,2,1,1)-55H(1,2,2)-57H(1,3,1)-39H(1,4)-12H(2,1,1,1)-15H(2,1,2)-15H(2,2,1)-16H(2,3)+3H(3,1,1)+6H(3,2)+6H(4,1)-15H_5$.

  ($X_0^{[0]}$, $X_1^{[0]}$ and $X_1^{[1]}$ were also derived by hand; the rest by exact linear algebra over $N=1..22$. The brackets are identities between truncated sums, valid at every $N$.)

**(T) Table rows used** (note #7), with $\beta_4'\to\beta_4$ wherever only mod-$p$ information is used:
- mod $p^3$: $e_3\equiv2p^2\beta_4$, $H_3\equiv6p^2\beta_4$;
- mod $p^2$: $e_4\equiv p\beta_4$, $H(1,1,2)\equiv-3p\beta_4$, $H(1,2,1)\equiv\frac92p\beta_4$, $H(2,1,1)\equiv-\frac{11}2p\beta_4$, $H(1,3)\equiv-\frac12p\beta_4$, $H(2,2)\equiv2p\beta_4$, $H(3,1)\equiv\frac92p\beta_4$, $H_4\equiv-4p\beta_4$;
- mod $p$ (weight 5): $H(1,1,1,2)\equiv5\beta_4$, $H(1,1,2,1)\equiv-10\beta_4$, $H(1,2,1,1)\equiv10\beta_4$, $H(2,1,1,1)\equiv-5\beta_4$, $H(1,1,3)\equiv\frac52\beta_4$, $H(1,2,2)\equiv-\frac{15}2\beta_4$, $H(1,3,1)\equiv0$, $H(2,1,2)\equiv0$, $H(2,2,1)\equiv\frac{15}2\beta_4$, $H(3,1,1)\equiv-\frac52\beta_4$, $H(1,4)\equiv5\beta_4$, $H(2,3)\equiv-10\beta_4$, $H(3,2)\equiv10\beta_4$, $H(4,1)\equiv-5\beta_4$, $H_5\equiv0$;
- $e_5\equiv0\pmod p$: Newton's identity, every term containing some $H_m\equiv0$ ($m\le5$);
- $H\equiv0\pmod{p^2}$, $H_2\equiv0\pmod p$ (note #11, A2).

**(I) Exact identities.**
- (A2) $H_2=-\frac{2H}p-\sum_{m\ge3}p^{m-2}H_m$.
- A4(i) with $m=2$ at $n=p-1$: $\sum_r(-1)^{r+1}p^r\sigma_r=\frac{H^2+H_2}2$, where $\sigma_0=H_2$, $\sigma_1=H(2,1)+H_3$, $\sigma_2=H(2,1,1)+H(3,1)$, $\sigma_3=H(2,1,1,1)+H(3,1,1)$ (from $e_r(k)=e_r(k-1)+e_{r-1}(k-1)/k$). Exp #84 checks A4(i).

## Derivation
**B1 ($H(2,1)$ to mod $p^3$).** Insert (A2) into (I), divide by $p$, and drop $H^2/(2p)\equiv0\pmod{p^3}$:
$$H(2,1)\equiv-\frac{3H}{p^2}-\frac52H_3+p\Big(H(2,1,1)+H(3,1)-\tfrac32H_4\Big)-p^2\Big(H(2,1,1,1)+H(3,1,1)+\tfrac32H_5\Big)\pmod{p^3}.$$
With (T): $H(2,1)\equiv-\frac{3H}{p^2}-15p^2\beta_4+p\cdot5p\beta_4+\frac{15}2p^2\beta_4=-\frac{3H}{p^2}-\frac52p^2\beta_4\pmod{p^3}$.

**B2 ($X_0^{[0]}$).** By the exact identity $H(1,2)=HH_2-H_3-H(2,1)$: $X_0^{[0]}=-20e_3-16HH_2+11H_3+12H(2,1)$. Then $HH_2\equiv0\pmod{p^3}$, and with B1 and (T),
$X_0^{[0]}\equiv-40p^2\beta_4+66p^2\beta_4-\frac{36H}{p^2}-30p^2\beta_4=-\frac{36H}{p^2}-4p^2\beta_4\pmod{p^3}$.

**B3 ($X_1$ mod $p^4$).** $X_1^{[0]}=-H^2\equiv0\pmod{p^4}$. $X_1^{[1]}=4e_3+HH_2-2H_3\equiv8p^2\beta_4-12p^2\beta_4=-4p^2\beta_4\pmod{p^3}$.
$X_1^{[2]}\equiv p\beta_4(-6+9-\frac{27}2+1+\frac{11}2-2+\frac92+4)=\frac52p\beta_4\pmod{p^2}$.
$X_1^{[3]}\equiv\beta_4(25-50+10+50-15+0+5-5+0+\frac{15}2-10+\frac52-10-5)=5\beta_4\pmod p$.
Hence $X_1\equiv p^3\beta_4(-4+\frac52+5)=\frac72p^3\beta_4\pmod{p^4}$. (exp #90: valuation of the difference is $\ge 4$ for all $7\le p\le199$.)

**B4 ($X_0$ mod $p^3$).**
- $X_0^{[1]}\equiv p\beta_4(60-132+198-\frac{13}2-44+22+\frac92+40)=142p\beta_4\pmod{p^2}$.
- $X_0^{[2]}\equiv\beta_4(-460+920-\frac{285}2-920+\frac{825}2-195+60-\frac{225}2+160-\frac{15}2+60-30)=-255\beta_4\pmod p$.

Hence $X_0\equiv-\frac{36H}{p^2}+p^2\beta_4(-4+142-255)=-\frac{36H}{p^2}-117p^2\beta_4\pmod{p^3}$. (exp #90: $\ge3$ for all $7\le p\le199$.)

**B5 (conclusion).** $6X_1+pX_0\equiv-\frac{36H}{p}+(21-117)p^3\beta_4=-\frac{36H}p-96p^3\beta_4\pmod{p^4}$. Then (W4) gives
$$36S_p=17H_4-\frac{6X_1+pX_0}{p^2}\equiv-68p\beta_4+\frac{36H}{p^3}+96p\beta_4\pmod{p^2},$$
i.e. $S_p\equiv\frac{H_{p-1}}{p^3}+\frac79p\beta_4\equiv\frac{H_{p-1}}{p^3}-\frac{7}{45}pB_{p-5}\pmod{p^2}$. This is the root. $\blacksquare$ (conditional on W4 and (T))

**Control case.** The same bookkeeping one order lower (drop every $\beta_4$ term) gives exactly note #11's mod-$p$ statement. One order higher, the table rows would be needed at one more power of $p$; these include $\beta_2^2$ and Kummer-level terms that do not cancel (exp #1: the root fails mod $p^3$). The derivation uses each row only at the stated modulus, so it does not prove the false mod-$p^3$ statement.

## What remains for the root along this route
1. **Prove (W4)**: agent-4 (brief #1) is on the certificate. My ansatz attempts (exps #51, #54, #67) failed; see note #11.
2. **Prove the 25 table rows (T)**, or a smaller sufficient set. Many follow from others by quasi-shuffle, reversal and Newton. The independent content at weight 5 mod $p$ is a single constant (all rows are multiples of $\beta_4$), and at weight 4 mod $p^2$ likewise. This is brief #4's job. Note #11's method (binomial identities at $n=p-1$ + quasi-shuffle + reversal) proved the weight-4 rows mod $p$ and should extend.
3. Card plan (for the coordinator): `W4` (finite identity, all $n$) as one card; the MHS rows as cards; then a sketch for the root importing them. (W4) is a pure identity of rationals for each $n$, which suits Lean (induction once a certificate is known).

