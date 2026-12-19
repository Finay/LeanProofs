# Note #15 (revision 4): Root-ready MHS table: all MHS of weight w<=5 mod p^(6-w) = c1 H_{p-1}/p^(w-1) + c2 p^(5-w) B_{p-5}, with proof

# Root-ready MHS table: every MHS of weight $w\le5$ mod $p^{6-w}$ in terms of $H_{p-1}$ and $B_{p-5}$, with proof sketch

**Bearing on the root.** The root keeps $H:=H_{p-1}$ unexpanded and has a single Bernoulli term $pB_{p-5}$ mod $p^2$. Note #4 (refereed) reduces the root to a congruence mod $p^4$ among plain MHS needing **weight 2 mod $p^4$, weight 3 mod $p^3$, weight 4 mod $p^2$, weight 5 mod $p$**. Note #2 needs $H^{(4)}_{p-1}$ mod $p^2$. This note gives every strict and non-strict MHS in that range as
$$c_1\,\frac{H}{p^{\,w-1}}\;+\;c_2\,p^{5-w}B_{p-5}\qquad(\text{mod }p^{6-w}),$$
with $c_1=0$ for $w\ge4$. No $B_{p-3}$, no Kummer-level terms ($B_{2p-4}$, …) and no $B_{p-3}^2$ survive at this precision once $H$ is kept, which is exactly the root's shape. The proof uses **only** these: power sums mod $p$; the depth-2 Faulhaber lemma L4, which is the only place a Bernoulli number enters; stuffle algebra; the reversal $k\mapsto p-k$; Newton's identities; and the binomial (Hoffman–Euler) duality identity. **No Kummer congruence is needed** (revision r4): $H(4)\equiv\frac45pB_{p-5}$ (mod $p^2$) is derived from duality at $s=(4)$.

Conventions: $p\ge 11$ prime (the steps need $p>w+5$ at most; every table entry is checked exactly at $p=7,11,13,17,19,23$ in exp #98, so $p=7$ is covered by direct computation). $H(a_1,\dots,a_d)=\sum_{p-1\ge k_1>\dots>k_d\ge1}\prod k_i^{-a_i}$ (first exponent on the **largest** index); $S(\cdot)$ is the same with $\ge$; $B:=B_{p-5}$; $H:=H(1)=H_{p-1}$.

## The table (numerically: exp #86, fit on $11\le p<50$, checked on every prime $50<p<120$; exp #57/#60/#66 in Bernoulli-atom form)
| $w$ | sum: value | modulus |
|---|---|---|
| 2 | $H(2)\equiv S(2)\equiv -\frac{2H}{p}+\frac25p^3B$; $H(1,1)\equiv\frac Hp-\frac15p^3B$; $S(1,1)\equiv-\frac Hp+\frac15p^3B$ | $p^4$ |
| 3 | $H(3)\equiv -\frac65p^2B$; $H(1,1,1)\equiv S(1,1,1)\equiv-\frac25p^2B$; $H(1,2)\equiv\frac{3H}{p^2}+\frac7{10}p^2B$; $H(2,1)\equiv-\frac{3H}{p^2}+\frac12p^2B$; $S(1,2)\equiv\frac{3H}{p^2}-\frac12p^2B$; $S(2,1)\equiv-\frac{3H}{p^2}-\frac7{10}p^2B$ | $p^3$ |
| 4 | (coefficient of $pB$) $H(4){:}\frac45$, $H(3,1){:}-\frac9{10}$, $H(2,2){:}-\frac25$, $H(1,3){:}\frac1{10}$, $H(2,1,1){:}\frac{11}{10}$, $H(1,2,1){:}-\frac9{10}$, $H(1,1,2){:}\frac35$, $H(1,1,1,1){:}-\frac15$; $S(4){:}\frac45$, $S(3,1){:}-\frac1{10}$, $S(2,2){:}\frac25$, $S(1,3){:}\frac9{10}$, $S(2,1,1){:}\frac35$, $S(1,2,1){:}-\frac9{10}$, $S(1,1,2){:}\frac{11}{10}$, $S(1,1,1,1){:}\frac15$ | $p^2$ |
| 5 | (coefficient of $B$) $H(5){:}0$; $H(4,1){:}1$, $H(3,2){:}-2$, $H(2,3){:}2$, $H(1,4){:}-1$; $H(3,1,1){:}\frac12$, $H(2,2,1){:}-\frac32$, $H(2,1,2){:}0$, $H(1,3,1){:}0$, $H(1,2,2){:}\frac32$, $H(1,1,3){:}-\frac12$; $H(2,1,1,1){:}1$, $H(1,2,1,1){:}-2$, $H(1,1,2,1){:}2$, $H(1,1,1,2){:}-1$; $H(1^5){:}0$. Non-strict: $S=H$ for depth 1, 2, 4, 5; depth 3: $S(3,1,1){:}-\frac12$, $S(2,2,1){:}\frac32$, $S(1,2,2){:}-\frac32$, $S(1,1,3){:}\frac12$, $S(2,1,2)=S(1,3,1)=0$ | $p$ |

(Non-strict entries follow from strict ones by $S(s)=\sum_{t\preceq s}H(t)$ over coarsenings $t$ of $s$.)

## Ingredients
**L3a (power sums).** For $1\le m\le p-2$: $H(m)\equiv0\pmod p$. *Proof.* $H(m)\equiv\sum_kk^{p-1-m}$, and multiplying the index set by a primitive root $g$ shows $(g^{p-1-m}-1)\sum_k k^{p-1-m}\equiv0$ with $g^{p-1-m}\not\equiv1$. ∎
Consequences of L3a and reversal (L6 below): $H\equiv0\pmod{p^2}$ (Wolstenholme: $2H=-pH(2)-p^2H(3)-\dots$), $H(m)\equiv0\pmod{p^2}$ for odd $m\le p-4$ (from $2H(m)=-\sum_{r\ge1}\binom{m+r-1}{r}p^rH(m+r)$), and in particular $H(5)\equiv0$ mod $p^2$.

**L3' (depth 1 at the next order; Kummer-free).** For even $m$ with $m+3\le p-2$:
$$H(m)\equiv\frac{m}{m+1}\,p\,B_{p-1-m}\pmod{p^2}.\qquad\text{In particular }H(4)\equiv\tfrac45pB\ (\mathrm{mod}\ p^2).$$
*Proof.* L7 below with $s=(m)$, $s^*=(\{1\}^m)$, to first order at $n=p-1$: $S(\{1\}^m)\equiv-H(m)+p\sum_kH_kk^{-m}=-H(m)+pS(m,1)\pmod{p^2}$. Newton: $S(\{1\}^m)=h_m(1,\tfrac12,\dots,\tfrac1{p-1})$ is $\frac1m p_m$ plus a $\mathbb Z_{(p)}$-combination (denominators divide $m!$) of products of $\ge2$ power sums $p_i=H(i)$, $i<m$. Each such product is $\equiv0\pmod{p^2}$, because every $H(i)$, $i<m$, is $\equiv0\pmod p$ (L3a). So $h_m\equiv H(m)/m$, and $(1+\frac1m)H(m)\equiv pS(m,1)=p(H(m,1)+H(m+1))\equiv pH(m,1)\pmod{p^2}$. By L4, $H(m,1)\equiv\frac{1}{m+1}\binom{m+1}{m}B_{p-1-m}=B_{p-1-m}\pmod p$. ∎
**$H(3)$ mod $p^3$.** Reversal: $2H(3)=-\sum_{r\ge1}\binom{r+2}{2}p^rH(3+r)$, so $H(3)\equiv-\frac32pH(4)-3p^2H(5)\equiv-\frac32p\cdot\frac45pB=-\frac65p^2B\pmod{p^3}$. ∎
(Exp #120 checks the steps of L3' for $m=2,4,6$ and the $H(3)$ relation, for all primes $7\le p\le109$. For comparison, the classical Faulhaber+Kummer route gives the same values. It is not used here.)

**L4 (depth 2 mod $p$).** For $a,b\ge1$, $a+b\le p-3$: $H(a,b)\equiv\frac{(-1)^a}{a+b}\binom{a+b}{a}B_{p-a-b}\pmod p$ (so $\equiv 0$ if $a+b$ even).
*Proof.* $H(a,b)\equiv\sum_kk^{\alpha}\sum_{j<k}j^{\beta}$ with $\alpha=p-1-a$, $\beta=p-1-b$. Faulhaber polynomial: $\sum_{j<k}j^\beta=\frac1{\beta+1}\sum_{i=0}^{\beta}\binom{\beta+1}iB_ik^{\beta+1-i}$, coefficients $p$-integral since $\beta+1=p-b$ and $i\le p-2$. (This uses the weak form of von Staudt–Clausen: $B_i\in\mathbb Z_{(p)}$ for $i<p-1$. It is the only arithmetic input about Bernoulli numbers in the whole note.) $\sum_{k=1}^{p-1}k^e\equiv-[\,(p-1)\mid e\,]\pmod p$ for $e\ge1$. The exponent $e=\alpha+\beta+1-i\in[\alpha+1,\alpha+\beta+1]$ is a multiple of $p-1$ only for $i=p-a-b$. So $H(a,b)\equiv-\frac1{p-b}\binom{p-b}{a}B_{p-a-b}\equiv\frac1b(-1)^a\binom{a+b-1}{a}B_{p-a-b}$, using $\binom{p-b}a\equiv\binom{-b}{a}=(-1)^a\binom{a+b-1}a$. Finally $\frac1b\binom{a+b-1}a=\frac1{a+b}\binom{a+b}a$. ∎

**L5 (stuffle; exact).** $H(a)H(s)=\sum(\text{insert }a\text{ in each slot of }s)+\sum(\text{add }a\text{ to each entry of }s)$; the same for $S$ with a minus sign on the merged terms.

**L6 (reversal).** Put $k_i\mapsto p-k_i$ and expand $(p-k)^{-a}=(-k)^{-a}\sum_{r\ge0}\binom{a+r-1}{r}(p/k)^r$ (truncate with exact remainder). Then $H(a_1..a_d)\equiv(-1)^wH(a_d..a_1)\pmod p$, and
$$H(a,b)\equiv(-1)^{a+b}\big[H(b,a)+a\,p\,H(b,a{+}1)+b\,p\,H(b{+}1,a)\big]\pmod{p^2};\quad 2H=-\sum_{r\ge1}p^rH(r+1)\ \text{exactly}.$$
(The last one: $\frac1k+\frac1{p-k}=-\sum_{r\ge1}p^r k^{-r-1}$, summed over $k$.)

**L7 (binomial duality; exact for all $n$).** Let $t(s;k)=k^{-a_1}S(a_2,\dots,a_d;k)$. Then $\sum_{k=1}^n(-1)^{k-1}\binom nk\,t(s;k)=S(s^*;n)$, where $s^*$ is the composition whose set of partial sums is the complement (in $\{1,\dots,w-1\}$) of that of $s$. (E.g. $(1)^*=(1)$, $(2,2)^*=(1,2,1)$, $(4,1)^*=(1,1,1,2)$.)
*Proof.* For functions $f$ on $\mathbb Z_{\ge1}$ define $T f(n)=\sum_{k=1}^n(-1)^{k-1}\binom nkf(k)$, $Df(k)=f(k)/k$, $Pf(n)=\sum_{k=1}^nf(k)$, and let $\mathbf 1$ be the constant function $1$.
 (A) $T D=P D T$. Hockey stick: $\binom nk=\sum_{m=k}^n\binom{m-1}{k-1}=\sum_{m=k}^n\frac km\binom mk$, so $\frac1k\binom nk=\sum_{m=k}^n\frac1m\binom mk$. Hence $T[Df](n)=\sum_{m\le n}\frac1m Tf(m)$.
 (B) $T P D=D T$. For $j\ge1$, $\sum_{k=j}^n(-1)^{k-1}\binom nk=(-1)^{j-1}\binom{n-1}{j-1}=(-1)^{j-1}\frac jn\binom nj$. So $T[Pg](n)=\frac1nT[k\,g(k)](n)$; take $g=Df$.
 (C) $T\mathbf 1=\mathbf 1$, since $1-(1-1)^n=1$.
 With $s=(a_1,\dots,a_d)$: $S(s;\cdot)=PD^{a_1}PD^{a_2}\cdots PD^{a_d}\mathbf 1$ and $t(s;\cdot)=D^{a_1}PD^{a_2}\cdots PD^{a_d}\mathbf 1$. Push $T$ to the right, using (A) on each $D$ of the first block and (B) on each "$PD$" that opens a later block. This gives
 $$T\,t(s;\cdot)=(PD)^{a_1}\,D(PD)^{a_2-1}\,D(PD)^{a_3-1}\cdots D(PD)^{a_d-1}\,\mathbf 1 .$$
 The right side starts with $P$ and ends with $D$, so it is $S(s^*;\cdot)$, where $s^*$ lists the lengths of the maximal $D$-runs. E.g. $(2,2)\mapsto PDPD\,D\,PD=PD\,PD^2\,PD\Rightarrow(1,2,1)$; $(4,1)\mapsto(PD)^4D\Rightarrow(1,1,1,2)$; $(1)\mapsto PD\Rightarrow(1)$. ∎ This is the complement rule. It is also checked exactly for all $s$ of weight $\le5$, $n\le9$ (exp #80, #91).
**At $n=p-1$:** $(-1)^{k-1}\binom{p-1}k=-\prod_{j\le k}(1-p/j)=-\sum_r(-p)^re_r(k)$, where $e_r(k)=H(\{1\}^r;k)$ is inclusive of $k$. Mod $p$: $S(s^*)\equiv-S(s)$. Mod $p^2$: $S(s^*)\equiv-S(s)+p\sum_kH_k\,t(s;k)$.

## Derivation (each step uses only earlier rows)
1. **Weight 5 mod $p$.** Depth 1: L3a. Depth 2: L4 gives $H(4,1)\equiv B$, $H(3,2)\equiv-2B$, $H(2,3)\equiv2B$, $H(1,4)\equiv-B$. Depth 3: L6 gives $H(1,3,1)\equiv H(2,1,2)\equiv0$, $H(3,1,1)\equiv-H(1,1,3)$, $H(2,2,1)\equiv-H(1,2,2)$. L5 with $H(1)\equiv0$: $H(1)H(1,3)$ gives $2H(1,1,3)+H(1,3,1)+H(2,3)+H(1,4)\equiv0$, so $H(1,1,3)\equiv-\frac B2$. $H(2)H(1,2)$ gives $H(2,1,2)+2H(1,2,2)+H(3,2)+H(1,4)\equiv0$, so $H(1,2,2)\equiv\frac32B$. Depth 4 ($u_1..u_4=H(1,1,1,2),H(1,1,2,1),H(1,2,1,1),H(2,1,1,1)$): L6 gives $u_4\equiv-u_1$, $u_3\equiv-u_2$. L7 mod $p$ with $(4,1)^*=(1,1,1,2)$: $S(1,1,1,2)\equiv-S(4,1)=-(H(4,1)+H(5))\equiv-B$, and $S(1,1,1,2)=u_1+[H(2,1,2)+H(1,2,2)+H(1,1,3)+H(3,2)+H(2,3)+H(1,4)+H(5)]\equiv u_1+0$, so $u_1\equiv-B$. L5: $H(1)H(1,1,2)$ gives $3u_1+u_2+H(2,1,2)+H(1,2,2)+H(1,1,3)\equiv0$, so $u_2\equiv2B$. Depth 5: $H(1^5)=e_5$ is a polynomial in the $H(i)$, $i\le5$, with denominators dividing $5!$, all $\equiv0$.
2. **Weight 4 mod $p^2$.** $H(4)\equiv\frac45pB$: L3' (uses only L4 and L7). $H(2,2)=\frac12(H(2)^2-H(4))\equiv-\frac25pB$. L5: $H(1,3)+H(3,1)=HH(3)-H(4)\equiv-\frac45pB$. L6 at $(a,b)=(1,3)$: $H(1,3)\equiv H(3,1)+p[H(3,2)+3H(4,1)]=H(3,1)+pB$. So $H(3,1)\equiv-\frac9{10}pB$ and $H(1,3)\equiv\frac1{10}pB$. Depth 3 ($x,y,z=H(1,1,2),H(1,2,1),H(2,1,1)$): L5 with $H(1)\equiv0$ mod $p^2$: $2x+y\equiv-H(2,2)-H(1,3)=\frac3{10}pB$ and $y+2z\equiv-H(3,1)-H(2,2)=\frac{13}{10}pB$. **These two (and all other stuffle/reversal relations) leave one degree of freedom.** L7 mod $p^2$ with $(2,2)^*=(1,2,1)$: $S(1,2,1)\equiv-S(2,2)+pC$, $C=\sum_kk^{-2}H_kH^{(2)}_k=S(2,1,2)+S(2,2,1)-S(2,3)\equiv0+\frac32B-2B=-\frac B2$. With $S(2,2)=H(2,2)+H(4)\equiv\frac25pB$ this gives $S(1,2,1)\equiv-\frac9{10}pB$. Since $S(1,2,1)=y+H(3,1)+H(1,3)+H(4)=y+0$, we get $y\equiv-\frac9{10}pB$, $x\equiv\frac35pB$, $z\equiv\frac{11}{10}pB$. Depth 4: $e_4=\frac1{24}(H^4-6H^2H(2)+3H(2)^2+8HH(3)-6H(4))\equiv-\frac14H(4)=-\frac15pB$.
3. **Weight 2 mod $p^4$.** L6 (last formula): $H(2)=-\frac{2H}p-pH(3)-p^2H(4)-p^3H(5)-\dots\equiv-\frac{2H}p+\frac65p^3B-\frac45p^3B=-\frac{2H}{p}+\frac25p^3B$. $H(1,1)=\frac12(H^2-H(2))\equiv-\frac12H(2)$ (as $H^2\equiv0$ mod $p^4$).
4. **Weight 3 mod $p^3$.** $H(3)\equiv-\frac65p^2B$: reversal and L3' (paragraph after L3'). $H(1,1,1)=\frac16(H^3-3HH(2)+2H(3))\equiv\frac13H(3)=-\frac25p^2B$. L7 with $s=(1)=s^*$, expanded to $p^4$: $H=-\sum_{r\ge0}(-p)^rA_r$ with $A_r=H(\{1\}^{r+1})+H(2,\{1\}^{r-1})$, i.e.
 $2H\equiv pA_1-p^2A_2+p^3A_3-p^4A_4\pmod{p^5}$. Here $pA_1=\frac p2(H^2+H(2))\equiv-H+\frac15p^4B$, $p^3A_3=p^3(e_4+z)\equiv\frac9{10}p^4B$, $p^4A_4=p^4(e_5+u_4)\equiv p^4B$. Hence $p^2A_2\equiv-3H+\frac1{10}p^4B$, so $H(2,1)=A_2-H(1,1,1)\equiv-\frac{3H}{p^2}+\frac12p^2B\pmod{p^3}$. L5: $H(1,2)=HH(2)-H(3)-H(2,1)\equiv\frac{3H}{p^2}+\frac7{10}p^2B$.

All values agree with exp #86 and with the Bernoulli-atom table of note #7 (for example, $H(1)\equiv p^2(3\beta_2-3\beta'_2+\beta''_2)+p^4\beta_4$ mod $p^5$, so $3H/p^2$ carries all of the $B_{p-3}$-type content of $H(1,2)$).

## Control cases
- **Modulus one higher fails.** For example, $H(4)$ mod $p^3$ needs $\beta'_4$ (note #7: $H(4)\equiv p(-8\beta_4+4\beta'_4)$), which is not a rational multiple of $p B_{p-5}$ mod $p^3$. Exp #86's basis $\{H/p^{w-1},p^{5-w}B\}$ is fitted only at modulus $p^{6-w}$. The argument genuinely uses $p^{6-w}$. L3' and step 2 use L7 only to first order in $p$, with all weight-5 inputs only mod $p$. Going one order higher would need weight-5 rows mod $p^2$, which contain $\beta'_4$ and $p\beta_2^2$ (note #7).
- **$n\ne p-1$.** L3a fails for $n=p-2$, where $\sum_{k\le p-2}k^{-m}\equiv-(-1)^{m}\not\equiv0$. L4 also uses $n=p-1$ (full period of $k^e$).
- **Stuffle+reversal alone are insufficient** in weight 4 depth 3 (rank 2 for 3 unknowns, checked by hand above) and in weight 3 depth 2 at mod $p^3$. The duality L7 is the extra analytic input. An argument that claimed these values from stuffle/reversal alone would prove too much.

## What is and is not proved here
- Every row of the table, with complete proofs from: L3a (power sums mod $p$), L4 (depth-2 Faulhaber mod $p$, using $B_i\in\mathbb Z_{(p)}$ for $i<p-1$), L5 (stuffle), L6 (reversal), L7 (duality, proved above), and Newton's identities. **No Kummer congruence and no Faulhaber tail estimates** (r4; r1–r3 used them for $H(3),H(4)$).
- **Coverage of note #13.** Note #13 reduces the root to (W4) plus 25 table rows (T). Each of those rows is a row here: $e_3,H_3$ mod $p^3$; all eight weight-4 rows mod $p^2$; all fifteen weight-5 rows mod $p$; $e_5\equiv0$. Note #13's step B1 (its A4(i)) is our L7 with $s=(2)$, used in the same way. So **root ⇐ (W4)**, given notes #13 and #15.
- Card plan suggestion: (i) L4 for $(a,b)$ of weight 5 (four statements; the only Bernoulli input); (ii) L7 as an identity of rationals for every $n$ (instances $s=(1),(2),(4),(2,2),(4,1)$ suffice); (iii) the rows themselves, each a short algebraic consequence. Riskiest single step: L4, because it needs Faulhaber's formula in polynomial form plus the weak von Staudt fact.
- Not covered: weight 6 mod $p$ (note #7 has it numerically, as multiples of $\beta_2^2\equiv(H/p^2)^2$), half-range sums, or any $\beta'$-level entries.

