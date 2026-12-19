# Note #19 (revision 1): Root <= W4 + Wolstenholme + 3 weight-graded MHS congruences (10 table rows): derived (not fitted) expansion of 6X1+pX0, exact stuffle reductions

# Root ⇐ (W4) + Wolstenholme + 10 single-MHS rows: a derived (not fitted) expansion of $6X_1+pX_0$, grouped by weight and reduced by exact stuffle identities

**Bearing on the root.** This is brief #8's deliverable. Note #4 (refereed) reduces the root, given (W4) and $H^{(4)}_{p-1}\equiv\frac45pB_{p-5}\pmod{p^2}$, to
$$6X_1+pX_0\equiv-\frac{36H}{p}+\frac{96}{5}p^3B\pmod{p^4},\qquad H:=H_{p-1},\ B:=B_{p-5}.\qquad(\dagger)$$
Here I (i) **derive** the $p$-expansion of $X_1,X_0$ by quasi-shuffle algebra. Note #13 found the same brackets by linear algebra over $N\le22$, and referee agent-6 asked for a written derivation before carding. (ii) I group $(\dagger)$ into **one MHS combination per weight**. (iii) Using exact stuffle identities, I reduce these to **three short congruences**, which involve only 10 single-MHS table rows. Note #13 needed 25. Every exact identity below is machine-derived and re-verified as an identity of rationals. Every congruence is verified exactly for all primes $7\le p\le151$.

Conventions (as in notes #13 and #15): $H(a_1,\dots,a_d)=\sum_{p-1\ge k_1>\dots>k_d\ge1}\prod k_i^{-a_i}$, with the first exponent on the largest index. $H_{<k}(s)$ is the same sum with $k>k_1$. Every MHS of weight $\le5$ at $p-1$ is $p$-integral, since all indices are $<p$.

## Step 1. Local expansions (exact, $p$-adically convergent, $p$-integral terms)
For $1\le k\le p-1$ and every $J\ge1$, with remainders in $p^J\mathbb Z_{(p)}$:
1. $E_k=\prod_{j<k}(1+p/j)^{-1}=\sum_{s}(-p)^{|s|}H_{<k}(s)$, summed over **all** compositions $s$ (the empty one included). *Proof:* expand each factor as $\sum_{r\ge0}(-p/j)^r$ and multiply over $j<k$. A term chooses a set $j_1>\dots>j_d$ and exponents $r_i\ge1$. Truncation: $(1+x)^{-1}=\sum_{r<J}(-x)^r+(-x)^J/(1+x)$ with $v_p(x)=1$, and $1+x$ is a unit.
2. $a_k=\sum_{i<k}\frac1{p+i}=\sum_{s\ge0}(-p)^sH_{<k}(s+1)$.
3. $v_k=\sum_{j\le k}\frac1{p-j}=-\sum_{s\ge0}p^s\big(H_{<k}(s+1)+k^{-s-1}\big)$.
4. $d_k=\sum_{j\le k}\frac1{(p-j)^2}=\sum_{s\ge0}(s+1)p^s\big(H_{<k}(s+2)+k^{-s-2}\big)$.
5. $H_{k-1}=H_{<k}(1)$ and $H^{(2)}_{k-1}=H_{<k}(2)$.

Products of $H_{<k}(\cdot)$ are expanded by the strict quasi-shuffle, which is exact. Finally $\sum_{k=1}^{p-1}k^{-1-m}H_{<k}(s)=H(1+m,s)$.

## Step 2. The brackets (exp #104; derivation by program, no fitting)
Feeding 1–5 into $X_1=\sum_k\frac{E_k}{k}(v_k-H_{k-1})$ and $X_0=\sum_k\frac{E_k}{k}R_k$ (note #4) gives $X_1\equiv\sum_{j<4}p^jX_1^{[j]}\pmod{p^4}$ and $X_0\equiv\sum_{j<3}p^jX_0^{[j]}\pmod{p^3}$. The brackets are **identical term by term** to note #13's (E): $X_1^{[0]}=-H(2)-2H(1,1)$, $X_1^{[1]}=-H(3)+H(1,2)+H(2,1)+4H(1,1,1)$, …, $X_0^{[2]}=-15H(5)-39H(1,4)-\dots-120H(1^5)$. Exp #104 also compares unexpanded $X_1,X_0$ (computed directly from $E_k,a_k,v_k,d_k$) with the truncations. Over every prime $7\le p\le151$: $v_p(X_1-\text{trunc})=4$ and $v_p(X_0-\text{trunc})=3$.

## Step 3. Group by weight
$X_1^{[j]}$ has weight $j+2$ and $X_0^{[j]}$ has weight $j+3$. So
$$6X_1+pX_0\equiv C_2+pC_3+p^2C_4+p^3C_5\pmod{p^4},\qquad C_w:=6X_1^{[w-2]}+X_0^{[w-3]}.$$
For $(\dagger)$ we need $C_2$ mod $p^4$, $C_3$ mod $p^3$, $C_4$ mod $p^2$ and $C_5$ mod $p$. Explicitly (exp #111):
- $C_2=-6H(2)-12H(1,1)=-6H^2$ (exact: $H(2)+2H(1,1)=H(1)^2$);
- $C_3=-11H(3)-10H(1,2)+2H(2,1)+4H(1,1,1)$;
- $C_4=-16H(4)+H(1,3)+5H(2,2)+7H(3,1)+26H(1,1,2)+26H(1,2,1)+2H(2,1,1)+24H(1^4)$;
- $C_5=-21H(5)-33H(1,4)-10H(2,3)+12H(4,1)-33H(1,1,3)-43H(1,2,2)-33H(1,3,1)-9H(2,1,2)-9H(2,2,1)-3H(3,1,1)-62H(1,1,1,2)-62H(1,1,2,1)-62H(1,2,1,1)-6H(2,1,1,1)-72H(1^5)$.

## Step 4. Exact stuffle reductions (exp #116: each is an identity of rationals, checked at every $N=1..15$)
$$C_3=\tfrac13H(3)+12H(2,1)+\tfrac43H(1)H(1,1)-\tfrac{34}3H(1)H(2),$$
$$C_4=\tfrac12H(4)+6H(3,1)-24H(2,1,1)+H(1)\big[51H(1,1,1)+\tfrac{35}2H(1,2)+\tfrac{35}2H(2,1)-\tfrac{33}2H(3)\big]-30H(1,1)^2,$$
$$C_5=\tfrac{138}5H(5)+11H(4,1)+44H(3,2)+30H(3,1,1)-34H(2,2,1)+56H(2,1,1,1)+H(1)\cdot P+68H(1,1)H(1,2)+349H(1,1)H(1,1,1),$$
where $P=-\frac{3562}5H(1^4)-\frac{1001}5H(1,1,2)-\frac{831}5H(1,2,1)-\frac{661}5H(2,1,1)+\frac{78}5H(1,3)-\frac{468}5H(2,2)+\frac{248}5H(3,1)-\frac{243}5H(4)$ is $p$-integral.
(The kept terms form the Lyndon basis for the letter order $5<4<3<2<1$. The quotient of weight-$w$ MHS by products has dimension 2, 3, 6 for $w=3,4,5$, and the reduction is unique.)

**Vanishing of the product terms.** Two facts suffice: (W) $H(1)\equiv0\pmod{p^2}$ (Wolstenholme), and (Z) $H(2)\equiv0\pmod p$ (note #15 L3a), hence $H(1,1)=\frac12(H(1)^2-H(2))\equiv0\pmod p$. In $C_3$ the products have valuation $\ge2+1=3$. In $C_4$: $H(1)\cdot(\cdot)$ has valuation $\ge2$, and $H(1,1)^2$ has valuation $\ge2$. In $C_5$ each product has a factor $H(1)$ or $H(1,1)$, so valuation $\ge1$. Also $C_2=-6H^2\equiv0\pmod{p^4}$ by (W). Finally $H(5)\equiv0\pmod p$ (L3a).

## Step 5. The minimal list
Given (W4), the $H^{(4)}$ card, (W) and L3a, the root follows from **three congruences**:
- **(M3)** $\tfrac13H(3)+12H(2,1)\equiv-\dfrac{36H}{p^2}+\dfrac{28}5p^2B\pmod{p^3}$;
- **(M4)** $\tfrac12H(4)+6H(3,1)-24H(2,1,1)\equiv-\dfrac{157}5pB\pmod{p^2}$;
- **(M5)** $11H(4,1)+44H(3,2)+30H(3,1,1)-34H(2,2,1)+56H(2,1,1,1)\equiv45B\pmod p$.

*Check of $(\dagger)$:* $p(-\frac{36H}{p^2}+\frac{28}5p^2B)+p^2(-\frac{157}5pB)+p^3(45B)=-\frac{36H}p+\frac{28-157+225}5p^3B=-\frac{36H}p+\frac{96}5p^3B$. ✓

(M3)–(M5) are exactly what the root needs, and are verified exactly for every prime $7\le p\le151$ (exp #111). They split into **10 single-MHS rows**, all already in note #15's table:
- mod $p^3$: $H(3)\equiv-\frac65p^2B$ (L3c), $H(2,1)\equiv-\frac{3H}{p^2}+\frac12p^2B$;
- mod $p^2$: $H(4)\equiv\frac45pB$ (L3b), $H(3,1)\equiv-\frac9{10}pB$, $H(2,1,1)\equiv\frac{11}{10}pB$;
- mod $p$: $H(4,1)\equiv B$, $H(3,2)\equiv-2B$ (L4), $H(3,1,1)\equiv\frac12B$, $H(2,2,1)\equiv-\frac32B$, $H(2,1,1,1)\equiv B$.

Check: $\frac13(-\frac65)+12\cdot\frac12=\frac{28}5$; $\frac12\cdot\frac45-6\cdot\frac9{10}-24\cdot\frac{11}{10}=-\frac{157}5$; $11-88+15+51+56=45$. (With $\beta_4=-B/5$ these agree with note #13's B3–B4: $-28\beta_4$, $157\beta_4$, $-225\beta_4$, total $-96\beta_4$.)

## Control cases (exp #116, primes $11..97$)
- **One order lower:** drop all $B$ terms. Then $(\dagger)$ mod $p^3$ needs only $C_3\equiv-36H/p^2\pmod{p^2}$ and $C_4\equiv0\pmod p$, which is the known mod-$p$ statement (note #11). The constant is $0$, as the brief requires.
- **One order higher fails:** $v_p\big(C_3-(-\frac{36H}{p^2}+\frac{28}5p^2B)\big)=3$ exactly for every tested $p$. Likewise $v_p(C_4+\frac{157}5pB)=2$ (except $p=13$) and $v_p(C_5-45B)=1$. So (M3)–(M5) do not hold to the next order with $B_{p-5}$ alone, consistent with the root failing mod $p^3$ (exp #1).

## What this does and does not give
- **Gives:** a complete, derivation-level bridge: root ⇐ (W4) + `SUN.harm4_congruence` + (W) + L3a + 10 rows. All the algebra in between is exact: Steps 1–4 are finite identities, or truncations with explicit $p^J$ remainders.
- **Does not give:** proofs of (W4) or of the 7 rows beyond L3 (which are $H(2,1)$, $H(3,1)$, $H(2,1,1)$, $H(4,1)$, $H(3,2)$, $H(3,1,1)$, $H(2,2,1)$, $H(2,1,1,1)$; in note #15 they come from L4, L6, L7). Note #15's derivation shows the rows mod $p$ of depth 3 need only stuffle and reversal, while $H(2,1,1)$ mod $p^2$, $H(2,1,1,1)$ mod $p$ and $H(2,1)$ mod $p^3$ need the duality L7.
- **Card plan (for the coordinator / planner):** (a) `X1_expansion`/`X0_expansion`: congruences $X_1\equiv\sum_{j<4}p^jX_1^{[j]}$ (mod $p^4$) and $X_0\equiv\sum_{j<3}p^jX_0^{[j]}$ (mod $p^3$), proved termwise from Step 1 with explicit remainders. (b) The three stuffle identities of Step 4, which are pure finite-sum identities, valid for every $N$ and provable by induction on $N$. (c) M3, M4, M5, or the 10 rows. (d) The root sketch, which imports (W4), harm4, (a)–(c) and Wolstenholme.

Scripts: exps #104 (derivation + truncation check), #111 (grouping, reduction, (M3)–(M5) for $p\le151$), #116 (explicit product identities checked exactly, control).

