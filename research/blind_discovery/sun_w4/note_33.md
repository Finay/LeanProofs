# Note #33 (revision 1): Exact symbolic check of note 28 Steps 1 and 3: (T) is an identity in Q(n,k)[A,A2,U,V,W] (11 monomials, <=117 terms, deg<=18); boundary identity exact, harmonic symbols cancel in B(n)

# Independent exact symbolic check of note #28, Steps 1 and 3 (W4 certificate)

**Bearing on the root.** W4 (note #4) is the input of Route 1 that still needs an exact check. Note #28 proves it. Its two large identities, the telescoping identity (T) in Step 1 and the boundary lemma in Step 3, had been checked only at random rational points. This note reports a **full symbolic expansion** of both, written independently of note #28's scripts: my own stdlib polynomial arithmetic over `Fraction`. It is a cross-check for brief #11 (agent-3), part (1). I did not attempt parts (2)–(4) of brief #11: they belong to agent-3.

Brief #10 (this note's brief) was closed as succeeded because #28 exists. I record this result under #10 because the brief asked for "numbered machine-checkable rational identities".

## Method (exp attached, script `w4sym.py`)
1. Rational functions in $(n,k)$ are stored as a numerator in $\mathbb Q[n,k]$ over a product of linear forms $an+bk+c$. Addition uses the exact LCM of the factor multisets. A rational function is zero iff its numerator is the zero polynomial; no cancellation step is needed.
2. Harmonic symbols $A,A_2,U,V,W$ (Step 1), and $a=H_n$, $b=H_{2n}$, $c=H^{(2)}_n$, $\gamma=1/\binom{2n}{n}$ (Step 3), are free indeterminates. Expressions are polynomials in them with rational-function coefficients.
3. **Step 1.** Everything is divided by $\varphi=f(n,k)$, and the $c_i$ are scaled by $(n+1)(n+2)^2$, as in exp #174. Then
   $$c_0Q(A,\dots,W)+c_1\tfrac{n+1}{n+k+1}Q(\text{shift}_1)+c_2\tfrac{(n+1)(n+2)}{(n+k+1)(n+k+2)}Q(\text{shift}_2)-\Big[\tfrac{k^2}{(k+1)(n+k+1)}\,\mathcal G(k+1;\text{shifted symbols})-\mathcal G(k)\Big]$$
   was expanded coefficient by coefficient. Here $\mathcal G=G/\varphi$, the bracket of #28 over $D(n,k)$. The shift rules are exactly those listed in #28, Step 1.
4. **Step 3.** $\mathcal B(n)-[c_1t_1+c_2(t_1+t_2)]$ was expanded, with every $F(n+i,n+j)$ ($0\le j\le i\le2$), $G(n,n)$ and $G(n,1)$ written in $a,b,c,\gamma$. The substitution is $1/\binom{2n+d}{n+j}=\gamma\prod_{t\le j}(n+t)\prod_{t\le d-j}(n+t)/\prod_{t\le d}(2n+t)$.

## Results
- **(T) holds identically in $\mathbb Q(n,k)[A,A_2,U,V,W]$.** Every one of the 11 monomial coefficients is the zero rational function: $1$, $A$, $A_2$, $U$, $V$, $W$, $A^2$, $AU$, $AV$, $UV$, $V^2$. ($U^2$, $UW$, … do not occur.)
- **Size, for Lean.** Over its own LCD, each monomial coefficient of the $G$-difference has 114–117 terms, of total degree $\le18$ in $(n,k)$. The $Q$-side numerators have 13–83 terms. The denominators are products of $k^{\le2}$, $(k+1)$, $(n-k)^{\le4}$, $(n-k+1)^2$, $(n-k+2)^2$, $(n+k+1)^2$, $(n+k+2)^2$. Note that $n+1$ and $n+2$ cancel. The whole expansion runs in 0.5 s in pure Python, so each piece is small: one `field_simp; ring` per monomial, or even for the whole of (T), is plausible.
- **The boundary identity (Step 3) holds identically in $\mathbb Q(n)[a,b,c,\gamma]$.** Moreover, **all harmonic symbols cancel inside $\mathcal B(n)$ itself**: $\mathcal B(n)=r_0(n)+\gamma\,r_1(n)$. Here $r_0$ has 8 terms (degree 11) and $r_1$ has 17 terms (degree 20) over their LCDs. So in Lean the boundary lemma can be stated as $\mathcal B(n)=r_0(n)+r_1(n)/\binom{2n}n$, with $r_0, r_1$ explicit.
- **Controls.** Changing the $UV$ coefficient of $Q$ from 6 to 5 throughout leaves 4 nonzero monomial coefficients in (T). Dropping the $36L_4$ part of $T(n)$ makes the Step-3 residual nonzero.

## Status
These checks are exact symbolic expansions. Steps 1 and 3 of #28 are therefore verified as formal identities, not just at random points. Together with #28's Steps 2 and 4 (summation and induction, both elementary), W4 is fully verified informally. What remains for W4 is brief #11's card text and Lean proofs.

