import Mathlib

/-! q-series notation for Tang's q-supercongruence, in the field `ℚ(q)` of rational functions. -/

namespace TQ

open Polynomial

noncomputable section

/-- The variable `q`. -/
abbrev q : RatFunc ℚ := RatFunc.X

/-- The q-shifted factorial with base `b`: `(a; b)_n = ∏_{k<n} (1 − a b^k)`. -/
def poch (a b : RatFunc ℚ) (n : ℕ) : RatFunc ℚ := ∏ k ∈ Finset.range n, (1 - a * b ^ k)

/-- The q-integer `[n] = 1 + q + ⋯ + q^(n−1)` as a polynomial. -/
def qintPoly (n : ℕ) : ℚ[X] := ∑ k ∈ Finset.range n, X ^ k

/-- The q-integer `[n]` in `ℚ(q)`. -/
def qint (n : ℕ) : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) (qintPoly n)

/-- Congruence of rational functions modulo a polynomial `M`: `R − S = A/B` with `M ∣ A` and the
denominator `B` coprime to `M`. -/
def Cong (M : ℚ[X]) (R S : RatFunc ℚ) : Prop :=
  ∃ A B : ℚ[X], IsCoprime B M ∧ M ∣ A ∧ B ≠ 0 ∧
    R - S = algebraMap ℚ[X] (RatFunc ℚ) A / algebraMap ℚ[X] (RatFunc ℚ) B

/-- The left side: `∑_{n=s}^{(m−1)/4} [8n+1] (q;q⁴)_{n−s}(q;q⁴)_{n+s}(q;q⁴)_n² /
((q⁴;q⁴)_{n−s}(q⁴;q⁴)_{n+s}(q⁴;q⁴)_n²) · q^{2n}`. -/
def lhs (m s : ℕ) : RatFunc ℚ :=
  ∑ n ∈ Finset.Icc s ((m - 1) / 4),
    qint (8 * n + 1) * poch q (q ^ 4) (n - s) * poch q (q ^ 4) (n + s) * poch q (q ^ 4) n ^ 2 /
      (poch (q ^ 4) (q ^ 4) (n - s) * poch (q ^ 4) (q ^ 4) (n + s) * poch (q ^ 4) (q ^ 4) n ^ 2) *
      q ^ (2 * n)

/-- The right side: `[m+4s] (q;q⁴)_s² (q;q⁴)_{g+s} (q²;q⁴)_{g−s} /
((q⁴;q⁴)_s² (q⁴;q⁴)_{g+s} (q;q⁴)_{g−s}) · q^{3s−g}`, with `g = (m−1)/4`. -/
def rhs (m s : ℕ) : RatFunc ℚ :=
  qint (m + 4 * s) * poch q (q ^ 4) s ^ 2 * poch q (q ^ 4) ((m - 1) / 4 + s) *
      poch (q ^ 2) (q ^ 4) ((m - 1) / 4 - s) /
    (poch (q ^ 4) (q ^ 4) s ^ 2 * poch (q ^ 4) (q ^ 4) ((m - 1) / 4 + s) *
      poch q (q ^ 4) ((m - 1) / 4 - s)) *
    q ^ ((3 * s : ℤ) - ((m - 1) / 4 : ℕ))

end

end TQ
