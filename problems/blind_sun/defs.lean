import Mathlib

namespace SUN

/-- `a ≡ b (mod p^n)` for rationals, `p` prime: either `a = b`, or the `p`-adic valuation of
`a - b` is at least `n`. (Both sides may have `p` in the denominator; the congruence says
their difference does.) -/
def QCong (p n : ℕ) (a b : ℚ) : Prop := a = b ∨ (n : ℤ) ≤ padicValRat p (a - b)

/-- The harmonic number `H_n^{(m)} = ∑_{j=1}^{n} 1/j^m`. -/
def harm (m n : ℕ) : ℚ := ∑ j ∈ Finset.Icc 1 n, (1 : ℚ) / (j : ℚ) ^ m

end SUN
