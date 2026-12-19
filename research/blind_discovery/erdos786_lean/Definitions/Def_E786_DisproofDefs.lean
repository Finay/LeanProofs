import Definitions.Def_E786_Defs

open Classical

namespace E786

/-- `D(x) = #{n ∈ [1,N] \ A : x ∣ n}`: the number of deleted multiples of `x`. -/
noncomputable def defect (A : Finset ℕ) (N x : ℕ) : ℕ :=
  ((Finset.Icc 1 N \ A).filter (fun n => x ∣ n)).card

/-- `x` is `(1/d)`-good: `D(x) ≤ N/(d x)`, written without division. -/
def Good (d : ℕ) (A : Finset ℕ) (N x : ℕ) : Prop :=
  d * x * defect A N x ≤ N

/-- Common witnesses of `x, y`: `t ∈ [1,N]` with `x t ∈ A` and `y t ∈ A`. -/
noncomputable def witnesses (A : Finset ℕ) (N x y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun t => x * t ∈ A ∧ y * t ∈ A)

/-- An edge: both endpoints positive, `≤ M`, `1/4`-good, ratio `≤ 2`. -/
def Edge (A : Finset ℕ) (N M x y : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ x ≤ M ∧ y ≤ M ∧ x ≤ 2 * y ∧ y ≤ 2 * x ∧ Good 4 A N x ∧ Good 4 A N y

/-- `z` is derivable with length `≤ ℓ`: `z = ∏ x_j / x'_j` in `ℚ` over `≤ ℓ` edges. -/
def Derivable (A : Finset ℕ) (N M z ℓ : ℕ) : Prop :=
  ∃ l : List (ℕ × ℕ), l.length ≤ ℓ ∧ (∀ e ∈ l, Edge A N M e.1 e.2) ∧
    (z : ℚ) = (l.map fun e => (e.1 : ℚ) / e.2).prod

/-- The length-bounded closure `Z*` with length function `κ (⌊log₂ z⌋ + 1)²`. -/
def InZstar (A : Finset ℕ) (N M κ z : ℕ) : Prop :=
  0 < z ∧ z ≤ M ∧ Good 4 A N z ∧ Derivable A N M z (κ * (Nat.log 2 z + 1) ^ 2)

/-- The type-A pair family at `p`: primes `q, r` with
`p^{1/3} < q ≤ p^{1/2}/2` and `p/(2q) < r ≤ 2p/q`. -/
noncomputable def pairFamily (p : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range p ×ˢ Finset.range (2 * p + 1)).filter
    (fun w => w.1.Prime ∧ w.2.Prime ∧ p < w.1 ^ 3 ∧ 4 * w.1 ^ 2 ≤ p ∧
      p < 2 * w.1 * w.2 ∧ w.1 * w.2 ≤ 2 * p)

end E786
