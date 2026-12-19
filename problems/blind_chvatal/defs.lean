import Mathlib

namespace CHV

/-- A family of subsets of `Fin n` is a *downset* (hereditary family) if it is closed under
taking subsets. -/
def IsDownset {n : ℕ} (D : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ D, ∀ B : Finset (Fin n), B ⊆ A → B ∈ D

/-- A family is *intersecting* if every two of its members (not necessarily distinct) meet. -/
def Intersecting {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty

/-- The *star* of `D` at `i`: the members of `D` containing `i`. It is intersecting. -/
def star {n : ℕ} (D : Finset (Finset (Fin n))) (i : Fin n) : Finset (Finset (Fin n)) :=
  D.filter (fun A => i ∈ A)

end CHV
