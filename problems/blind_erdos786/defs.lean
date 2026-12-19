import Mathlib

namespace E786

/-- A finite set `A` of positive integers is *admissible* if products of distinct elements
determine the number of factors: whenever two subsets `S, T ⊆ A` have the same product,
they have the same size. (`S` and `T` may overlap; the empty product is `1`, so `1 ∉ A`.) -/
def Admissible (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, 0 < a) ∧
    ∀ S T : Finset ℕ, S ⊆ A → T ⊆ A → (∏ a ∈ S, a) = (∏ b ∈ T, b) → S.card = T.card

end E786
