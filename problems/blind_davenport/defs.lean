import Mathlib

namespace DAV

/-- The finite abelian group `C_{n 0} ⊕ ⋯ ⊕ C_{n (r-1)}`, where `C_k` is `ZMod k`. -/
abbrev Grp {r : ℕ} (n : Fin r → ℕ) : Type := (i : Fin r) → ZMod (n i)

/-- A sequence over `G` (a multiset: order is irrelevant and repetition is allowed) is
*zero-sum free* if no nonempty subsequence sums to `0`. -/
def ZeroSumFree {G : Type*} [AddCommMonoid G] (S : Multiset G) : Prop :=
  ∀ T : Multiset G, T ≤ S → T ≠ 0 → T.sum ≠ 0

/-- `D*(C_{n 0} ⊕ ⋯ ⊕ C_{n (r-1)}) = 1 + ∑ (n i - 1)`. -/
def dstar {r : ℕ} (n : Fin r → ℕ) : ℕ := 1 + ∑ i, (n i - 1)

/-- The Davenport constant: one more than the largest length of a zero-sum free sequence,
i.e. the least `ℓ` such that every sequence of length `ℓ` has a nonempty zero-sum subsequence
(for a finite group). -/
noncomputable def davenport (G : Type*) [AddCommMonoid G] : ℕ :=
  sSup {k | ∃ S : Multiset G, ZeroSumFree S ∧ Multiset.card S = k} + 1

end DAV
