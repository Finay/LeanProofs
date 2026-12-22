import Mathlib

namespace BJ

open Classical

/-- `G` is *`k`-connected*: it has more than `k` vertices, and deleting any set of fewer than `k`
vertices leaves a connected graph. -/
def KConnected {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  k < n ∧ ∀ S : Finset (Fin n), S.card < k → (G.induce ((↑S : Set (Fin n))ᶜ)).Connected

/-- The number of edges of `G`. -/
noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := G.edgeFinset.card

end BJ
