import Mathlib

namespace WOW

open Classical

variable {V : Type*} [Fintype V]

/-- `D` *2-dominates* `G`: every vertex outside `D` has at least two neighbours in `D`. -/
def TwoDominating (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v, v ∉ D → 2 ≤ (D.filter (fun u => G.Adj v u)).card

/-- The 2-domination number `γ₂(G)`: the least size of a 2-dominating set
(`Finset.univ` is always 2-dominating, so the set of sizes is nonempty). -/
noncomputable def gamma2 (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : Finset V, TwoDominating G D ∧ D.card = k}

/-- The number of triangles of `G` containing the vertex `v`. -/
noncomputable def trianglesAt (G : SimpleGraph V) (v : V) : ℕ :=
  ((G.neighborFinset v).powersetCard 2 |>.filter
    (fun e => ∃ a ∈ e, ∃ b ∈ e, a ≠ b ∧ G.Adj a b)).card

/-- `T(G)`: the set of numbers `k` such that some vertex lies in exactly `k` triangles. -/
noncomputable def triangleCounts (G : SimpleGraph V) : Finset ℕ :=
  Finset.univ.image (trianglesAt G)

end WOW
