import Mathlib

namespace WOW

open Classical

variable {V : Type*} [Fintype V]

/-- `D` *2-dominates* `G`: every vertex outside `D` has at least two neighbours in `D`. -/
def TwoDominating (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v, v ∉ D → 2 ≤ (D.filter (fun u => G.Adj v u)).card

/-- The 2-domination number `γ₂(G)` (`Finset.univ` is always 2-dominating). -/
noncomputable def gamma2 (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : Finset V, TwoDominating G D ∧ D.card = k}

/-- `D` *totally dominates* `G`: every vertex (in `D` or not) has a neighbour in `D`. -/
def TotalDominating (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v, ∃ u ∈ D, G.Adj v u

/-- The total domination number `γₜ(G)`; by convention `0` when no totally dominating set exists
(that happens only when `G` has an isolated vertex). -/
noncomputable def gammaT (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : Finset V, TotalDominating G D ∧ D.card = k}

/-- The vertices of minimum degree. -/
noncomputable def minDegVerts (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun v => ∀ w, G.degree v ≤ G.degree w)

/-- The vertices of maximum degree. -/
noncomputable def maxDegVerts (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun v => ∀ w, G.degree w ≤ G.degree v)

/-- The number of isolated vertices of the subgraph induced on the minimum-degree vertices. -/
noncomputable def isolatesMinDeg (G : SimpleGraph V) : ℕ :=
  ((minDegVerts G).filter (fun v => ∀ u ∈ minDegVerts G, ¬ G.Adj v u)).card

/-- The number of vertices with exactly one neighbour of maximum degree. -/
noncomputable def oneMaxNbr (G : SimpleGraph V) : ℕ :=
  (Finset.univ.filter (fun v => ((maxDegVerts G).filter (fun u => G.Adj v u)).card = 1)).card

end WOW
