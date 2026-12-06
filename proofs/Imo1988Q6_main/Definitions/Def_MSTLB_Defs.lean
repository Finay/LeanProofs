import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Definitions for the lower bound on nondeterministic (certificate) complexity of
minimum spanning trees in the comparison model.

Weights live on `Sym2 V` (unordered vertex pairs); only their values on the
edges of `G` matter. A spanning tree of `G` is a subgraph `T ≤ G` on the same
vertex set that is a tree.
-/

namespace MSTLB

open Classical

variable {V : Type} [Fintype V]

/-- Total weight of the edges of `T`. -/
noncomputable def weight (w : Sym2 V → ℝ) (T : SimpleGraph V) : ℝ :=
  ∑ e ∈ (Finset.univ.filter (fun e : Sym2 V => e ∈ T.edgeSet)), w e

/-- `T` is a minimum spanning tree of `G` for the weights `w`. -/
def IsMST (G : SimpleGraph V) (w : Sym2 V → ℝ) (T : SimpleGraph V) : Prop :=
  T ≤ G ∧ T.IsTree ∧
    ∀ T' : SimpleGraph V, T' ≤ G → T'.IsTree → weight w T ≤ weight w T'

/-- The weights `w'` give the same outcome as `w` on every comparison in `C`.
A comparison is an ordered pair of edges `(e, f)`; its outcome is whether `e`
is lighter than `f`. -/
def Consistent (C : Finset (Sym2 V × Sym2 V)) (w w' : Sym2 V → ℝ) : Prop :=
  ∀ p ∈ C, (w p.1 < w p.2 ↔ w' p.1 < w' p.2)

/-- `C` certifies the MST of `(G, w)`: for every weighting `w'` with distinct
edge weights that agrees with `w` on all comparisons in `C`, every MST for `w`
is also an MST for `w'`. This is what an accepting run of a nondeterministic
comparison algorithm establishes: the comparisons it made (with their outcomes)
pin down the answer. -/
def Certifies (G : SimpleGraph V) (C : Finset (Sym2 V × Sym2 V)) (w : Sym2 V → ℝ) : Prop :=
  ∀ w' : Sym2 V → ℝ, Set.InjOn w' G.edgeSet → Consistent C w w' →
    ∀ T : SimpleGraph V, IsMST G w T → IsMST G w' T

/-- Number of edges of `G` that are not bridges, i.e. that lie on a cycle.
Bridges belong to every spanning tree, so no algorithm needs to inspect them. -/
noncomputable def nonBridgeCount (G : SimpleGraph V) : ℕ :=
  (Finset.univ.filter (fun e : Sym2 V => e ∈ G.edgeSet ∧ ¬ G.IsBridge e)).card

end MSTLB
