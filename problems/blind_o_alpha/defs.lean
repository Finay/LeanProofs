import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Nat.Log
import Mathlib.Computability.Ackermann

/-!
Definitions for the deterministic comparison complexity of minimum spanning forests.

A multigraph on vertices `Fin n` with `m` edges is `ends : Fin m → Fin n × Fin n`; edge `e`
joins `(ends e).1` and `(ends e).2` (loops and parallel edges allowed). Edge weights are
`w : Fin m → ℝ`; algorithms may only compare weights.
-/

namespace MSTB

open Classical

variable {n m : ℕ}

/-- `u` and `v` are joined by an edge of `S`. -/
def Adj (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) (u v : Fin n) : Prop :=
  ∃ e ∈ S, ends e = (u, v) ∨ ends e = (v, u)

/-- `u` and `v` are connected using only edges of `S`. -/
def Conn (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (Adj ends S)

/-- `S` is a forest: no loops, and every edge of `S` is a bridge of `S`. -/
def IsForest (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) : Prop :=
  ∀ e ∈ S, (ends e).1 ≠ (ends e).2 ∧ ¬ Conn ends (S.erase e) (ends e).1 (ends e).2

/-- `S` is a spanning forest: a forest with the same components as the graph. -/
def IsSpanningForest (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) : Prop :=
  IsForest ends S ∧ ∀ e : Fin m, Conn ends S (ends e).1 (ends e).2

/-- `S` is a minimum spanning forest for the weights `w`. -/
def IsMSF (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ) (S : Finset (Fin m)) : Prop :=
  IsSpanningForest ends S ∧
    ∀ S' : Finset (Fin m), IsSpanningForest ends S' → ∑ e ∈ S, w e ≤ ∑ e ∈ S', w e

/-- Comparison decision trees: at `cmp i j lt ge` compare `w i` with `w j` and continue in
`lt` if `w i < w j`, else in `ge`. -/
inductive DTree (m : ℕ) (α : Type) where
  | leaf : α → DTree m α
  | cmp : Fin m → Fin m → DTree m α → DTree m α → DTree m α

noncomputable def DTree.eval {α : Type} (w : Fin m → ℝ) : DTree m α → α
  | .leaf a => a
  | .cmp i j lt ge => if w i < w j then lt.eval w else ge.eval w

/-- Comparisons made on weights `w` (the length of the path taken). -/
noncomputable def DTree.cost {α : Type} (w : Fin m → ℝ) : DTree m α → ℕ
  | .leaf _ => 0
  | .cmp i j lt ge => (if w i < w j then lt.cost w else ge.cost w) + 1

/-- Inverse Ackermann function, in the form used for MST bounds:
`α(m, n) = min { i : log₂ n < A(i, ⌊m/n⌋ + 1) }`, with `A` Mathlib's Ackermann function `ack`.
(Variants in the literature differ by an additive constant, which `o(m·α)` statements absorb.) -/
noncomputable def alpha (m n : ℕ) : ℕ :=
  Nat.find (⟨Nat.log 2 n, lt_ack_left _ _⟩ : ∃ i, Nat.log 2 n < ack i (m / n + 1))

end MSTB
