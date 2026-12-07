import Definitions.Def_MSTUB_OTreeMonad

/-!
Running a tree written for a sub-multigraph (edges `Fin k`, each a copy of an input edge via
`idx : Fin k ↪ Fin m`) inside a tree over all `m` input edges. Output and all costs are unchanged.
-/

namespace MSTUB

/-- Relabel the edges of a comparison tree along `idx`. -/
def DTree.relabel {k m : ℕ} {α : Type} (idx : Fin k ↪ Fin m) : DTree k α → DTree m α
  | .leaf a => .leaf a
  | .cmp i j lt ge => .cmp (idx i) (idx j) (lt.relabel idx) (ge.relabel idx)

/-- Relabel the edges of an oracle tree along `idx`; oracle calls compose their embeddings. -/
def OTree.relabel {k m : ℕ} {α : Type} (idx : Fin k ↪ Fin m) : OTree k α → OTree m α
  | .leaf a => .leaf a
  | .cmp i j lt ge => .cmp (idx i) (idx j) (lt.relabel idx) (ge.relabel idx)
  | .msf n' k' ends' idx' cont => .msf n' k' ends' (idx'.trans idx) (fun S => (cont S).relabel idx)

variable {k m : ℕ}

@[simp] theorem DTree.eval_relabel {α : Type} (idx : Fin k ↪ Fin m) (w : Fin m → ℝ) (T : DTree k α) :
    (T.relabel idx).eval w = T.eval (w ∘ idx) := by
  induction T with
  | leaf a => rfl
  | cmp i j lt ge ihl ihg =>
    simp only [DTree.relabel, DTree.eval, Function.comp]
    split <;> assumption

@[simp] theorem DTree.cost_relabel {α : Type} (idx : Fin k ↪ Fin m) (w : Fin m → ℝ) (T : DTree k α) :
    (T.relabel idx).cost w = T.cost (w ∘ idx) := by
  induction T with
  | leaf a => rfl
  | cmp i j lt ge ihl ihg =>
    simp only [DTree.relabel, DTree.cost, Function.comp]
    split <;> simp_all

@[simp] theorem OTree.eval_relabel {α : Type} (idx : Fin k ↪ Fin m) (w : Fin m → ℝ) (T : OTree k α) :
    (T.relabel idx).eval w = T.eval (w ∘ idx) := by
  induction T with
  | leaf a => rfl
  | cmp i j lt ge ihl ihg =>
    simp only [OTree.relabel, OTree.eval, Function.comp]
    split <;> assumption
  | msf n' k' ends' idx' cont ih =>
    simp only [OTree.relabel, OTree.eval]
    exact ih _

@[simp] theorem OTree.cmps_relabel {α : Type} (idx : Fin k ↪ Fin m) (w : Fin m → ℝ) (T : OTree k α) :
    (T.relabel idx).cmps w = T.cmps (w ∘ idx) := by
  induction T with
  | leaf a => rfl
  | cmp i j lt ge ihl ihg =>
    simp only [OTree.relabel, OTree.cmps, Function.comp]
    split <;> simp_all
  | msf n' k' ends' idx' cont ih =>
    simp only [OTree.relabel, OTree.cmps]
    exact ih _

@[simp] theorem OTree.oracleEdges_relabel {α : Type} (idx : Fin k ↪ Fin m) (w : Fin m → ℝ) (T : OTree k α) :
    (T.relabel idx).oracleEdges w = T.oracleEdges (w ∘ idx) := by
  induction T with
  | leaf a => rfl
  | cmp i j lt ge ihl ihg =>
    simp only [OTree.relabel, OTree.oracleEdges, Function.comp]
    split <;> simp_all
  | msf n' k' ends' idx' cont ih =>
    simp only [OTree.relabel, OTree.oracleEdges]
    rw [ih]; rfl

end MSTUB
