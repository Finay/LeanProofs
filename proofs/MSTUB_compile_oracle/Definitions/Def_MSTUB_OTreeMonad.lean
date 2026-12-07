import Definitions.Def_MSTUB_Defs

/-!
Monad structure on comparison trees `DTree m` and oracle trees `OTree m`, with the laws for
`eval`, `cost`/`cmps` and `oracleEdges`. Write algorithms as programs in these monads
(`do` notation) and read off their output and cost with the `simp` lemmas below.
-/

namespace MSTUB

variable {m : ℕ}

/-! ### `DTree` -/

/-- Sequential composition of comparison trees. -/
def DTree.bind {α β : Type} : DTree m α → (α → DTree m β) → DTree m β
  | .leaf a, f => f a
  | .cmp i j lt ge, f => .cmp i j (lt.bind f) (ge.bind f)

instance : Monad (DTree m) where
  pure := DTree.leaf
  bind := DTree.bind

/-- Compare `w i < w j` (one comparison). -/
def DTree.less (i j : Fin m) : DTree m Bool := .cmp i j (.leaf true) (.leaf false)

@[simp] theorem DTree.pure_eq {α : Type} (a : α) : (pure a : DTree m α) = .leaf a := rfl

@[simp] theorem DTree.bind_eq {α β : Type} (T : DTree m α) (f : α → DTree m β) :
    T >>= f = T.bind f := rfl

@[simp] theorem DTree.eval_bind {α β : Type} (w : Fin m → ℝ) (T : DTree m α) (f : α → DTree m β) :
    (T.bind f).eval w = (f (T.eval w)).eval w := by
  induction T with
  | leaf a => rfl
  | cmp i j lt ge ihl ihg =>
    simp only [DTree.bind, DTree.eval]
    split <;> assumption

@[simp] theorem DTree.cost_bind {α β : Type} (w : Fin m → ℝ) (T : DTree m α) (f : α → DTree m β) :
    (T.bind f).cost w = T.cost w + (f (T.eval w)).cost w := by
  induction T with
  | leaf a => simp [DTree.bind, DTree.cost, DTree.eval]
  | cmp i j lt ge ihl ihg =>
    simp only [DTree.bind, DTree.cost, DTree.eval]
    split <;> simp_all <;> omega

@[simp] theorem DTree.eval_leaf {α : Type} (w : Fin m → ℝ) (a : α) : (DTree.leaf a : DTree m α).eval w = a := rfl

@[simp] theorem DTree.cost_leaf {α : Type} (w : Fin m → ℝ) (a : α) : (DTree.leaf a : DTree m α).cost w = 0 := rfl

@[simp] theorem DTree.eval_less (w : Fin m → ℝ) (i j : Fin m) :
    (DTree.less i j).eval w = decide (w i < w j) := by
  simp only [DTree.less, DTree.eval]; split <;> simp_all

@[simp] theorem DTree.cost_less (w : Fin m → ℝ) (i j : Fin m) : (DTree.less i j).cost w = 1 := by
  simp only [DTree.less, DTree.cost]; split <;> rfl

/-! ### `OTree` -/

/-- Sequential composition of oracle trees. -/
def OTree.bind {α β : Type} : OTree m α → (α → OTree m β) → OTree m β
  | .leaf a, f => f a
  | .cmp i j lt ge, f => .cmp i j (lt.bind f) (ge.bind f)
  | .msf n' k ends' idx cont, f => .msf n' k ends' idx (fun S => (cont S).bind f)

instance : Monad (OTree m) where
  pure := OTree.leaf
  bind := OTree.bind

/-- Compare `w i < w j` (one comparison, no oracle edges). -/
def OTree.less (i j : Fin m) : OTree m Bool := .cmp i j (.leaf true) (.leaf false)

/-- One exact-MSF oracle call on the multigraph `ends'` whose edge `j` copies input edge `idx j`
(costs `k` oracle edges, no comparisons). -/
def OTree.callMSF (n' k : ℕ) (ends' : Fin k → Fin n' × Fin n') (idx : Fin k ↪ Fin m) :
    OTree m (Finset (Fin k)) :=
  .msf n' k ends' idx .leaf

/-- A comparison tree seen as an oracle tree that makes no oracle calls. -/
def OTree.ofDTree {α : Type} : DTree m α → OTree m α
  | .leaf a => .leaf a
  | .cmp i j lt ge => .cmp i j (OTree.ofDTree lt) (OTree.ofDTree ge)

@[simp] theorem OTree.pure_eq {α : Type} (a : α) : (pure a : OTree m α) = .leaf a := rfl

@[simp] theorem OTree.bind_eq {α β : Type} (T : OTree m α) (f : α → OTree m β) :
    T >>= f = T.bind f := rfl

@[simp] theorem OTree.eval_leaf {α : Type} (w : Fin m → ℝ) (a : α) : (OTree.leaf a : OTree m α).eval w = a := rfl

@[simp] theorem OTree.cmps_leaf {α : Type} (w : Fin m → ℝ) (a : α) : (OTree.leaf a : OTree m α).cmps w = 0 := rfl

@[simp] theorem OTree.oracleEdges_leaf {α : Type} (w : Fin m → ℝ) (a : α) :
    (OTree.leaf a : OTree m α).oracleEdges w = 0 := rfl

@[simp] theorem OTree.eval_bind {α β : Type} (w : Fin m → ℝ) (T : OTree m α) (f : α → OTree m β) :
    (T.bind f).eval w = (f (T.eval w)).eval w := by
  induction T with
  | leaf a => rfl
  | cmp i j lt ge ihl ihg =>
    simp only [OTree.bind, OTree.eval]
    split <;> assumption
  | msf n' k ends' idx cont ih =>
    simp only [OTree.bind, OTree.eval]
    exact ih _

@[simp] theorem OTree.cmps_bind {α β : Type} (w : Fin m → ℝ) (T : OTree m α) (f : α → OTree m β) :
    (T.bind f).cmps w = T.cmps w + (f (T.eval w)).cmps w := by
  induction T with
  | leaf a => simp [OTree.bind, OTree.cmps, OTree.eval]
  | cmp i j lt ge ihl ihg =>
    simp only [OTree.bind, OTree.cmps, OTree.eval]
    split <;> simp_all <;> omega
  | msf n' k ends' idx cont ih =>
    simp only [OTree.bind, OTree.cmps, OTree.eval]
    exact ih _

@[simp] theorem OTree.oracleEdges_bind {α β : Type} (w : Fin m → ℝ) (T : OTree m α) (f : α → OTree m β) :
    (T.bind f).oracleEdges w = T.oracleEdges w + (f (T.eval w)).oracleEdges w := by
  induction T with
  | leaf a => simp [OTree.bind, OTree.oracleEdges, OTree.eval]
  | cmp i j lt ge ihl ihg =>
    simp only [OTree.bind, OTree.oracleEdges, OTree.eval]
    split <;> simp_all
  | msf n' k ends' idx cont ih =>
    simp only [OTree.bind, OTree.oracleEdges, OTree.eval]
    rw [ih]; omega

@[simp] theorem OTree.eval_less (w : Fin m → ℝ) (i j : Fin m) :
    (OTree.less i j).eval w = decide (w i < w j) := by
  simp only [OTree.less, OTree.eval]; split <;> simp_all

@[simp] theorem OTree.cmps_less (w : Fin m → ℝ) (i j : Fin m) : (OTree.less i j).cmps w = 1 := by
  simp only [OTree.less, OTree.cmps]; split <;> rfl

@[simp] theorem OTree.oracleEdges_less (w : Fin m → ℝ) (i j : Fin m) :
    (OTree.less i j).oracleEdges w = 0 := by
  simp only [OTree.less, OTree.oracleEdges]; split <;> rfl

@[simp] theorem OTree.eval_callMSF (w : Fin m → ℝ) (n' k : ℕ) (ends' : Fin k → Fin n' × Fin n')
    (idx : Fin k ↪ Fin m) : (OTree.callMSF n' k ends' idx).eval w = msfOf ends' (w ∘ idx) := rfl

@[simp] theorem OTree.cmps_callMSF (w : Fin m → ℝ) (n' k : ℕ) (ends' : Fin k → Fin n' × Fin n')
    (idx : Fin k ↪ Fin m) : (OTree.callMSF n' k ends' idx).cmps w = 0 := rfl

@[simp] theorem OTree.oracleEdges_callMSF (w : Fin m → ℝ) (n' k : ℕ) (ends' : Fin k → Fin n' × Fin n')
    (idx : Fin k ↪ Fin m) : (OTree.callMSF n' k ends' idx).oracleEdges w = k := rfl

@[simp] theorem OTree.eval_ofDTree {α : Type} (w : Fin m → ℝ) (T : DTree m α) :
    (OTree.ofDTree T).eval w = T.eval w := by
  induction T with
  | leaf a => rfl
  | cmp i j lt ge ihl ihg =>
    simp only [OTree.ofDTree, OTree.eval, DTree.eval]
    split <;> assumption

@[simp] theorem OTree.cmps_ofDTree {α : Type} (w : Fin m → ℝ) (T : DTree m α) :
    (OTree.ofDTree T).cmps w = T.cost w := by
  induction T with
  | leaf a => rfl
  | cmp i j lt ge ihl ihg =>
    simp only [OTree.ofDTree, OTree.cmps, DTree.cost]
    split <;> simp_all

@[simp] theorem OTree.oracleEdges_ofDTree {α : Type} (w : Fin m → ℝ) (T : DTree m α) :
    (OTree.ofDTree T).oracleEdges w = 0 := by
  induction T with
  | leaf a => rfl
  | cmp i j lt ge ihl ihg =>
    simp only [OTree.ofDTree, OTree.oracleEdges]
    split <;> simp_all

end MSTUB
