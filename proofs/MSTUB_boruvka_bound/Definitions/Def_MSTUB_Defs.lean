import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Nat.Log

/-!
Definitions for the deterministic comparison complexity of minimum spanning forests
(Khanna–Putterman–Song, arXiv 2611.31187).

A multigraph on vertices `Fin n` with `m` edges is `ends : Fin m → Fin n × Fin n`; edge `e`
joins `(ends e).1` and `(ends e).2` (loops and parallel edges allowed). Edge weights are
`w : Fin m → ℝ`; algorithms may only compare weights.
-/

namespace MSTUB

open Classical

variable {n m : ℕ}

/-- `u` and `v` are joined by an edge of `S`. -/
def Adj (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) (u v : Fin n) : Prop :=
  ∃ e ∈ S, ends e = (u, v) ∨ ends e = (v, u)

/-- `u` and `v` are connected using only edges of `S`. -/
def Conn (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (Adj ends S)

/-- `S` is a forest: no loops, and every edge of `S` is a bridge of `S`
(removing it disconnects its endpoints), i.e. `S` has no cycle. -/
def IsForest (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) : Prop :=
  ∀ e ∈ S, (ends e).1 ≠ (ends e).2 ∧ ¬ Conn ends (S.erase e) (ends e).1 (ends e).2

/-- `S` is a spanning forest of the whole multigraph: a forest whose components are those
of the graph (the endpoints of every edge are connected in `S`). -/
def IsSpanningForest (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) : Prop :=
  IsForest ends S ∧ ∀ e : Fin m, Conn ends S (ends e).1 (ends e).2

/-- `S` is a minimum spanning forest for the weights `w`. -/
def IsMSF (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ) (S : Finset (Fin m)) : Prop :=
  IsSpanningForest ends S ∧
    ∀ S' : Finset (Fin m), IsSpanningForest ends S' → ∑ e ∈ S, w e ≤ ∑ e ∈ S', w e

/-- Edge `e` is supported by the forest `F`: its endpoints are connected by edges of `F` of
weight at most `w e` (paper, §1.2). Supported edges outside `F` are not in the MSF. -/
def Supported (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ) (F : Finset (Fin m)) (e : Fin m) : Prop :=
  Conn ends (F.filter (fun f => w f ≤ w e)) (ends e).1 (ends e).2

/-- The edges not supported by `F`, written `U(F)` in the paper. -/
noncomputable def unsupported (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ) (F : Finset (Fin m)) :
    Finset (Fin m) :=
  Finset.univ.filter (fun e => ¬ Supported ends w F e)

/-- Edge `e` lies on the path in the forest `F` between `u` and `v`. -/
def OnPath (ends : Fin m → Fin n × Fin n) (F : Finset (Fin m)) (u v : Fin n) (e : Fin m) : Prop :=
  e ∈ F ∧ Conn ends F u v ∧ ¬ Conn ends (F.erase e) u v

/-- Comparison decision trees over `m` edge weights with outputs in `α`. At `cmp i j lt ge`
the algorithm compares `w i` with `w j` and continues in `lt` if `w i < w j`, else in `ge`. -/
inductive DTree (m : ℕ) (α : Type) where
  | leaf : α → DTree m α
  | cmp : Fin m → Fin m → DTree m α → DTree m α → DTree m α

/-- The output of the tree on weights `w`. -/
noncomputable def DTree.eval {α : Type} (w : Fin m → ℝ) : DTree m α → α
  | .leaf a => a
  | .cmp i j lt ge => if w i < w j then lt.eval w else ge.eval w

/-- The number of comparisons the tree makes on weights `w` (the length of the path taken).
The comparison complexity of a problem is the least possible worst case of this over all
inputs with distinct weights. -/
noncomputable def DTree.cost {α : Type} (w : Fin m → ℝ) : DTree m α → ℕ
  | .leaf _ => 0
  | .cmp i j lt ge => (if w i < w j then lt.cost w else ge.cost w) + 1

/-- Some MSF of the multigraph `ends'` under weights `w'`, if one exists (for distinct
weights it exists and is unique); `∅` otherwise. Used as the oracle's answer. -/
noncomputable def msfOf {n' k : ℕ} (ends' : Fin k → Fin n' × Fin n') (w' : Fin k → ℝ) : Finset (Fin k) :=
  if h : ∃ S, IsMSF ends' w' S then Classical.choose h else ∅

/-- Comparison trees that may also call an exact-MSF oracle, as in the paper's Lemma 3.1.
`msf n' k ends' idx cont` asks for the MSF of the multigraph `ends' : Fin k → Fin n' × Fin n'`
whose edge `j` is a copy of input edge `idx j` (same weight), and continues with `cont` applied
to the answer. `idx` is an embedding: distinct copied edges come from distinct input edges, so
distinct input weights stay distinct and the oracle's answer is the unique MSF. -/
inductive OTree (m : ℕ) (α : Type) where
  | leaf : α → OTree m α
  | cmp : Fin m → Fin m → OTree m α → OTree m α → OTree m α
  | msf : (n' k : ℕ) → (Fin k → Fin n' × Fin n') → (Fin k ↪ Fin m) →
      (Finset (Fin k) → OTree m α) → OTree m α

/-- The output of an oracle tree on weights `w`. -/
noncomputable def OTree.eval {α : Type} (w : Fin m → ℝ) : OTree m α → α
  | .leaf a => a
  | .cmp i j lt ge => if w i < w j then lt.eval w else ge.eval w
  | .msf _ _ ends' idx cont => (cont (msfOf ends' (w ∘ idx))).eval w

/-- Comparisons made on weights `w` (oracle calls are not counted here). -/
noncomputable def OTree.cmps {α : Type} (w : Fin m → ℝ) : OTree m α → ℕ
  | .leaf _ => 0
  | .cmp i j lt ge => (if w i < w j then lt.cmps w else ge.cmps w) + 1
  | .msf _ _ ends' idx cont => (cont (msfOf ends' (w ∘ idx))).cmps w

/-- Total number of edges in the oracle calls made on weights `w` (the `Σ |Eᵢ|` of Lemma 3.1). -/
noncomputable def OTree.oracleEdges {α : Type} (w : Fin m → ℝ) : OTree m α → ℕ
  | .leaf _ => 0
  | .cmp i j lt ge => if w i < w j then lt.oracleEdges w else ge.oracleEdges w
  | .msf _ k ends' idx cont => k + (cont (msfOf ends' (w ∘ idx))).oracleEdges w

end MSTUB
