import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Definitions.Def_MSTUB_CertP
import Definitions.Def_MSTUB_Pref
import Definitions.Def_MSTUB_Relabel

/-!
One level of the certificate procedure as an explicit oracle-tree program
(Khanna–Putterman–Song, arXiv 2611.31187, Algorithm 1, §3.1–§3.2), for `MSTUB.cert_level`.

The program is parameterised by everything that comes from an existential elsewhere:
* `ρ : Fin I.k → ℕ`: the round of each edge (the fixed schedule `ρ*`, from `good_schedule`);
* `est σ F A`: a comparison tree on the level's edges estimating preferences on `A`
  (from `estimate_prefs`), run through `I.lab`;
* `batch σ Bt`: the block-end batch tree giving `(D, P', σ', fail)` (from `batch_step`);
* `rescan fail`: a comparison tree giving the first-invalid-spoke positions of `fail`;
* `child I'`: the recursive call on a child instance (from the induction hypothesis).

State between rounds: `(F, R, pos, P, σ, Bt)`. `Bt` is the current block's batch.

**Round `i`** (edges `A = ρ⁻¹(i)`):
1. estimate preferences `a` on `A`;
2. `X` = estimated *project* edges. The projectable ones (both portals exist and lie in `P`)
   form the child instance `childInst` on `Fin |P|`: ends `(π u, π v)`, the same root label, and
   record `record e ++ [σu, σv]`. Every other edge of `A` joins the batch `Bt`;
3. run the child, getting `(F', R', pos')`; `R'' = {j ∈ R' : |record e| ≤ pos' j}` (first
   invalid spoke is one of this level's two); `R' \ R''` goes to `R` with its position;
4. `F ← MSF(F ∪ F' ∪ R'')` (one oracle call, `mergeMSF`).

**Block end** (after round `i` with `(i+1) % t = 0`): `(D, P', σ', fail) ← batch σ Bt`,
`pos ← rescan fail` on `fail`, `F ← MSF(F ∪ D)`, `R ← R ∪ fail`, `P ← P ∪ P'`, `σ ← σ'`,
`Bt ← ∅`.

`certProg` runs `t²` rounds from the empty state and returns `(F, R, pos)`.
`OTree.iterB` / `OTree.iterSeq` with `eval_iterB`, `cmps_iterB`, `oracleEdges_iterB` turn the
run into the sequence of states and sums of per-round costs.
-/

namespace MSTUB

open Classical

/-! ### Iterating a step function -/

/-- Run `step 0, step 1, …, step (n-1)` from `s0` (unfolded from the back). -/
def OTree.iterB {m : ℕ} {S : Type} (step : ℕ → S → OTree m S) (s0 : S) : ℕ → OTree m S
  | 0 => .leaf s0
  | n + 1 => (OTree.iterB step s0 n).bind (step n)

/-- The state after `n` steps on weights `w`. -/
noncomputable def OTree.iterSeq {m : ℕ} {S : Type} (step : ℕ → S → OTree m S) (w : Fin m → ℝ)
    (s0 : S) : ℕ → S
  | 0 => s0
  | n + 1 => (step n (OTree.iterSeq step w s0 n)).eval w

theorem OTree.eval_iterB {m : ℕ} {S : Type} (step : ℕ → S → OTree m S) (s0 : S)
    (w : Fin m → ℝ) (n : ℕ) :
    (OTree.iterB step s0 n).eval w = OTree.iterSeq step w s0 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [OTree.iterB, OTree.iterSeq, OTree.eval_bind, ih]

theorem OTree.cmps_iterB {m : ℕ} {S : Type} (step : ℕ → S → OTree m S) (s0 : S)
    (w : Fin m → ℝ) (n : ℕ) :
    (OTree.iterB step s0 n).cmps w =
      ∑ i ∈ Finset.range n, (step i (OTree.iterSeq step w s0 i)).cmps w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [OTree.iterB, OTree.cmps_bind, OTree.eval_iterB, ih, Finset.sum_range_succ]

theorem OTree.oracleEdges_iterB {m : ℕ} {S : Type} (step : ℕ → S → OTree m S) (s0 : S)
    (w : Fin m → ℝ) (n : ℕ) :
    (OTree.iterB step s0 n).oracleEdges w =
      ∑ i ∈ Finset.range n, (step i (OTree.iterSeq step w s0 i)).oracleEdges w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [OTree.iterB, OTree.oracleEdges_bind, OTree.eval_iterB, ih, Finset.sum_range_succ]

/-! ### The state and the pieces of a round -/

/-- The state of a level-`d` call between rounds. -/
structure CertState {m : ℕ} (I : CertInst m) where
  /-- the current forest -/
  F : Finset (Fin I.k)
  /-- the rejected edges so far -/
  R : Finset (Fin I.k)
  /-- first-invalid-spoke positions of the rejected edges -/
  pos : Fin I.k → ℕ
  /-- the portals -/
  P : Finset (Fin I.p)
  /-- the spokes -/
  σ : Fin I.p → Option (Fin I.k)
  /-- the current block's batch -/
  Bt : Finset (Fin I.k)

/-- The empty state. -/
def CertState.init {m : ℕ} (I : CertInst m) : CertState I :=
  ⟨∅, ∅, fun _ => 0, ∅, fun _ => none, ∅⟩

variable {m : ℕ}

/-- Edge `e` can be projected: both endpoints have a portal, and both portals lie in `P`. -/
def Projectable (I : CertInst m) (σ : Fin I.p → Option (Fin I.k)) (P : Finset (Fin I.p))
    (e : Fin I.k) : Prop :=
  (∃ x ∈ P, portal I.ends σ (I.ends e).1 = some x) ∧
  (∃ y ∈ P, portal I.ends σ (I.ends e).2 = some y)

/-- The index in `P` of a portal known to lie in `P`. -/
noncomputable def portalIdx {p : ℕ} (P : Finset (Fin p)) (o : Option (Fin p))
    (h : ∃ x ∈ P, o = some x) : Fin P.card :=
  P.equivFin ⟨h.choose, h.choose_spec.1⟩

/-- The projectable edges of `X`. -/
noncomputable def projSet (I : CertInst m) (σ : Fin I.p → Option (Fin I.k))
    (P : Finset (Fin I.p)) (X : Finset (Fin I.k)) : Finset (Fin I.k) :=
  X.filter (Projectable I σ P)

/-- Child edge `j` is the level edge `projEmb j`. -/
noncomputable def projEmb (I : CertInst m) (σ : Fin I.p → Option (Fin I.k))
    (P : Finset (Fin I.p)) (X : Finset (Fin I.k)) : Fin (projSet I σ P X).card ↪ Fin I.k :=
  (projSet I σ P X).equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

/-- The child instance of the projectable edges of `X`: vertices are the portals `P`, edge `e`
becomes `(π u, π v)`, and its record gets the two spokes `σ u`, `σ v` appended (as root edges). -/
noncomputable def childInst (I : CertInst m) (σ : Fin I.p → Option (Fin I.k))
    (P : Finset (Fin I.p)) (X : Finset (Fin I.k)) : CertInst m where
  p := P.card
  k := (projSet I σ P X).card
  ends := fun j =>
    have h := (Finset.mem_filter.1 ((projSet I σ P X).equivFin.symm j).2).2
    (portalIdx P _ h.1, portalIdx P _ h.2)
  lab := (projEmb I σ P X).trans I.lab
  record := fun j =>
    I.record (projEmb I σ P X j) ++
      ((σ (I.ends (projEmb I σ P X j)).1).toList ++
        (σ (I.ends (projEmb I σ P X j)).2).toList).map I.lab

/-- `MSF(M)` by one oracle call on the sub-multigraph `M` (vertices `Fin I.p`). -/
noncomputable def mergeMSF (I : CertInst m) (M : Finset (Fin I.k)) :
    OTree m (Finset (Fin I.k)) :=
  (OTree.callMSF I.p M.card (fun j => I.ends (M.equivFin.symm j).1)
      ((M.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)).trans I.lab)).bind
    fun S => .leaf (S.map (M.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)))

/-- Round `i` of a level-`d` call (estimate, project, recurse, merge). -/
noncomputable def roundStep (I : CertInst m) (ρ : Fin I.k → ℕ)
    (est : (Fin I.p → Option (Fin I.k)) → Finset (Fin I.k) → Finset (Fin I.k) →
      DTree I.k (Fin I.k → Bool))
    (child : (I' : CertInst m) → OTree m (Finset (Fin I'.k) × Finset (Fin I'.k) × (Fin I'.k → ℕ)))
    (i : ℕ) (s : CertState I) : OTree m (CertState I) :=
  let A := Finset.univ.filter (fun e => ρ e = i)
  (OTree.ofDTree ((est s.σ s.F A).relabel I.lab)).bind fun a =>
  let X := A.filter (fun e => a e = false)
  let emb := projEmb I s.σ s.P X
  (child (childInst I s.σ s.P X)).bind fun out =>
  let R2 := out.2.1.filter (fun j => (I.record (emb j)).length ≤ out.2.2 j)
  let up := out.2.1 \ R2
  (mergeMSF I (s.F ∪ out.1.map emb ∪ R2.map emb)).bind fun Fn =>
  .leaf { F := Fn
          R := s.R ∪ up.map emb
          pos := fun e => if h : ∃ j ∈ up, emb j = e then out.2.2 h.choose else s.pos e
          P := s.P
          σ := s.σ
          Bt := s.Bt ∪ (A \ projSet I s.σ s.P X) }

/-- The end of a block: batch processing (Lemma 3.2), positions of the failures, merge. -/
noncomputable def blockEnd (I : CertInst m)
    (batch : (Fin I.p → Option (Fin I.k)) → Finset (Fin I.k) →
      DTree m (Finset (Fin I.k) × Finset (Fin I.p) × (Fin I.p → Option (Fin I.k)) × Finset (Fin I.k)))
    (rescan : Finset (Fin I.k) → DTree m (Fin I.k → ℕ)) (s : CertState I) :
    OTree m (CertState I) :=
  (OTree.ofDTree (batch s.σ s.Bt)).bind fun b =>
  (OTree.ofDTree (rescan b.2.2.2)).bind fun ps =>
  (mergeMSF I (s.F ∪ b.1)).bind fun Fn =>
  .leaf { F := Fn
          R := s.R ∪ b.2.2.2
          pos := fun e => if e ∈ b.2.2.2 then ps e else s.pos e
          P := s.P ∪ b.2.1
          σ := b.2.2.1
          Bt := ∅ }

/-- Round `i` followed, at the last round of a block, by the block end. -/
noncomputable def certStep (I : CertInst m) (t : ℕ) (ρ : Fin I.k → ℕ)
    (est : (Fin I.p → Option (Fin I.k)) → Finset (Fin I.k) → Finset (Fin I.k) →
      DTree I.k (Fin I.k → Bool))
    (batch : (Fin I.p → Option (Fin I.k)) → Finset (Fin I.k) →
      DTree m (Finset (Fin I.k) × Finset (Fin I.p) × (Fin I.p → Option (Fin I.k)) × Finset (Fin I.k)))
    (rescan : Finset (Fin I.k) → DTree m (Fin I.k → ℕ))
    (child : (I' : CertInst m) → OTree m (Finset (Fin I'.k) × Finset (Fin I'.k) × (Fin I'.k → ℕ)))
    (i : ℕ) (s : CertState I) : OTree m (CertState I) :=
  (roundStep I ρ est child i s).bind fun s1 =>
    if (i + 1) % t = 0 then blockEnd I batch rescan s1 else .leaf s1

/-- One level-`d` call: `t²` rounds from the empty state; output `(F, R, pos)`. -/
noncomputable def certProg (I : CertInst m) (t : ℕ) (ρ : Fin I.k → ℕ)
    (est : (Fin I.p → Option (Fin I.k)) → Finset (Fin I.k) → Finset (Fin I.k) →
      DTree I.k (Fin I.k → Bool))
    (batch : (Fin I.p → Option (Fin I.k)) → Finset (Fin I.k) →
      DTree m (Finset (Fin I.k) × Finset (Fin I.p) × (Fin I.p → Option (Fin I.k)) × Finset (Fin I.k)))
    (rescan : Finset (Fin I.k) → DTree m (Fin I.k → ℕ))
    (child : (I' : CertInst m) → OTree m (Finset (Fin I'.k) × Finset (Fin I'.k) × (Fin I'.k → ℕ))) :
    OTree m (Finset (Fin I.k) × Finset (Fin I.k) × (Fin I.k → ℕ)) :=
  (OTree.iterB (certStep I t ρ est batch rescan child) (CertState.init I) (t ^ 2)).bind
    fun s => .leaf (s.F, s.R, s.pos)

end MSTUB
