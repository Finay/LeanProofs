import Definitions.Def_MSTUB_CertProg

/-!
Named quantities of one run of `MSTUB.certProg` (Definitions.Def_MSTUB_CertProg) on weights `w`,
so the cards about the run can be stated readably. `CertParams I` bundles the program's
parameters. For a round `i`:
* `st w i`: the state before round `i` (after `i` steps);
* `rnd i`: the edges scheduled in round `i`;
* `estOut w i`: the estimated preferences (`true` = find);
* `projX w i`: the edges of round `i` estimated *project*;
* `childI w i`, `childEmb w i`, `childOut w i`: the child instance, its edge embedding into the
  level's edges, and the child call's output `(F', R', pos')`;
* `R2 w i` (`R''`) and `up w i` (`R' \ R''`);
* `mergeSet w i`: the edge set of the round's oracle call, `F ∪ F' ∪ R''`;
* `mid w i`: the state after round `i` and before a possible block end;
* `batchOut w i`: the batch output `(D, P', σ', fail)` at the block end after round `i`.
-/

namespace MSTUB

open Classical

variable {m : ℕ}

/-- The parameters of one level-`d` call (see `certProg`). -/
structure CertParams {m : ℕ} (I : CertInst m) where
  t : ℕ
  ρ : Fin I.k → ℕ
  est : (Fin I.p → Option (Fin I.k)) → Finset (Fin I.k) → Finset (Fin I.k) →
    DTree I.k (Fin I.k → Bool)
  batch : (Fin I.p → Option (Fin I.k)) → Finset (Fin I.k) →
    DTree m (Finset (Fin I.k) × Finset (Fin I.p) × (Fin I.p → Option (Fin I.k)) × Finset (Fin I.k))
  rescan : Finset (Fin I.k) → DTree m (Fin I.k → ℕ)
  child : (I' : CertInst m) → OTree m (Finset (Fin I'.k) × Finset (Fin I'.k) × (Fin I'.k → ℕ))

namespace CertParams

variable {I : CertInst m} (Q : CertParams I) (w : Fin m → ℝ)

/-- The program. -/
noncomputable def prog : OTree m (Finset (Fin I.k) × Finset (Fin I.k) × (Fin I.k → ℕ)) :=
  certProg I Q.t Q.ρ Q.est Q.batch Q.rescan Q.child

/-- The step function of the program. -/
noncomputable def step : ℕ → CertState I → OTree m (CertState I) :=
  certStep I Q.t Q.ρ Q.est Q.batch Q.rescan Q.child

/-- The state before round `i`. -/
noncomputable def st (i : ℕ) : CertState I :=
  OTree.iterSeq Q.step w (CertState.init I) i

/-- The edges scheduled in round `i`. -/
def rnd (i : ℕ) : Finset (Fin I.k) := Finset.univ.filter (fun e => Q.ρ e = i)

/-- The estimated preferences in round `i` (`true` = find). -/
noncomputable def estOut (i : ℕ) : Fin I.k → Bool :=
  (Q.est (Q.st w i).σ (Q.st w i).F (Q.rnd i)).eval (w ∘ I.lab)

/-- The edges of round `i` estimated *project*. -/
noncomputable def projX (i : ℕ) : Finset (Fin I.k) :=
  (Q.rnd i).filter (fun e => Q.estOut w i e = false)

/-- The child instance of round `i`. -/
noncomputable def childI (i : ℕ) : CertInst m :=
  childInst I (Q.st w i).σ (Q.st w i).P (Q.projX w i)

/-- Child edge `j` of round `i` is the level edge `childEmb w i j`. -/
noncomputable def childEmb (i : ℕ) : Fin (Q.childI w i).k ↪ Fin I.k :=
  projEmb I (Q.st w i).σ (Q.st w i).P (Q.projX w i)

/-- The child call's output `(F', R', pos')` in round `i`. -/
noncomputable def childOut (i : ℕ) :
    Finset (Fin (Q.childI w i).k) × Finset (Fin (Q.childI w i).k) × (Fin (Q.childI w i).k → ℕ) :=
  (Q.child (Q.childI w i)).eval w

/-- `R''` of round `i`: rejected child edges whose first invalid spoke is one of this level's. -/
noncomputable def R2 (i : ℕ) : Finset (Fin (Q.childI w i).k) :=
  (Q.childOut w i).2.1.filter
    (fun j => (I.record (Q.childEmb w i j)).length ≤ (Q.childOut w i).2.2 j)

/-- `R' \ R''` of round `i`: rejected child edges passed up. -/
noncomputable def up (i : ℕ) : Finset (Fin (Q.childI w i).k) :=
  (Q.childOut w i).2.1 \ Q.R2 w i

/-- The edge set `F ∪ F' ∪ R''` of round `i`'s oracle call. -/
noncomputable def mergeSet (i : ℕ) : Finset (Fin I.k) :=
  (Q.st w i).F ∪ (Q.childOut w i).1.map (Q.childEmb w i) ∪ (Q.R2 w i).map (Q.childEmb w i)

/-- The state after round `i`, before a possible block end. -/
noncomputable def mid (i : ℕ) : CertState I :=
  (roundStep I Q.ρ Q.est Q.child i (Q.st w i)).eval w

/-- The batch output `(D, P', σ', fail)` at the block end after round `i`. -/
noncomputable def batchOut (i : ℕ) :
    Finset (Fin I.k) × Finset (Fin I.p) × (Fin I.p → Option (Fin I.k)) × Finset (Fin I.k) :=
  (Q.batch (Q.mid w i).σ (Q.mid w i).Bt).eval w

/-! ### Unfolding lemmas (proved; use `rw`, not `simp`, under the dependent child type) -/

theorem prog_eval : Q.prog.eval w =
    ((Q.st w (Q.t ^ 2)).F, (Q.st w (Q.t ^ 2)).R, (Q.st w (Q.t ^ 2)).pos) := by
  simp only [CertParams.prog, certProg, OTree.eval_bind, OTree.eval_iterB, OTree.eval_leaf]; rfl

theorem prog_cmps : Q.prog.cmps w = ∑ i ∈ Finset.range (Q.t ^ 2), (Q.step i (Q.st w i)).cmps w := by
  simp only [CertParams.prog, certProg, OTree.cmps_bind, OTree.cmps_iterB, OTree.cmps_leaf, add_zero]
  rfl

theorem prog_oracleEdges : Q.prog.oracleEdges w =
    ∑ i ∈ Finset.range (Q.t ^ 2), (Q.step i (Q.st w i)).oracleEdges w := by
  simp only [CertParams.prog, certProg, OTree.oracleEdges_bind, OTree.oracleEdges_iterB,
    OTree.oracleEdges_leaf, add_zero]
  rfl

theorem st_zero : Q.st w 0 = CertState.init I := rfl

theorem st_succ (i : ℕ) : Q.st w (i + 1) =
    if (i + 1) % Q.t = 0 then (blockEnd I Q.batch Q.rescan (Q.mid w i)).eval w else Q.mid w i := by
  simp only [CertParams.st, OTree.iterSeq, CertParams.step, certStep, OTree.eval_bind]
  split <;> rfl

theorem step_cmps (i : ℕ) (s : CertState I) : (Q.step i s).cmps w =
    (roundStep I Q.ρ Q.est Q.child i s).cmps w +
      (if (i + 1) % Q.t = 0 then
        (blockEnd I Q.batch Q.rescan ((roundStep I Q.ρ Q.est Q.child i s).eval w)).cmps w else 0) := by
  simp only [CertParams.step, certStep, OTree.cmps_bind]
  split <;> simp

theorem step_oracleEdges (i : ℕ) (s : CertState I) : (Q.step i s).oracleEdges w =
    (roundStep I Q.ρ Q.est Q.child i s).oracleEdges w +
      (if (i + 1) % Q.t = 0 then
        (blockEnd I Q.batch Q.rescan ((roundStep I Q.ρ Q.est Q.child i s).eval w)).oracleEdges w
        else 0) := by
  simp only [CertParams.step, certStep, OTree.oracleEdges_bind]
  split <;> simp

theorem mergeMSF_cmps (M : Finset (Fin I.k)) : (mergeMSF I M).cmps w = 0 := by
  simp [mergeMSF]

theorem mergeMSF_oracleEdges (M : Finset (Fin I.k)) : (mergeMSF I M).oracleEdges w = M.card := by
  simp [mergeMSF]

theorem mid_F (i : ℕ) : (Q.mid w i).F = (mergeMSF I (Q.mergeSet w i)).eval w := by
  unfold CertParams.mid roundStep
  rw [OTree.eval_bind, OTree.eval_ofDTree, DTree.eval_relabel]
  simp only [OTree.eval_bind, OTree.eval_leaf, CertParams.mergeSet, CertParams.R2, CertParams.childOut,
    CertParams.childEmb, CertParams.childI, CertParams.projX, CertParams.estOut, CertParams.rnd]
  congr

theorem mid_R (i : ℕ) : (Q.mid w i).R = (Q.st w i).R ∪ (Q.up w i).map (Q.childEmb w i) := by
  unfold CertParams.mid roundStep
  rw [OTree.eval_bind, OTree.eval_ofDTree, DTree.eval_relabel]
  simp only [OTree.eval_bind, OTree.eval_leaf, CertParams.up, CertParams.R2, CertParams.childOut,
    CertParams.childEmb, CertParams.childI, CertParams.projX, CertParams.estOut, CertParams.rnd]
  congr

theorem mid_σ (i : ℕ) : (Q.mid w i).σ = (Q.st w i).σ := by
  unfold CertParams.mid roundStep
  rw [OTree.eval_bind, OTree.eval_ofDTree, DTree.eval_relabel]
  simp only [OTree.eval_bind, OTree.eval_leaf]

theorem mid_P (i : ℕ) : (Q.mid w i).P = (Q.st w i).P := by
  unfold CertParams.mid roundStep
  rw [OTree.eval_bind, OTree.eval_ofDTree, DTree.eval_relabel]
  simp only [OTree.eval_bind, OTree.eval_leaf]

theorem mid_Bt (i : ℕ) : (Q.mid w i).Bt =
    (Q.st w i).Bt ∪ (Q.rnd i \ projSet I (Q.st w i).σ (Q.st w i).P (Q.projX w i)) := by
  unfold CertParams.mid roundStep
  rw [OTree.eval_bind, OTree.eval_ofDTree, DTree.eval_relabel]
  simp only [OTree.eval_bind, OTree.eval_leaf, CertParams.projX, CertParams.estOut, CertParams.rnd]
  congr

theorem round_cmps (i : ℕ) : (roundStep I Q.ρ Q.est Q.child i (Q.st w i)).cmps w =
    (Q.est (Q.st w i).σ (Q.st w i).F (Q.rnd i)).cost (w ∘ I.lab) + (Q.child (Q.childI w i)).cmps w := by
  unfold roundStep
  rw [OTree.cmps_bind, OTree.eval_ofDTree, DTree.eval_relabel, OTree.cmps_ofDTree, DTree.cost_relabel]
  simp only [OTree.cmps_bind, OTree.eval_bind, OTree.cmps_leaf, mergeMSF, OTree.cmps_callMSF,
    OTree.eval_callMSF, add_zero]
  rfl

end CertParams

end MSTUB
