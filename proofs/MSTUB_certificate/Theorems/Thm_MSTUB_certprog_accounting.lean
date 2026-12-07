import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.Def_MSTUB_CertRun
import Definitions.Def_MSTUB_Rounds
import CG.Util
import Solutions.S_MSTUB_certprog_accounting
open Classical

theorem MSTUB.certprog_accounting {m : ℕ} (A : ℝ) (B g : ℕ → ℝ) (d r : ℕ)
    (I : MSTUB.CertInst m) (Q : MSTUB.CertParams I)
    (ht : 0 < Q.t) (hr : 2 * Q.t < r) (hk : 0 < I.k) (hd : 1 ≤ d)
    (hρ : ∀ e, Q.ρ e < Q.t ^ 2)
    (hrec : ∀ e, (I.record e).length ≤ 2 * (d - 1))
    (hbatch : ∀ (σ : Fin I.p → Option (Fin I.k)) (Bt : Finset (Fin I.k)) (w : Fin m → ℝ),
      Function.Injective w →
      let D := (Q.batch σ Bt).eval w |>.1
      let P' := (Q.batch σ Bt).eval w |>.2.1
      let σ' := (Q.batch σ Bt).eval w |>.2.2.1
      let fail := (Q.batch σ Bt).eval w |>.2.2.2
      D ⊆ Bt ∧ (∀ e ∈ D, I.Adm w e) ∧ D.card ≤ r ^ 2 * I.p ∧ P'.card * r ≤ 2 * I.p ∧
      fail ⊆ Bt ∧ (∀ e ∈ fail, ¬ I.Adm w e) ∧
      (∀ v s, σ' v = some s → σ v = some s ∨
        (s ∈ D ∧ ((I.ends s).1 = v ∨ (I.ends s).2 = v) ∧ MSTUB.other I.ends v s ∈ P')) ∧
      (∀ v s, σ v = some s → ∃ s', σ' v = some s' ∧ w (I.lab s') ≤ w (I.lab s)))
    (hrescan : ∀ (S : Finset (Fin I.k)) (w : Fin m → ℝ), Function.Injective w →
      (∀ e ∈ S, ¬ I.Adm w e) → ∀ e ∈ S, (Q.rescan S).eval w e = I.badPos w e)
    (hchild : ∀ I' : MSTUB.CertInst m, I'.p < I.p → (∀ e, (I'.record e).length ≤ 2 * d) →
      MSTUB.CertSpecP A B g (d + 1) I' (Q.child I'))
    (w : Fin m → ℝ) (hw : Function.Injective w) :
    let ends := (Finset.range (Q.t ^ 2)).filter (fun i => (i + 1) % Q.t = 0)
    (∑ i ∈ Finset.range (Q.t ^ 2), (Q.childI w i).k + ∑ i ∈ ends, (Q.mid w i).Bt.card ≤ I.k) ∧
    (∑ i ∈ Finset.range (Q.t ^ 2), ∑ j ∈ Q.up w i, ((Q.childI w i).firstBad w j : ℕ) +
        ∑ i ∈ ends, ∑ e ∈ (Q.batchOut w i).2.2.2, I.firstBad w e
      ≤ ∑ e ∈ (Q.st w (Q.t ^ 2)).R, I.firstBad w e) ∧
    (∀ i, i < Q.t ^ 2 → ∀ j ∈ Q.R2 w i, (Q.childI w i).firstBad w j ≤ 2 * d) ∧
    (∀ i, i < Q.t ^ 2 → (Q.mergeSet w i).card ≤ 2 * I.p + (Q.R2 w i).card) ∧
    (∀ i ∈ ends, ((Q.mid w i).F ∪ (Q.batchOut w i).1).card ≤ I.p + r ^ 2 * I.p) ∧
    (∀ i ∈ ends, (blockEnd I Q.batch Q.rescan (Q.mid w i)).cmps w =
        (Q.batch (Q.mid w i).σ (Q.mid w i).Bt).cost w +
          (Q.rescan (Q.batchOut w i).2.2.2).cost w) ∧
    (∀ i ∈ ends, (blockEnd I Q.batch Q.rescan (Q.mid w i)).oracleEdges w =
        ((Q.mid w i).F ∪ (Q.batchOut w i).1).card) ∧
    (∀ i, (roundStep I Q.ρ Q.est Q.child i (Q.st w i)).oracleEdges w =
        (Q.child (Q.childI w i)).oracleEdges w + (Q.mergeSet w i).card) := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_certprog_accounting.solution
