import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.Def_MSTUB_CertRun
import Definitions.Def_MSTUB_Rounds
import CG.Util
import Solutions.S_MSTUB_certprog_invariants
open Classical

theorem MSTUB.certprog_invariants {m : ℕ} (A : ℝ) (B g : ℕ → ℝ) (d r : ℕ)
    (I : MSTUB.CertInst m) (Q : MSTUB.CertParams I)
    (ht : 0 < Q.t) (hr : 2 * Q.t < r) (hk : 0 < I.k) (hd : 1 ≤ d)
    (hrec : ∀ e, (I.record e).length ≤ 2 * (d - 1))
    (hbatch : ∀ (σ : Fin I.p → Option (Fin I.k)) (Bt : Finset (Fin I.k)) (w : Fin m → ℝ),
      Function.Injective w →
      let D := (Q.batch σ Bt).eval w |>.1
      let P' := (Q.batch σ Bt).eval w |>.2.1
      let σ' := (Q.batch σ Bt).eval w |>.2.2.1
      let fail := (Q.batch σ Bt).eval w |>.2.2.2
      D ⊆ Bt ∧ (∀ e ∈ D, I.Adm w e) ∧ P'.card * r ≤ 2 * I.p ∧
      fail ⊆ Bt ∧ (∀ e ∈ fail, ¬ I.Adm w e) ∧
      (∀ v s, σ' v = some s → σ v = some s ∨
        (s ∈ D ∧ ((I.ends s).1 = v ∨ (I.ends s).2 = v) ∧ MSTUB.other I.ends v s ∈ P')) ∧
      (∀ v s, σ v = some s → ∃ s', σ' v = some s' ∧ w (I.lab s') ≤ w (I.lab s)))
    (hrescan : ∀ (S : Finset (Fin I.k)) (w : Fin m → ℝ), Function.Injective w →
      (∀ e ∈ S, ¬ I.Adm w e) → ∀ e ∈ S, (Q.rescan S).eval w e = I.badPos w e)
    (hchild : ∀ I' : MSTUB.CertInst m, I'.p < I.p → (∀ e, (I'.record e).length ≤ 2 * d) →
      MSTUB.CertSpecP A B g (d + 1) I' (Q.child I'))
    (w : Fin m → ℝ) (hw : Function.Injective w) :
    let wk : Fin I.k → ℝ := w ∘ I.lab
    (∀ i, i ≤ Q.t ^ 2 →
      MSTUB.IsForest I.ends (Q.st w i).F ∧ (∀ e ∈ (Q.st w i).F, I.Adm w e) ∧
      (∀ e ∈ (Q.st w i).R, ¬ I.Adm w e ∧ (Q.st w i).pos e = I.badPos w e) ∧
      MSTUB.IsSpokes I.ends (Q.st w i).σ ∧
      (∀ v s, (Q.st w i).σ v = some s → MSTUB.other I.ends v s ∈ (Q.st w i).P ∧
        MSTUB.Conn I.ends ((Q.st w i).F.filter (fun f => wk f ≤ wk s)) v (MSTUB.other I.ends v s)) ∧
      (Q.st w i).P.card * r ≤ 2 * I.p * (i / Q.t)) ∧
    (∀ i, i < Q.t ^ 2 →
      (Q.childI w i).p < I.p ∧ (∀ j, ((Q.childI w i).record j).length ≤ 2 * d) ∧
      (∀ (x : ℝ) u v, MSTUB.Conn I.ends ((Q.st w i).F.filter (fun f => wk f ≤ x)) u v →
        MSTUB.Conn I.ends ((Q.st w (i + 1)).F.filter (fun f => wk f ≤ x)) u v) ∧
      (∀ v s, (Q.st w i).σ v = some s → ∃ s', (Q.st w (i + 1)).σ v = some s' ∧ wk s' ≤ wk s) ∧
      ((i + 1) % Q.t ≠ 0 → (Q.st w (i + 1)).σ = (Q.st w i).σ)) := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_certprog_invariants.solution
