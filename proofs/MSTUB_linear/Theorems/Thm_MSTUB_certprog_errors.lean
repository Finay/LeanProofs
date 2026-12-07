import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.Def_MSTUB_CertRun
import Definitions.Def_MSTUB_Rounds
import CG.Util
import Solutions.S_MSTUB_certprog_errors
open Classical

theorem MSTUB.certprog_errors {m : ℕ} (A : ℝ) (B g : ℕ → ℝ) (d r : ℕ)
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
      let wk : Fin I.k → ℝ := w ∘ I.lab
      D ⊆ Bt ∧ (∀ e ∈ D, I.Adm w e) ∧ P'.card * r ≤ 2 * I.p ∧
      fail ⊆ Bt ∧ (∀ e ∈ fail, ¬ I.Adm w e) ∧
      (∀ v s, σ' v = some s → σ v = some s ∨
        (s ∈ D ∧ ((I.ends s).1 = v ∨ (I.ends s).2 = v) ∧ MSTUB.other I.ends v s ∈ P')) ∧
      (∀ v s, σ v = some s → ∃ s', σ' v = some s' ∧ wk s' ≤ wk s) ∧
      (∀ Fnew : Finset (Fin I.k),
        (∀ (x : ℝ) u v, MSTUB.Conn I.ends (D.filter (fun f => wk f ≤ x)) u v →
          MSTUB.Conn I.ends (Fnew.filter (fun f => wk f ≤ x)) u v) →
        ∀ e ∈ Bt, e ∉ fail →
          MSTUB.Supported I.ends wk Fnew e ∨
          ∃ su sv, σ' (I.ends e).1 = some su ∧ σ' (I.ends e).2 = some sv ∧
            wk su ≤ wk e ∧ wk sv ≤ wk e))
    (hrescan : ∀ (S : Finset (Fin I.k)) (w : Fin m → ℝ), Function.Injective w →
      (∀ e ∈ S, ¬ I.Adm w e) → ∀ e ∈ S, (Q.rescan S).eval w e = I.badPos w e)
    (hchild : ∀ I' : MSTUB.CertInst m, I'.p < I.p → (∀ e, (I'.record e).length ≤ 2 * d) →
      MSTUB.CertSpecP A B g (d + 1) I' (Q.child I'))
    (w : Fin m → ℝ) (hw : Function.Injective w) :
    let wk : Fin I.k → ℝ := w ∘ I.lab
    let wrong : ℕ := ∑ i ∈ Finset.range (Q.t ^ 2), ((Q.rnd i).filter (fun e =>
      Q.estOut w i e ≠ MSTUB.pref I.ends wk (Q.st w i).σ (Q.st w i).F e)).card
    let bad : ℕ := (Finset.univ.filter (fun e => MSTUB.BadRound Q.t
      (fun i => MSTUB.pref I.ends wk (Q.st w i).σ (Q.st w i).F e) (Q.ρ e))).card
    (MSTUB.unsupported I.ends wk (Q.st w (Q.t ^ 2)).F \ (Q.st w (Q.t ^ 2)).R).card ≤
        (∑ i ∈ Finset.range (Q.t ^ 2),
          (MSTUB.unsupported (Q.childI w i).ends (w ∘ (Q.childI w i).lab) (Q.childOut w i).1 \
            (Q.childOut w i).2.1).card) + wrong + bad ∧
      ∑ i ∈ Finset.range (Q.t ^ 2), (Q.R2 w i).card ≤ wrong + bad := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_certprog_errors.solution
