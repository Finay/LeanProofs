import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Definitions.Def_MSTUB_Rounds
import Definitions.Def_MSTUB_Cert
import CG.Util
import Solutions.S_MSTUB_batch_step
open Classical

theorem MSTUB.batch_step : ∃ C : ℝ, ∀ (m : ℕ) (I : MSTUB.CertInst m) (L r : ℕ), 0 < r →
    (∀ e, (I.record e).length ≤ L) →
    ∀ (σ : Fin I.p → Option (Fin I.k)) (Bt : Finset (Fin I.k)),
    ∃ T : MSTUB.DTree m
        (Finset (Fin I.k) × Finset (Fin I.p) × (Fin I.p → Option (Fin I.k)) × Finset (Fin I.k)),
      ∀ w : Fin m → ℝ, Function.Injective w →
        let D := (T.eval w).1
        let P' := (T.eval w).2.1
        let σ' := (T.eval w).2.2.1
        let fail := (T.eval w).2.2.2
        let wk : Fin I.k → ℝ := w ∘ I.lab
        D ⊆ Bt ∧ (∀ e ∈ D, I.Adm w e) ∧ D.card ≤ r ^ 2 * I.p ∧ P'.card * r ≤ 2 * I.p ∧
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
              wk su ≤ wk e ∧ wk sv ≤ wk e) ∧
        (T.cost w : ℝ) ≤ C * (Bt.card + I.p) + C * L * r ^ 2 * (I.p + Real.sqrt (Bt.card * I.p))
          + 2 * ∑ e ∈ fail, (I.firstBad w e : ℝ) := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_batch_step.solution
