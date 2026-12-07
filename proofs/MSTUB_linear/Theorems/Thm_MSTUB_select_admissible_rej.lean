import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators
import Definitions.Def_MSTUB_Defs
import CG.Util
import Solutions.S_MSTUB_select_admissible_rej
open Classical

theorem MSTUB.select_admissible_rej : ∃ C : ℕ, ∀ (m n : ℕ) (E : Finset (Fin m)) (g : Fin m → Fin n)
    (rec : Fin m → List (Fin m)) (L k : ℕ), (∀ e ∈ E, (rec e).length ≤ L) →
    ∃ T : MSTUB.DTree m (Finset (Fin m) × Finset (Fin m)), ∀ w : Fin m → ℝ, Function.Injective w →
      let adm : Fin m → Prop := fun e => ∀ s ∈ rec e, w s ≤ w e
      let sel := (T.eval w).1
      let fail := (T.eval w).2
      sel ⊆ E ∧ (∀ s ∈ sel, adm s) ∧ Set.InjOn g ↑sel ∧ sel.card ≤ k ∧
      fail ⊆ E ∧ (∀ e ∈ fail, ¬ adm e) ∧
      (∀ e ∈ E, e ∉ fail →
        (∃ s ∈ sel, g s = g e ∧ w s ≤ w e) ∨ (sel.card = k ∧ ∀ s ∈ sel, w s ≤ w e)) ∧
      T.cost w ≤ C * E.card + L * C * k * (Nat.log 2 E.card + 1) +
        ∑ e ∈ fail, ((rec e).findIdx (fun s => decide (w e < w s)) + 1) := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_select_admissible_rej.solution
