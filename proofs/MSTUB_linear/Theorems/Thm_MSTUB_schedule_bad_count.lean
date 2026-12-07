import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.Def_MSTUB_Rounds
import CG.Util
import Solutions.S_MSTUB_schedule_bad_count
open Classical

theorem MSTUB.schedule_bad_count : ∃ c : ℝ, 0 ≤ c ∧ ∀ (p k t : ℕ), 0 < t →
    ∀ ends : Fin k → Fin p × Fin p, ∃ ρ : Fin k → ℕ, (∀ e, ρ e < t ^ 2) ∧
      ∀ w : Fin k → ℝ, Function.Injective w →
      ∀ (σs : ℕ → Fin p → Option (Fin k)) (Fs : ℕ → Finset (Fin k)),
        (∀ i, MSTUB.IsSpokes ends (σs i)) → (∀ i, MSTUB.IsForest ends (Fs i)) →
        ((Finset.univ.filter (fun e =>
            MSTUB.BadRound t (fun i => MSTUB.pref ends w (σs i) (Fs i) e) (ρ e))).card : ℝ)
            * Real.log 2
          ≤ c * (t : ℝ) ^ 2 * (p + Real.sqrt (k * p)) + 2 * k / t := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_schedule_bad_count.solution
