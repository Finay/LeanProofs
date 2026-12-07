import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Definitions.Def_MSTUB_Rounds
import Definitions.Def_MSTUB_Cert
import CG.Util
import Solutions.S_MSTUB_round_state_count
open Classical

theorem MSTUB.round_state_count : ∃ c : ℝ, ∀ (p k : ℕ) (ends : Fin k → Fin p × Fin p),
    Real.log (((Finset.univ.filter (fun σ : Fin p → Option (Fin k) => MSTUB.IsSpokes ends σ)).card *
        (Finset.univ.filter (fun F : Finset (Fin k) => MSTUB.IsForest ends F)).card *
        (2 * p + k).choose k : ℕ) : ℝ)
      ≤ c * (p + Real.sqrt (k * p)) := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_round_state_count.solution
