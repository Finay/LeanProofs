import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Definitions.Def_MSTUB_Rounds
import Definitions.Def_MSTUB_Cert
import CG.Util
import Solutions.S_MSTUB_estimate_prefs
open Classical

theorem MSTUB.estimate_prefs : ∃ C : ℝ, ∀ (p k t : ℕ), 0 < t → ∀ (ends : Fin k → Fin p × Fin p)
    (σ : Fin p → Option (Fin k)), MSTUB.IsSpokes ends σ →
    ∀ F : Finset (Fin k), MSTUB.IsForest ends F → ∀ A : Finset (Fin k),
    ∃ T : MSTUB.DTree k (Fin k → Bool), ∀ w : Fin k → ℝ, Function.Injective w →
      (A.filter (fun e => T.eval w e ≠ MSTUB.pref ends w σ F e)).card * t ≤ A.card ∧
      (T.cost w : ℝ) ≤ C * (p + t * Real.sqrt (A.card * p) + t) := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_estimate_prefs.solution
