import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Definitions.Def_MSTUB_Defs
import CG.Util
import Solutions.S_MSTUB_sum_log_le_sqrt

theorem MSTUB.sum_log_le_sqrt (n : ℕ) (d : Fin n → ℕ) :
    ∑ v, Real.log (d v + 1) ≤ Real.sqrt (n * ∑ v, (d v : ℝ)) := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_sum_log_le_sqrt.solution
