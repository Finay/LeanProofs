import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Definitions.Def_MSTUB_Defs
import CG.Util
import Solutions.S_MSTUB_log_choose_le

theorem MSTUB.log_choose_le (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    Real.log ((m + n).choose n) ≤ 2 * Real.sqrt (m * n) := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_log_choose_le.solution
