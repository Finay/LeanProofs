import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Definitions.Def_MSTUB_Defs
import CG.Util
import Solutions.S_MSTUB_good_schedule

theorem MSTUB.good_schedule (t m h : ℕ) (ht : 0 < t) (hh : 0 < h)
    (bad : Fin h → Fin m → Finset (Fin (t ^ 2))) (hbad : ∀ H e, (bad H e).card ≤ 2 * t) :
    ∃ ρ : Fin m → Fin (t ^ 2), ∀ H,
      ((Finset.univ.filter (fun e => ρ e ∈ bad H e)).card : ℝ) * Real.log 2
        ≤ Real.log h + 2 * m / t := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_good_schedule.solution
