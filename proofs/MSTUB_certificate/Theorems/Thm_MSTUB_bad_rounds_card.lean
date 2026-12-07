import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Definitions.Def_MSTUB_Rounds
import Definitions.Def_MSTUB_Cert
import CG.Util
import Solutions.S_MSTUB_bad_rounds_card
open Classical

theorem MSTUB.bad_rounds_card (t : ℕ) (a : ℕ → Bool) :
    ((Finset.range (t ^ 2)).filter (fun i => MSTUB.BadRound t a i)).card ≤ 2 * t := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_bad_rounds_card.solution
