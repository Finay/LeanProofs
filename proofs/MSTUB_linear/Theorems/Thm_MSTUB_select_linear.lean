import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Definitions.Def_MSTUB_Defs
import CG.Util
import Solutions.S_MSTUB_select_linear

theorem MSTUB.select_linear : ∃ C : ℕ, ∀ (m : ℕ) (E : Finset (Fin m)) (k : ℕ), k ≤ E.card →
    ∃ T : MSTUB.DTree m (Finset (Fin m)), ∀ w : Fin m → ℝ, Function.Injective w →
      T.cost w ≤ C * E.card ∧ T.eval w ⊆ E ∧ (T.eval w).card = k ∧
      ∀ i ∈ T.eval w, ∀ j ∈ E, j ∉ T.eval w → w i < w j := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_select_linear.solution
