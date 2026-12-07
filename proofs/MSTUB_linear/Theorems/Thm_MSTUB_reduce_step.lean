import Definitions.Def_MSTUB_Defs
import CG.Util
import Solutions.S_MSTUB_reduce_step

theorem MSTUB.reduce_step : ∃ C : ℕ, ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n),
    ∃ T : MSTUB.OTree m (Finset (Fin m)), ∀ w : Fin m → ℝ, Function.Injective w →
      T.cmps w ≤ C * m ∧ 2 * T.oracleEdges w ≤ m ∧ MSTUB.IsMSF ends w (T.eval w) := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_reduce_step.solution
