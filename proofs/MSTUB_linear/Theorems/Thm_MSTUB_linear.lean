import Definitions.Def_MSTUB_Defs
import CG.Util
import Solutions.S_MSTUB_linear

theorem MSTUB.linear :
    ∃ C : ℕ, ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n),
      ∃ T : MSTUB.DTree m (Finset (Fin m)),
        ∀ w : Fin m → ℝ, Function.Injective w →
          T.cost w ≤ C * m ∧ MSTUB.IsMSF ends w (T.eval w) := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_linear.solution
