import Definitions.Def_MSTUB_Defs
import Definitions.Def_MSTUB_Contract
import CG.Util
import Solutions.S_MSTUB_unsupported_tree

open Classical

theorem MSTUB.unsupported_tree : ∃ C : ℕ, ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n)
    (F : Finset (Fin m)), MSTUB.IsForest ends F →
    ∃ T : MSTUB.DTree m (Finset (Fin m)), ∀ w : Fin m → ℝ, Function.Injective w →
      T.cost w ≤ C * (n + m) ∧ T.eval w = MSTUB.unsupported ends w F := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_unsupported_tree.solution
