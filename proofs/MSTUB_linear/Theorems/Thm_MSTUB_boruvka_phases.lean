import Definitions.Def_MSTUB_Defs
import Definitions.Def_MSTUB_Contract
import CG.Util
import Solutions.S_MSTUB_boruvka_phases

open Classical

theorem MSTUB.boruvka_phases : ∃ C : ℕ, ∀ (k n m : ℕ) (ends : Fin m → Fin n × Fin n),
    ∃ T : MSTUB.DTree m (Finset (Fin m)), ∀ w : Fin m → ℝ, Function.Injective w →
      T.cost w ≤ C * (k + 1) * m ∧ (∀ M, MSTUB.IsMSF ends w M → T.eval w ⊆ M) ∧
      MSTUB.activeCount ends (T.eval w) * 2 ^ k ≤ 2 * m := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_boruvka_phases.solution
