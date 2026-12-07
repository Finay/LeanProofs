import Definitions.Def_MSTUB_Defs
import Mathlib.Data.List.Perm.Basic
import CG.Util
import Solutions.S_MSTUB_parallel_min_tree

theorem MSTUB.parallel_min_tree : ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n),
    ∃ T : MSTUB.DTree m (List (Fin m)), ∀ w : Fin m → ℝ, Function.Injective w →
      T.cost w ≤ m ∧ (T.eval w).Nodup ∧ (T.eval w).length ≤ n * n ∧
      ∀ e, e ∈ T.eval w ∨ MSTUB.Supported ends w (T.eval w).toFinset e := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_parallel_min_tree.solution
