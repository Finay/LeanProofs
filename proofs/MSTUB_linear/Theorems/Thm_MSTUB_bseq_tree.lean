import Definitions.Def_MSTUB_Boruvka
import CG.Util
import Solutions.S_MSTUB_bseq_tree

open Classical

theorem MSTUB.bseq_tree :
    ∃ C : ℕ, ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n) (F : Finset (Fin m)),
      MSTUB.IsForest ends F →
      ∃ T : MSTUB.DTree m (ℕ → Fin n → Option (Fin m)),
        ∀ w : Fin m → ℝ, Function.Injective w →
          T.cost w ≤ C * n ∧ T.eval w = fun j u => MSTUB.bsel ends w F j u := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_bseq_tree.solution
