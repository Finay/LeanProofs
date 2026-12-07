import Definitions.Def_MSTUB_Boruvka
import CG.Util
import Solutions.S_MSTUB_bseq_pathmax

open Classical

theorem MSTUB.bseq_pathmax {n m : ℕ} (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ)
    (F : Finset (Fin m)) (hF : MSTUB.IsForest ends F) (hw : Function.Injective w)
    (u v : Fin n) (k : ℕ) (hk : MSTUB.Conn ends (MSTUB.bseq ends w F k) u v)
    (hlt : ∀ j < k, ¬ MSTUB.Conn ends (MSTUB.bseq ends w F j) u v) (e0 e : Fin m) :
    (MSTUB.OnPath ends F u v e ∧ ∀ f, MSTUB.OnPath ends F u v f → w f ≤ w e) ↔
      ((∃ j < k, e = (MSTUB.bsel ends w F j u).getD e0 ∨ e = (MSTUB.bsel ends w F j v).getD e0) ∧
        ∀ j < k, w ((MSTUB.bsel ends w F j u).getD e0) ≤ w e ∧
          w ((MSTUB.bsel ends w F j v).getD e0) ≤ w e) := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_bseq_pathmax.solution
