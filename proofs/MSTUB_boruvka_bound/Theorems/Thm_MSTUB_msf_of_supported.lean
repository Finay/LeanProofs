import Definitions.Def_MSTUB_Defs
import Mathlib.Data.List.Perm.Basic
import CG.Util
import Solutions.S_MSTUB_msf_of_supported

theorem MSTUB.msf_of_supported {n m : ℕ} (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ)
    (F : Finset (Fin m)) (hF : MSTUB.IsForest ends F)
    (hsup : ∀ e, MSTUB.Supported ends w F e) : MSTUB.IsMSF ends w F := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_msf_of_supported.solution
