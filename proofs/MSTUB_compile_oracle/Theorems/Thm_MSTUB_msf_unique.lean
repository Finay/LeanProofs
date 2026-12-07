import Definitions.Def_MSTUB_Defs
import CG.Util
import Solutions.S_MSTUB_msf_unique

theorem MSTUB.msf_unique {n m : ℕ} (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ)
    (hw : Function.Injective w) (S S' : Finset (Fin m))
    (hS : MSTUB.IsMSF ends w S) (hS' : MSTUB.IsMSF ends w S') : S = S' := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_msf_unique.solution
