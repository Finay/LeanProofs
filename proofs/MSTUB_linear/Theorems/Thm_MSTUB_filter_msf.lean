import Definitions.Def_MSTUB_Defs
import Definitions.Def_MSTUB_Contract
import CG.Util
import Solutions.S_MSTUB_filter_msf

open Classical

theorem MSTUB.filter_msf {n m k : ℕ} (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ)
    (hw : Function.Injective w) (F : Finset (Fin m)) (hF : MSTUB.IsForest ends F)
    (idx : Fin k ↪ Fin m)
    (hidx : ∀ e, e ∈ F ∨ ¬ MSTUB.Supported ends w F e → ∃ j, idx j = e) :
    MSTUB.IsMSF ends w ((MSTUB.msfOf (fun j => ends (idx j)) (w ∘ idx)).map idx) := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_filter_msf.solution
