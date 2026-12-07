import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Definitions.Def_MSTUB_Defs
import CG.Util
import Solutions.S_MSTUB_msf_threshold_conn

theorem MSTUB.msf_threshold_conn {n m : ℕ} (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ)
    (hw : Function.Injective w) (F : Finset (Fin m)) (hF : MSTUB.IsMSF ends w F)
    (k : ℝ) (u v : Fin n)
    (huv : MSTUB.Conn ends (Finset.univ.filter (fun e => w e ≤ k)) u v) :
    MSTUB.Conn ends (F.filter (fun e => w e ≤ k)) u v := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_msf_threshold_conn.solution
