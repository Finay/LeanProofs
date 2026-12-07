import Definitions.Def_MSTUB_Pref
import CG.Util
import Solutions.S_MSTUB_lift_support
open Classical

theorem MSTUB.lift_support {n m p k : ℕ} (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ)
    (S : Finset (Fin m)) (σ : Fin n → Option (Fin m))
    (hspoke : ∀ v s, σ v = some s →
      MSTUB.Conn ends (S.filter (fun f => w f ≤ w s)) (ends s).1 (ends s).2)
    (hσ : MSTUB.IsSpokes ends σ)
    (ends' : Fin k → Fin p × Fin p) (ι : Fin p → Fin n) (lab : Fin k → Fin m)
    (F' : Finset (Fin k))
    (hproj : ∀ j ∈ F', ∃ a b, σ (ends (lab j)).1 = some a ∧ σ (ends (lab j)).2 = some b ∧
      ι (ends' j).1 = MSTUB.other ends (ends (lab j)).1 a ∧
      ι (ends' j).2 = MSTUB.other ends (ends (lab j)).2 b ∧
      w a ≤ w (lab j) ∧ w b ≤ w (lab j))
    (hlab : ∀ j ∈ F', lab j ∈ S)
    (e : Fin m) (a b : Fin m) (ha : σ (ends e).1 = some a) (hb : σ (ends e).2 = some b)
    (x' y' : Fin p) (hx' : ι x' = MSTUB.other ends (ends e).1 a)
    (hy' : ι y' = MSTUB.other ends (ends e).2 b) (W : ℝ)
    (hchild : MSTUB.Conn ends' (F'.filter (fun j => w (lab j) ≤ W)) x' y') :
    MSTUB.Conn ends (S.filter (fun f => w f ≤ max W (max (w a) (w b)))) (ends e).1 (ends e).2 := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_lift_support.solution
