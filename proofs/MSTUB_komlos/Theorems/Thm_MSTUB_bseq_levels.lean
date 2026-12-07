import Definitions.Def_MSTUB_Boruvka
import CG.Util
import Solutions.S_MSTUB_bseq_levels

open Classical

theorem MSTUB.bseq_levels {n m : ℕ} (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ)
    (F : Finset (Fin m)) :
    (∀ h : ℕ, MSTUB.bseq ends w F h ⊆ F) ∧
    (∀ (h : ℕ) (g : Fin n → ℕ),
      (∀ u v : Fin n, g u = g v ↔ MSTUB.Conn ends (MSTUB.bseq ends w F h) u v) →
      ((Finset.univ.filter (fun u : Fin n => ∃ v : Fin n,
          ¬ MSTUB.Conn ends (MSTUB.bseq ends w F h) u v ∧ MSTUB.Conn ends F u v)).image g).card
        * 2 ^ h ≤ n) ∧
    (∀ u v : Fin n, MSTUB.Conn ends F u v → MSTUB.Conn ends (MSTUB.bseq ends w F n) u v) := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_bseq_levels.solution
