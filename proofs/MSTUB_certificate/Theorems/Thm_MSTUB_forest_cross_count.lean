import Definitions.Def_MSTUB_Defs
import CG.Util
import Solutions.S_MSTUB_forest_cross_count

open Classical

theorem MSTUB.forest_cross_count {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (F S : Finset (Fin m)) (g : Fin n → ℕ) (hF : MSTUB.IsForest ends F) (hS : S ⊆ F)
    (hg : ∀ u v : Fin n, g u = g v ↔ MSTUB.Conn ends S u v) :
    (F.filter (fun e => ¬ MSTUB.Conn ends S (ends e).1 (ends e).2)).card ≤
      ((Finset.univ.filter (fun u : Fin n => ∃ v : Fin n,
        ¬ MSTUB.Conn ends S u v ∧ MSTUB.Conn ends F u v)).image g).card := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_forest_cross_count.solution
