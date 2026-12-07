import Definitions.Def_MSTUB_Defs
import Mathlib.Data.List.Perm.Basic
import CG.Util
import Solutions.S_MSTUB_kruskal_greedy

theorem MSTUB.kruskal_greedy : ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n),
    ∃ kr : List (Fin m) → Finset (Fin m), ∀ (w : Fin m → ℝ) (L : List (Fin m)),
      L.Pairwise (fun a b => w a < w b) →
      (∀ e, e ∈ L ∨ MSTUB.Supported ends w L.toFinset e) →
      MSTUB.IsForest ends (kr L) ∧ ∀ e, MSTUB.Supported ends w (kr L) e := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_kruskal_greedy.solution
