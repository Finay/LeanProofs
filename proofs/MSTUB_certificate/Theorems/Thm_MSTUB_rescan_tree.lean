import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.Def_MSTUB_CertP
import CG.Util
import Solutions.S_MSTUB_rescan_tree
open Classical

theorem MSTUB.rescan_tree {m : ℕ} (I : MSTUB.CertInst m) (X : Finset (Fin I.k)) :
    ∃ T : MSTUB.DTree m (Fin I.k → ℕ), ∀ w : Fin m → ℝ,
      (∀ e ∈ X, T.eval w e = I.badPos w e) ∧ T.cost w ≤ ∑ e ∈ X, I.firstBad w e := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_rescan_tree.solution
