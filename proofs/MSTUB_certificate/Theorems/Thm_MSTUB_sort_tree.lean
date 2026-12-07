import Definitions.Def_MSTUB_Defs
import Mathlib.Data.List.Perm.Basic
import CG.Util
import Solutions.S_MSTUB_sort_tree

theorem MSTUB.sort_tree : ∃ C : ℕ, ∀ (m : ℕ) (L : List (Fin m)), L.Nodup →
    ∃ T : MSTUB.DTree m (List (Fin m)), ∀ w : Fin m → ℝ, Function.Injective w →
      List.Perm (T.eval w) L ∧ (T.eval w).Pairwise (fun a b => w a < w b) ∧
      T.cost w ≤ C * L.length * (Nat.log 2 L.length + 1) := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_sort_tree.solution
