import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Definitions.Def_MSTUB_Defs
import CG.Util
import Solutions.S_MSTUB_distinguishing_set

theorem MSTUB.distinguishing_set {β : Type} [DecidableEq β] (M t : ℕ) (ht : 0 < t)
    (A : Finset (Fin M → β)) :
    ∃ S : Finset (Fin M), (S.card : ℝ) ≤ 2 * t * (Real.log A.card + 1) + 1 ∧
      ∀ a ∈ A, ∀ b ∈ A, (∀ i ∈ S, a i = b i) →
        (Finset.univ.filter (fun i => a i ≠ b i)).card * t ≤ M := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_distinguishing_set.solution
