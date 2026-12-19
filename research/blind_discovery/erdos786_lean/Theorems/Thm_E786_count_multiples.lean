import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Prime.Basic
import Definitions.Def_E786_DisproofDefs
import CG.Util
import Solutions.S_E786_count_multiples

open Classical
open E786

theorem E786.count_multiples (N : ℕ) (X : Finset ℕ) :
    (((Finset.Icc 1 N).filter (fun n => ∃ p ∈ X, p ∣ n)).card : ℝ) ≤
      N * ∑ p ∈ X, (1 : ℝ) / p := by
  cg_exact_reverting @_root_.CGSol.S_E786_count_multiples.solution
