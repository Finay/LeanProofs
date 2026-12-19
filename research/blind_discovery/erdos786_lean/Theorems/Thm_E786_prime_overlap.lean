import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Prime.Basic
import Definitions.Def_E786_DisproofDefs
import CG.Util
import Solutions.S_E786_prime_overlap

open Classical
open E786

theorem E786.prime_overlap (F : Finset ℕ) (hF : ∀ f ∈ F, f.Prime) :
    ∑ f ∈ F, ∑ g ∈ F, (1 : ℝ) / (Nat.lcm f g) ≤
      1 * (∑ f ∈ F, (1 : ℝ) / f) + (∑ f ∈ F, (1 : ℝ) / f) ^ 2 := by
  cg_exact_reverting @_root_.CGSol.S_E786_prime_overlap.solution
