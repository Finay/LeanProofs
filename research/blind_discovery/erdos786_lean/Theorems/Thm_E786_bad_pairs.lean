import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Prime.Basic
import Definitions.Def_E786_DisproofDefs
import CG.Util
import Solutions.S_E786_bad_pairs

open Classical
open E786

theorem E786.bad_pairs : ∃ C : ℝ, ∃ P : ℕ, ∀ (A : Finset ℕ) (N : ℕ) (ε : ℝ), 0 ≤ ε → ε ≤ 1 / 32 →
    ((Finset.Icc 1 N \ A).card : ℝ) ≤ ε * N →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ P ≤ p) →
    ∑ w ∈ (S.biUnion pairFamily).filter (fun w => ¬ Good 4 A N (w.1 * w.2)),
      (1 : ℝ) / (w.1 * w.2) ≤ C * ε := by
  cg_exact_reverting @_root_.CGSol.S_E786_bad_pairs.solution
