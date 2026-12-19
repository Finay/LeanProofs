import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Prime.Basic
import Definitions.Def_E786_DisproofDefs
import CG.Util
import Solutions.S_E786_theorem_R

open Classical
open E786

theorem E786.theorem_R : ∃ ε₁ K₁ : ℝ, 0 < ε₁ ∧ ∀ (A : Finset ℕ) (N M κ : ℕ) (ε : ℝ),
    0 < ε → ε ≤ ε₁ → A ⊆ Finset.Icc 1 N → M ≤ N →
    ((Finset.Icc 1 N \ A).card : ℝ) ≤ ε * N → 1 ≤ 4 * (κ : ℝ) * ε →
    ∑ p ∈ (Finset.range (M / 2 + 1)).filter
        (fun p => p.Prime ∧ Good 4 A N p ∧ ¬ InZstar A N M κ p), (1 : ℝ) / p ≤ K₁ * ε := by
  cg_exact_reverting @_root_.CGSol.S_E786_theorem_R.solution
