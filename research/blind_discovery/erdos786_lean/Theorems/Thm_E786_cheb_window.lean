import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CG.Util
import Solutions.S_E786_cheb_window

theorem E786.cheb_window (P : ℕ) (hP : 2 ^ 16 ≤ P) :
    1 / (5 * (Nat.log 2 P : ℝ)) ≤
        ∑ p ∈ (Finset.Ioc P (4 * P)).filter Nat.Prime, (1 : ℝ) / p ∧
      ∑ p ∈ (Finset.Ioc P (4 * P)).filter Nat.Prime, (1 : ℝ) / p ≤ 12 / (Nat.log 2 P : ℝ) := by
  cg_exact_reverting @_root_.CGSol.S_E786_cheb_window.solution
