import Mathlib.NumberTheory.Primorial
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import CG.Util
import Solutions.S_E786_top_primes

theorem E786.top_primes : ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∑ p ∈ (Finset.Ioc (N / (2 * (Nat.log 2 N) ^ 4)) N).filter Nat.Prime, (1 : ℝ) / p ≤ η := by
  cg_exact_reverting @_root_.CGSol.S_E786_top_primes.solution
