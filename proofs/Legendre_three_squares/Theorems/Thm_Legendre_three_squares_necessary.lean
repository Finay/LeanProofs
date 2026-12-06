import Mathlib.Tactic
import CG.Util
import Solutions.S_Legendre_three_squares_necessary

theorem Legendre.three_squares_necessary (n : ℕ) (h : ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n) :
    ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7) := by
  cg_exact_reverting @_root_.CGSol.S_Legendre_three_squares_necessary.solution
