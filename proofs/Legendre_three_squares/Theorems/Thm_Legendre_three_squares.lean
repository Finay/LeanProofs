import Mathlib.Tactic
import CG.Util
import Solutions.S_Legendre_three_squares

theorem Legendre.three_squares (n : ℕ) :
    (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n) ↔ ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7) := by
  cg_exact_reverting @_root_.CGSol.S_Legendre_three_squares.solution
