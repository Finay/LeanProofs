import Mathlib.Tactic
import CG.Util
import Solutions.S_Legendre_three_squares_squarefree

theorem Legendre.three_squares_squarefree (n : ℕ) (hn : Squarefree n) (h7 : n % 8 ≠ 7) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  cg_exact_reverting @_root_.CGSol.S_Legendre_three_squares_squarefree.solution
