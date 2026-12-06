import Mathlib.Tactic
import CG.Util
import Solutions.S_Legendre_ankeny_two_squares

theorem Legendre.ankeny_two_squares (m a N : ℕ) (R X y t : ℤ) (hm : Squarefree m)
    (ha : ∀ p : ℕ, p.Prime → p ∣ a → p % 4 ≠ 3)
    (hR : (m : ℤ) = R ^ 2 + N) (hN : (a : ℤ) * N = X ^ 2 + m * y ^ 2)
    (ht : (m : ℤ) ∣ a * t ^ 2 + 1) :
    ∃ u v : ℕ, u ^ 2 + v ^ 2 = N := by
  cg_exact_reverting @_root_.CGSol.S_Legendre_ankeny_two_squares.solution
