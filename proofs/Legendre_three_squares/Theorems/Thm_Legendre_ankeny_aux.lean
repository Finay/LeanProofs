import Mathlib.Tactic
import CG.Util
import Solutions.S_Legendre_ankeny_aux

theorem Legendre.ankeny_aux (m : ℕ) (hm : Squarefree m) (h7 : m % 8 ≠ 7) :
    ∃ (a : ℕ) (b h t : ℤ), 0 < a ∧ (∀ p : ℕ, p.Prime → p ∣ a → p % 4 ≠ 3) ∧
      (a : ℤ) * h - b ^ 2 = m ∧ (m : ℤ) ∣ a * t ^ 2 + 1 := by
  cg_exact_reverting @_root_.CGSol.S_Legendre_ankeny_aux.solution
