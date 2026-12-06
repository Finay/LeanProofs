import Mathlib.Tactic
import CG.Util
import Solutions.S_Legendre_ankeny_lattice

theorem Legendre.ankeny_lattice (m a : ℕ) (b h t : ℤ) (hm : 0 < m) (ha : 0 < a)
    (hdisc : (a : ℤ) * h - b ^ 2 = m) (ht : (m : ℤ) ∣ a * t ^ 2 + 1) :
    ∃ x y z : ℤ, (t * (a * x + b * y) + m * z) ^ 2 + (a * x ^ 2 + 2 * b * x * y + h * y ^ 2) = m := by
  cg_exact_reverting @_root_.CGSol.S_Legendre_ankeny_lattice.solution
