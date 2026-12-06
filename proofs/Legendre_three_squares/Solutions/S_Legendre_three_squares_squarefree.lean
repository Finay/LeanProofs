import Mathlib.Tactic
import Theorems.Thm_Legendre_ankeny_aux
import Theorems.Thm_Legendre_ankeny_lattice
import Theorems.Thm_Legendre_ankeny_two_squares

namespace CGSol.S_Legendre_three_squares_squarefree


theorem solution (n : ℕ) (hn : Squarefree n) (h7 : n % 8 ≠ 7) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  obtain ⟨a, b, h, t, ha0, ha, hdisc, ht⟩ := Legendre.ankeny_aux n hn h7
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn.ne_zero
  obtain ⟨x, y, z, hxyz⟩ := Legendre.ankeny_lattice n a b h t hn0 ha0 hdisc ht
  have hform : (a : ℤ) * (a * x ^ 2 + 2 * b * x * y + h * y ^ 2) = (a * x + b * y) ^ 2 + n * y ^ 2 := by
    rw [← hdisc]; ring
  have hg : 0 ≤ (a : ℤ) * x ^ 2 + 2 * b * x * y + h * y ^ 2 := by
    have h1 : 0 ≤ (a : ℤ) * (a * x ^ 2 + 2 * b * x * y + h * y ^ 2) := by
      rw [hform]; positivity
    have ha' : (0 : ℤ) < a := by exact_mod_cast ha0
    exact nonneg_of_mul_nonneg_right (by linarith) ha'
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hg
  obtain ⟨u, v, huv⟩ := Legendre.ankeny_two_squares n a N (t * (a * x + b * y) + n * z)
    (a * x + b * y) y t hn ha (by rw [← hN]; linarith) (by rw [← hN]; exact hform) ht
  refine ⟨(t * (a * x + b * y) + n * z).natAbs, u, v, ?_⟩
  zify
  rw [sq_abs]
  have huv' : ((u : ℤ) ^ 2 + v ^ 2) = N := by exact_mod_cast huv
  linarith


end CGSol.S_Legendre_three_squares_squarefree
