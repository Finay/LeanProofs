import Mathlib.Tactic
import Theorems.Thm_Legendre_three_squares_necessary
import Theorems.Thm_Legendre_three_squares_squarefree

namespace CGSol.S_Legendre_three_squares


theorem solution (n : ℕ) :
    (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n) ↔ ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7) := by
  refine ⟨Legendre.three_squares_necessary n, ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact ⟨0, 0, 0, rfl⟩
  by_cases h4 : 4 ∣ n
  · obtain ⟨m, rfl⟩ := h4
    have hm : ¬ ∃ a b : ℕ, m = 4 ^ a * (8 * b + 7) := by
      rintro ⟨a, b, rfl⟩
      exact hn ⟨a + 1, b, by ring⟩
    obtain ⟨x, y, z, hxyz⟩ := ih m (by omega) hm
    exact ⟨2 * x, 2 * y, 2 * z, by rw [← hxyz]; ring⟩
  · have h7 : n % 8 ≠ 7 := by
      intro h
      exact hn ⟨0, n / 8, by omega⟩
    obtain ⟨k, s, hks, hk⟩ := Nat.sq_mul_squarefree n
    have hs : s % 2 = 1 := by
      by_contra hs
      apply h4
      obtain ⟨t, rfl⟩ : 2 ∣ s := by omega
      exact ⟨t ^ 2 * k, by rw [← hks]; ring⟩
    have hs8 : s ^ 2 % 8 = 1 := by
      have : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
      rcases this with h | h | h | h <;> simp [Nat.pow_mod, h]
    have hk7 : k % 8 ≠ 7 := by
      intro h
      apply h7
      rw [← hks, Nat.mul_mod, hs8, h]
    obtain ⟨x, y, z, hxyz⟩ := Legendre.three_squares_squarefree k hk hk7
    exact ⟨s * x, s * y, s * z, by rw [← hks, ← hxyz]; ring⟩


end CGSol.S_Legendre_three_squares
