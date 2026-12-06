import Mathlib.Tactic

namespace CGSol.S_Legendre_three_squares_necessary


theorem sq_mod_eight (x : ℕ) :
    x % 2 = 0 ∧ x ^ 2 % 8 = 0 ∨ x % 2 = 0 ∧ x ^ 2 % 8 = 4 ∨ x % 2 = 1 ∧ x ^ 2 % 8 = 1 := by
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
      x % 8 = 6 ∨ x % 8 = 7 := by omega
  have h2 : x % 2 = x % 8 % 2 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> simp [Nat.pow_mod, h, h2]

theorem solution (n : ℕ) (h : ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n) :
    ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro ⟨a, b, hab⟩
  obtain ⟨x, y, z, hxyz⟩ := h
  rcases a with _ | a
  · have hn : n % 8 = 7 := by rw [hab]; omega
    rcases sq_mod_eight x with ⟨hx2, hx⟩ | ⟨hx2, hx⟩ | ⟨hx2, hx⟩ <;>
    rcases sq_mod_eight y with ⟨hy2, hy⟩ | ⟨hy2, hy⟩ | ⟨hy2, hy⟩ <;>
    rcases sq_mod_eight z with ⟨hz2, hz⟩ | ⟨hz2, hz⟩ | ⟨hz2, hz⟩ <;> omega
  · have h4 : n % 4 = 0 := by rw [hab, pow_succ]; simp [mul_comm, mul_assoc]
    have hx : x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0 := by
      rcases sq_mod_eight x with ⟨hx2, hx⟩ | ⟨hx2, hx⟩ | ⟨hx2, hx⟩ <;>
      rcases sq_mod_eight y with ⟨hy2, hy⟩ | ⟨hy2, hy⟩ | ⟨hy2, hy⟩ <;>
      rcases sq_mod_eight z with ⟨hz2, hz⟩ | ⟨hz2, hz⟩ | ⟨hz2, hz⟩ <;> omega
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩⟩ :
        2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := ⟨by omega, by omega, by omega⟩
    have hpos : 0 < n := by rw [hab]; positivity
    have hm : n = 4 * (x' ^ 2 + y' ^ 2 + z' ^ 2) := by rw [← hxyz]; ring
    apply ih (x' ^ 2 + y' ^ 2 + z' ^ 2) (by omega) ⟨x', y', z', rfl⟩
    refine ⟨a, b, ?_⟩
    have : 4 * (x' ^ 2 + y' ^ 2 + z' ^ 2) = 4 * (4 ^ a * (8 * b + 7)) := by
      rw [← hm, hab, pow_succ]; ring
    omega


end CGSol.S_Legendre_three_squares_necessary
