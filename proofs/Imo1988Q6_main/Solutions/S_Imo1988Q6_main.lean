import Mathlib.Tactic

namespace CGSol.S_Imo1988Q6_main


/-- Vieta jumping, over `ℤ`, by induction on a bound for `a + b`. -/
theorem imo1988q6_descent (k : ℕ) : ∀ n : ℕ, ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → a + b ≤ n →
    a ^ 2 + b ^ 2 = k * (a * b + 1) → ∃ r : ℕ, (k : ℤ) = r * r := by
  intro n
  induction n with
  | zero =>
    intro a b ha hb hn h
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0 hb0
    refine ⟨0, ?_⟩
    simp at h
    rw [← h]; simp
  | succ n ih =>
    have step : ∀ a b : ℤ, 0 ≤ a → a ≤ b → a + b ≤ (n + 1 : ℕ) →
        a ^ 2 + b ^ 2 = k * (a * b + 1) → ∃ r : ℕ, (k : ℤ) = r * r := by
      intro a b ha hab hn h
      have hb : 0 ≤ b := le_trans ha hab
      rcases eq_or_lt_of_le ha with ha0 | ha1
      · subst ha0
        refine ⟨b.toNat, ?_⟩
        rw [Int.toNat_of_nonneg hb]
        simp at h
        rw [← h]; ring
      · have ha1 : 1 ≤ a := ha1
        have hk : (0 : ℤ) ≤ k := by positivity
        have hk1 : (1 : ℤ) ≤ k := by
          by_contra hcon
          have : (k : ℤ) = 0 := by omega
          rw [this] at h
          nlinarith
        set c : ℤ := k * a - b with hcdef
        have hc : c ^ 2 + a ^ 2 = k * (c * a + 1) := by
          rw [hcdef]; linear_combination h
        have hcb : c * b = a ^ 2 - k := by
          rw [hcdef]; linear_combination -h
        have hc0 : 0 ≤ c := by
          by_contra hneg
          have hc1 : c ≤ -1 := by omega
          have h1 : c * a + 1 ≤ 0 := by nlinarith
          have h2 : (k : ℤ) * (c * a + 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk h1
          nlinarith
        have hcltb : c < b := by
          rw [← not_le]
          intro hge
          have : b * b ≤ c * b := mul_le_mul_of_nonneg_right hge hb
          nlinarith
        exact ih c a hc0 ha (by push_cast at hn ⊢; omega) hc
    intro a b ha hb hn h
    rcases le_total a b with hab | hab
    · exact step a b ha hab hn h
    · exact step b a hb hab (by omega) (by linear_combination h)

theorem solution (a b : ℕ) (h : a * b + 1 ∣ a ^ 2 + b ^ 2) :
    IsSquare ((a ^ 2 + b ^ 2) / (a * b + 1)) := by
  obtain ⟨k, hk⟩ := h
  have hpos : 0 < a * b + 1 := Nat.succ_pos _
  rw [hk, Nat.mul_div_cancel_left _ hpos]
  have h' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (k : ℤ) * ((a : ℤ) * (b : ℤ) + 1) := by
    have := congrArg (Nat.cast (R := ℤ)) hk
    push_cast at this
    linear_combination this
  obtain ⟨r, hr⟩ := imo1988q6_descent k (a + b) a b (by positivity) (by positivity)
    (by push_cast; exact le_refl _) h'
  exact ⟨r, by exact_mod_cast hr⟩


end CGSol.S_Imo1988Q6_main
