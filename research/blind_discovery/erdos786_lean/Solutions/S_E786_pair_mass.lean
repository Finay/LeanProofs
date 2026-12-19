import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.BigOperators.Field
import Definitions.Def_E786_DisproofDefs
import Theorems.Thm_E786_cheb_window
import Theorems.Thm_E786_mertens_lower

open E786

theorem CGSol.S_E786_pair_mass.solution (p : ℕ) (hp : 2 ^ 120 ≤ p) :
    1 / (300 * (Nat.log 2 p : ℝ)) ≤ ∑ w ∈ pairFamily p, (1 : ℝ) / (w.1 * w.2) := by
  set Q := (Finset.range p).filter (fun q => q.Prime ∧ p < q ^ 3 ∧ 4 * q ^ 2 ≤ p) with hQ
  set R : ℕ → Finset ℕ := fun q => (Finset.range (2 * p + 1)).filter
    (fun r => r.Prime ∧ p < 2 * q * r ∧ q * r ≤ 2 * p) with hR
  have hmem : ∀ w : ℕ × ℕ, w ∈ pairFamily p ↔ w.1 ∈ Q ∧ w.2 ∈ R w.1 := by
    intro w
    simp only [pairFamily, hQ, hR, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    tauto
  rw [Finset.sum_finset_product (pairFamily p) Q R hmem]
  set k := Nat.log 2 p with hk
  have hk120 : 120 ≤ k := by rw [hk]; exact Nat.le_log_of_pow_le (by norm_num) hp
  have hkR : (120 : ℝ) ≤ k := by exact_mod_cast hk120
  -- fibre bound
  have hfib : ∀ q ∈ Q, 1 / (5 * (k : ℝ)) ≤ ∑ r ∈ R q, (1 : ℝ) / r := by
    intro q hq
    simp only [hQ, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨hqp, hqprime, hq3, hq2⟩ := hq
    have hq1 : 2 ≤ q := hqprime.two_le
    set P' := p / (2 * q) with hP'
    have hP'lo : 2 * q * P' ≤ p := Nat.mul_div_le p (2 * q)
    have hP'hi : p < 2 * q * (P' + 1) := by
      have := Nat.lt_mul_div_succ p (by omega : 0 < 2 * q)
      simpa [hP'] using this
    -- P' ≥ 2^16: since 4q^2 ≤ p, P' ≥ q ≥ ... use p ≥ 2^120 and q^2 ≤ p
    have hP'big : 2 ^ 16 ≤ P' := by
      -- 2q * 2^16 ≤ p
      have hq_le : q ≤ 2 ^ 60 ∨ 2 ^ 60 < q := le_or_gt q (2 ^ 60)
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      rcases hq_le with h | h
      · calc 2 ^ 16 * (2 * q) ≤ 2 ^ 16 * (2 * 2 ^ 60) := by gcongr
          _ ≤ 2 ^ 120 := by norm_num
          _ ≤ p := hp
      · -- q > 2^60, so 2^17 q ≤ 4 q^2 ≤ p
        calc 2 ^ 16 * (2 * q) ≤ 4 * q * q := by nlinarith
          _ = 4 * q ^ 2 := by ring
          _ ≤ p := hq2
    have hsub : (Finset.Ioc P' (4 * P')).filter Nat.Prime ⊆ R q := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hr
      simp only [hR, Finset.mem_filter, Finset.mem_range]
      obtain ⟨⟨hr1, hr2⟩, hrp⟩ := hr
      have h1 : p < 2 * q * r := lt_of_lt_of_le hP'hi (Nat.mul_le_mul_left _ hr1)
      have h2 : q * r ≤ 2 * p := by
        calc q * r ≤ q * (4 * P') := Nat.mul_le_mul_left _ hr2
          _ = 2 * (2 * q * P') := by ring
          _ ≤ 2 * p := Nat.mul_le_mul_left _ hP'lo
      refine ⟨?_, hrp, h1, h2⟩
      nlinarith
    have hw := (E786.cheb_window P' hP'big).1
    have hlogP' : Nat.log 2 P' ≤ k := Nat.log_mono_right (by
      rw [hP']; exact Nat.div_le_self _ _)
    have hlogP'16 : 16 ≤ Nat.log 2 P' := Nat.le_log_of_pow_le (by norm_num) hP'big
    have hlR : (16 : ℝ) ≤ (Nat.log 2 P' : ℝ) := by exact_mod_cast hlogP'16
    have hlR' : (Nat.log 2 P' : ℝ) ≤ k := by exact_mod_cast hlogP'
    calc 1 / (5 * (k : ℝ)) ≤ 1 / (5 * (Nat.log 2 P' : ℝ)) := by
          apply one_div_le_one_div_of_le (by positivity); linarith
      _ ≤ _ := hw
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hML := E786.mertens_lower p hp
  calc 1 / (300 * (k : ℝ)) = (1 / 60) * (1 / (5 * (k : ℝ))) := by field_simp; ring
    _ ≤ (∑ q ∈ Q, (1 : ℝ) / q) * (1 / (5 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_right hML (by positivity)
    _ = ∑ q ∈ Q, (1 : ℝ) / q * (1 / (5 * (k : ℝ))) := by rw [Finset.sum_mul]
    _ ≤ ∑ q ∈ Q, (1 : ℝ) / q * ∑ r ∈ R q, (1 : ℝ) / r := by
        apply Finset.sum_le_sum
        intro q hq
        exact mul_le_mul_of_nonneg_left (hfib q hq) (by positivity)
    _ = ∑ q ∈ Q, ∑ r ∈ R q, (1 : ℝ) / ((q, r).1 * (q, r).2) := by
        apply Finset.sum_congr rfl
        intro q _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        simp only
        rw [one_div_mul_one_div]
