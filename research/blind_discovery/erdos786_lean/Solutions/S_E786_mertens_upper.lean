import Mathlib.NumberTheory.Primorial
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic

/-- Chebyshev in one dyadic block: `m · #{p ∈ [2^m, 2^{m+1})} ≤ 2^{m+2}`. -/
lemma E786.dyadic_prime_count (m : ℕ) :
    m * ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime).card ≤ 2 ^ (m + 2) := by
  set B := (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime
  have h1 : (2 ^ m) ^ B.card ≤ ∏ p ∈ B, p :=
    Finset.pow_card_le_prod B _ _ (fun p hp => (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1)
  have h2 : ∏ p ∈ B, p ≤ primorial (2 ^ (m + 1)) := by
    unfold primorial
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro p hp
      simp only [B, Finset.mem_filter, Finset.mem_Ico] at hp
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hp.2⟩
    · intro p hp _
      exact (Finset.mem_filter.mp hp).2.one_lt.le
  have h3 := primorial_le_four_pow (2 ^ (m + 1))
  have h4 : (2 : ℕ) ^ (m * B.card) ≤ 2 ^ (2 ^ (m + 2)) := by
    calc (2 : ℕ) ^ (m * B.card) = (2 ^ m) ^ B.card := by rw [pow_mul]
      _ ≤ 4 ^ (2 ^ (m + 1)) := le_trans h1 (le_trans h2 h3)
      _ = 2 ^ (2 ^ (m + 2)) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h4

/-- Reciprocal sum over one dyadic block is at most `4/m`. -/
lemma E786.dyadic_prime_recip (m : ℕ) (hm : 1 ≤ m) :
    ∑ p ∈ (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime, (1 : ℝ) / p ≤ 4 / m := by
  set B := (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime
  have hc := E786.dyadic_prime_count m
  have hpos : (0 : ℝ) < 2 ^ m := by positivity
  calc ∑ p ∈ B, (1 : ℝ) / p ≤ ∑ _p ∈ B, (1 : ℝ) / 2 ^ m := by
        apply Finset.sum_le_sum
        intro p hp
        have : 2 ^ m ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
        apply one_div_le_one_div_of_le hpos
        exact_mod_cast this
    _ = B.card / 2 ^ m := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 4 / m := by
        have hmR : (0 : ℝ) < m := by exact_mod_cast hm
        rw [div_le_div_iff₀ hpos hmR]
        have : (m : ℝ) * B.card ≤ 2 ^ (m + 2) := by exact_mod_cast hc
        calc (B.card : ℝ) * m = m * B.card := by ring
          _ ≤ 2 ^ (m + 2) := this
          _ = 4 * 2 ^ m := by ring

/-- Reciprocal sum over `L` consecutive dyadic blocks starting at `2^k` is at most `4L/k`. -/
lemma E786.dyadic_range_recip (k : ℕ) (hk : 1 ≤ k) (L : ℕ) :
    ∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + L))).filter Nat.Prime, (1 : ℝ) / p ≤ 4 * L / k := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hsplit : (Finset.Ico (2 ^ k) (2 ^ (k + (L + 1)))).filter Nat.Prime =
        (Finset.Ico (2 ^ k) (2 ^ (k + L))).filter Nat.Prime ∪
          (Finset.Ico (2 ^ (k + L)) (2 ^ (k + L + 1))).filter Nat.Prime := by
      rw [← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico]
      · rfl
      · exact Nat.pow_le_pow_right (by norm_num) (by omega)
      · exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hdisj : Disjoint ((Finset.Ico (2 ^ k) (2 ^ (k + L))).filter Nat.Prime)
        ((Finset.Ico (2 ^ (k + L)) (2 ^ (k + L + 1))).filter Nat.Prime) := by
      apply Finset.disjoint_filter_filter
      exact Finset.Ico_disjoint_Ico_consecutive _ _ _
    rw [hsplit, Finset.sum_union hdisj]
    have hb := E786.dyadic_prime_recip (k + L) (by omega)
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have h4 : (4 : ℝ) / ((k + L : ℕ) : ℝ) ≤ 4 / k := by
      apply div_le_div_of_nonneg_left (by norm_num) hkR
      exact_mod_cast (by omega : k ≤ k + L)
    calc _ ≤ 4 * (L : ℝ) / k + 4 / (k : ℝ) := add_le_add ih (le_trans hb h4)
      _ = 4 * ((L + 1 : ℕ) : ℝ) / k := by push_cast; ring

theorem CGSol.S_E786_mertens_upper.solution (X : ℕ) (hX : 2 ≤ X) :
    ∑ p ∈ (Finset.Ioc X (X ^ 3)).filter Nat.Prime, (1 : ℝ) / p ≤ 20 := by
  set k := Nat.log 2 X with hkdef
  have hk : 1 ≤ k := by
    rw [hkdef]; exact Nat.le_log_of_pow_le (by norm_num) (by simpa using hX)
  have hlo : 2 ^ k ≤ X := Nat.pow_log_le_self 2 (by omega)
  have hhi : X < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  have hhi3 : X ^ 3 < 2 ^ (k + (2 * k + 3)) := by
    calc X ^ 3 < (2 ^ (k + 1)) ^ 3 := Nat.pow_lt_pow_left hhi (by norm_num)
      _ = 2 ^ (k + (2 * k + 3)) := by rw [← pow_mul]; ring_nf
  have hsub : (Finset.Ioc X (X ^ 3)).filter Nat.Prime ⊆
      (Finset.Ico (2 ^ k) (2 ^ (k + (2 * k + 3)))).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico] at hp ⊢
    exact ⟨⟨by omega, by omega⟩, hp.2⟩
  calc _ ≤ ∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + (2 * k + 3)))).filter Nat.Prime, (1 : ℝ) / p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 4 * ((2 * k + 3 : ℕ) : ℝ) / k := E786.dyadic_range_recip k hk _
    _ ≤ 20 := by
        have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
        rw [div_le_iff₀ (by linarith)]
        push_cast; linarith
