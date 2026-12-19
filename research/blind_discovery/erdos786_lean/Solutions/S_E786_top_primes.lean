import Mathlib.NumberTheory.Primorial
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-- Chebyshev in one dyadic block: `m · #{p ∈ [2^m, 2^{m+1})} ≤ 2^{m+2}`. -/
lemma E786.tp_dyadic_prime_count (m : ℕ) :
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

lemma E786.tp_dyadic_prime_recip (m : ℕ) (hm : 1 ≤ m) :
    ∑ p ∈ (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime, (1 : ℝ) / p ≤ 4 / m := by
  set B := (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime
  have hc := E786.tp_dyadic_prime_count m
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

lemma E786.tp_dyadic_range_recip (k : ℕ) (hk : 1 ≤ k) (L : ℕ) :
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
    have hb := E786.tp_dyadic_prime_recip (k + L) (by omega)
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have h4 : (4 : ℝ) / ((k + L : ℕ) : ℝ) ≤ 4 / k := by
      apply div_le_div_of_nonneg_left (by norm_num) hkR
      exact_mod_cast (by omega : k ≤ k + L)
    calc _ ≤ 4 * (L : ℝ) / k + 4 / (k : ℝ) := add_le_add ih (le_trans hb h4)
      _ = 4 * ((L + 1 : ℕ) : ℝ) / k := by push_cast; ring

lemma E786.tp_sq_le (c : ℕ) (hc : 1 ≤ c) : 4 * c ^ 2 ≤ 2 ^ (4 * c) := by
  induction c, hc using Nat.le_induction with
  | base => norm_num
  | succ c hc ih =>
    have : (2 : ℕ) ^ (4 * (c + 1)) = 16 * 2 ^ (4 * c) := by ring
    rw [this]; nlinarith

/-- Linear functions are eventually dominated by `2^t`. -/
lemma E786.tp_grow (c : ℕ) (hc : 1 ≤ c) (t : ℕ) (ht : 4 * c ≤ t) : c * t ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => have := E786.tp_sq_le c hc; nlinarith
  | succ t ht ih =>
    have : (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := by ring
    rw [this]; nlinarith

theorem CGSol.S_E786_top_primes.solution : ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∑ p ∈ (Finset.Ioc (N / (2 * (Nat.log 2 N) ^ 4)) N).filter Nat.Prime, (1 : ℝ) / p ≤ η := by
  intro η hη
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / η)
  have hK1 : 1 ≤ K := by
    have : (0 : ℝ) < K := lt_trans (by positivity) hK
    exact_mod_cast this
  set c := 20 * K + 10 with hc
  set T := 4 * c + 6 with hT
  refine ⟨2 ^ (2 ^ T), fun N hN => ?_⟩
  set n := Nat.log 2 N with hn
  have hnT : 2 ^ T ≤ n := by rw [hn]; exact Nat.le_log_of_pow_le (by norm_num) hN
  set t := Nat.log 2 n with ht
  have htT : T ≤ t := by rw [ht]; exact Nat.le_log_of_pow_le (by norm_num) hnT
  have hn0 : n ≠ 0 := by
    have : 1 ≤ 2 ^ T := Nat.one_le_two_pow
    omega
  have h2t : 2 ^ t ≤ n := Nat.pow_log_le_self 2 hn0
  have hnt : n < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hN0 : N ≠ 0 := by
    have : 1 ≤ 2 ^ (2 ^ T) := Nat.one_le_two_pow
    omega
  have h2n : 2 ^ n ≤ N := Nat.pow_log_le_self 2 hN0
  have hNn : N < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  -- growth: (16t+24)K + 4t + 5 ≤ n
  have hgrow : c * t ≤ 2 ^ t := E786.tp_grow c (by omega) t (by omega)
  have hbig : (16 * t + 24) * K + 4 * t + 5 ≤ n := by
    have : (16 * t + 24) * K + 4 * t + 5 ≤ c * t := by
      rw [hc]; nlinarith
    omega
  -- lower endpoint
  set B := N / (2 * n ^ 4) with hB
  have hden : 2 * n ^ 4 ≤ 2 ^ (4 * t + 5) := by
    have h1 : n ^ 4 < (2 ^ (t + 1)) ^ 4 := Nat.pow_lt_pow_left hnt (by norm_num)
    have h2 : (2 ^ (t + 1)) ^ 4 = 2 ^ (4 * t + 4) := by rw [← pow_mul]; ring_nf
    have h3 : 2 ^ (4 * t + 5) = 2 * 2 ^ (4 * t + 4) := by ring
    omega
  have hBlo : 2 ^ (n - (4 * t + 5)) ≤ B := by
    calc 2 ^ (n - (4 * t + 5)) = 2 ^ n / 2 ^ (4 * t + 5) :=
          (Nat.pow_div (by omega) (by norm_num)).symm
      _ ≤ N / 2 ^ (4 * t + 5) := Nat.div_le_div_right h2n
      _ ≤ N / (2 * n ^ 4) := Nat.div_le_div_left hden (by positivity)
  set b := Nat.log 2 B with hb
  have hbm : n - (4 * t + 5) ≤ b := by rw [hb]; exact Nat.le_log_of_pow_le (by norm_num) hBlo
  have hB0 : B ≠ 0 := by
    have : 1 ≤ 2 ^ (n - (4 * t + 5)) := Nat.one_le_two_pow
    omega
  have h2b : 2 ^ b ≤ B := Nat.pow_log_le_self 2 hB0
  have hbn : b ≤ n := by
    rw [hb, hn]; exact Nat.log_mono_right (Nat.div_le_self _ _)
  have h24 : 24 ≤ (16 * t + 24) * K := by nlinarith
  have hb1 : 1 ≤ b := by omega
  have hsub : (Finset.Ioc B N).filter Nat.Prime ⊆
      (Finset.Ico (2 ^ b) (2 ^ (b + (n + 1 - b)))).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico] at hp ⊢
    have : b + (n + 1 - b) = n + 1 := by omega
    rw [this]
    exact ⟨⟨by omega, by omega⟩, hp.2⟩
  have hmono : ∑ p ∈ (Finset.Ioc B N).filter Nat.Prime, (1 : ℝ) / p ≤
      ∑ p ∈ (Finset.Ico (2 ^ b) (2 ^ (b + (n + 1 - b)))).filter Nat.Prime, (1 : ℝ) / p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hdy := E786.tp_dyadic_range_recip b hb1 (n + 1 - b)
  -- arithmetic: 4 (n+1-b) / b ≤ 1/K < η
  have hL : n + 1 - b ≤ 4 * t + 6 := by omega
  have hbK : (16 * t + 24) * K ≤ b := by omega
  have hLR : ((n + 1 - b : ℕ) : ℝ) ≤ 4 * t + 6 := by exact_mod_cast hL
  have hbKR : (16 * (t : ℝ) + 24) * K ≤ b := by exact_mod_cast hbK
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb1
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hfin : 4 * ((n + 1 - b : ℕ) : ℝ) / b ≤ 1 / K := by
    rw [div_le_div_iff₀ hbR (by linarith)]
    nlinarith
  have hKη : 1 / (K : ℝ) ≤ η := by
    rw [div_le_iff₀ (by linarith)]
    rw [div_lt_iff₀ hη] at hK
    linarith
  linarith
