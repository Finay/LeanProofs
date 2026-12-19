import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Real

/-- Chebyshev in one dyadic block: `m · #{p ∈ [2^m, 2^{m+1})} ≤ 2^{m+2}`. -/
lemma E786.cw_dyadic_prime_count (m : ℕ) :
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

lemma E786.cw_dyadic_prime_recip (m : ℕ) (hm : 1 ≤ m) :
    ∑ p ∈ (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime, (1 : ℝ) / p ≤ 4 / m := by
  set B := (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime
  have hc := E786.cw_dyadic_prime_count m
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

lemma E786.cw_dyadic_range_recip (k : ℕ) (hk : 1 ≤ k) (L : ℕ) :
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
    have hb := E786.cw_dyadic_prime_recip (k + L) (by omega)
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have h4 : (4 : ℝ) / ((k + L : ℕ) : ℝ) ≤ 4 / k := by
      apply div_le_div_of_nonneg_left (by norm_num) hkR
      exact_mod_cast (by omega : k ≤ k + L)
    calc _ ≤ 4 * (L : ℝ) / k + 4 / (k : ℝ) := add_le_add ih (le_trans hb h4)
      _ = 4 * ((L + 1 : ℕ) : ℝ) / k := by push_cast; ring

/-- `θ(4P) = θ(P) + ∑_{P<p≤4P} log p`. -/
lemma E786.cw_theta_split (P : ℕ) :
    Chebyshev.theta ((4 * P : ℕ) : ℝ) = Chebyshev.theta (P : ℝ) +
      ∑ p ∈ (Finset.Ioc P (4 * P)).filter Nat.Prime, Real.log p := by
  simp only [Chebyshev.theta, Nat.floor_natCast]
  rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le P) (by omega : P ≤ 4 * P),
    Finset.filter_union, Finset.sum_union]
  exact Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)

lemma E786.cw_pow_ge (k : ℕ) (hk : 16 ≤ k) : 25 * (k + 3) ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [h2]
    nlinarith

theorem CGSol.S_E786_cheb_window.solution (P : ℕ) (hP : 2 ^ 16 ≤ P) :
    1 / (5 * (Nat.log 2 P : ℝ)) ≤
        ∑ p ∈ (Finset.Ioc P (4 * P)).filter Nat.Prime, (1 : ℝ) / p ∧
      ∑ p ∈ (Finset.Ioc P (4 * P)).filter Nat.Prime, (1 : ℝ) / p ≤ 12 / (Nat.log 2 P : ℝ) := by
  set k := Nat.log 2 P with hkdef
  have hk : 16 ≤ k := by
    rw [hkdef]; exact Nat.le_log_of_pow_le (by norm_num) hP
  have hlo : 2 ^ k ≤ P := Nat.pow_log_le_self 2 (by omega)
  have hhi : P < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) P
  have hkR : (16 : ℝ) ≤ k := by exact_mod_cast hk
  set S := (Finset.Ioc P (4 * P)).filter Nat.Prime with hSdef
  constructor
  · -- lower bound via Chebyshev's θ
    have hPpos : (0 : ℝ) < P := by
      have : 0 < P := by omega
      exact_mod_cast this
    have hP1 : (1 : ℝ) ≤ P := by
      have : 1 ≤ P := by omega
      exact_mod_cast this
    have h4P : 4 * P + 1 ≤ 2 ^ (k + 3) := by
      have : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by ring
      omega
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    -- log (4P+1) ≤ (k+3) log 2, and log (4P) ≤ (k+3) log 2
    have hL1 : Real.log ((4 * P : ℕ) + 1 : ℝ) ≤ (k + 3) * Real.log 2 := by
      have : (((4 * P : ℕ) : ℝ) + 1) ≤ (2 : ℝ) ^ (k + 3) := by exact_mod_cast h4P
      calc Real.log ((4 * P : ℕ) + 1 : ℝ) ≤ Real.log ((2 : ℝ) ^ (k + 3)) :=
            Real.log_le_log (by positivity) this
        _ = (k + 3) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
    have hL2 : Real.log ((4 * P : ℕ) : ℝ) ≤ (k + 3) * Real.log 2 := by
      have hpos : (0 : ℝ) < ((4 * P : ℕ) : ℝ) := by push_cast; linarith
      calc Real.log ((4 * P : ℕ) : ℝ) ≤ Real.log ((4 * P : ℕ) + 1 : ℝ) :=
            Real.log_le_log hpos (by linarith)
        _ ≤ _ := hL1
    have hL2pos : 0 < Real.log ((4 * P : ℕ) : ℝ) := by
      apply Real.log_pos; push_cast; linarith
    -- √P ≥ 5(k+3)
    have hsq : (5 * ((k : ℝ) + 3)) ≤ Real.sqrt P := by
      apply Real.le_sqrt_of_sq_le
      have h := E786.cw_pow_ge k hk
      have h' : ((25 * (k + 3) ^ 2 : ℕ) : ℝ) ≤ (P : ℝ) := by exact_mod_cast le_trans h hlo
      push_cast at h'
      nlinarith
    have hsqrt4 : Real.sqrt ((4 * P : ℕ) : ℝ) = 2 * Real.sqrt P := by
      push_cast
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    -- θ bounds
    have hθ4 := Chebyshev.theta_ge (4 * P)
    have hθ1 := Chebyshev.theta_le_log4_mul_x (x := (P : ℝ)) hPpos.le
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hsplit := E786.cw_theta_split P
    have hsqP0 : 0 ≤ Real.sqrt P := Real.sqrt_nonneg _
    -- the window carries at least P log 2 of θ-mass
    have hmass : (P : ℝ) * Real.log 2 ≤ ∑ p ∈ S, Real.log p := by
      rw [hsqrt4] at hθ4
      have e1 : Real.log ((4 * P : ℕ) : ℝ) * (2 * Real.sqrt P) ≤
          (k + 3) * Real.log 2 * (2 * Real.sqrt P) :=
        mul_le_mul_of_nonneg_right hL2 (by positivity)
      have e2 : ((k : ℝ) + 3) * (1 + 4 * Real.sqrt P) ≤ P := by
        have : (Real.sqrt P) ^ 2 = P := Real.sq_sqrt hPpos.le
        nlinarith
      have e3 : ((k : ℝ) + 3) * (1 + 4 * Real.sqrt P) * Real.log 2 ≤ P * Real.log 2 :=
        mul_le_mul_of_nonneg_right e2 hlog2.le
      push_cast at hθ4 hsplit hL1 e1
      nlinarith
    -- termwise: 1/p ≥ log p / (4P log(4P))
    have hterm : ∀ p ∈ S, Real.log p / ((4 * P : ℕ) * Real.log ((4 * P : ℕ) : ℝ)) ≤ (1 : ℝ) / p := by
      intro p hp
      simp only [hSdef, Finset.mem_filter, Finset.mem_Ioc] at hp
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.2.one_lt
      have hp4 : (p : ℝ) ≤ ((4 * P : ℕ) : ℝ) := by exact_mod_cast hp.1.2
      have hlp : 0 ≤ Real.log p := Real.log_nonneg hp1.le
      have hlp4 : Real.log p ≤ Real.log ((4 * P : ℕ) : ℝ) := Real.log_le_log (by linarith) hp4
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      calc Real.log p * p ≤ Real.log ((4 * P : ℕ) : ℝ) * ((4 * P : ℕ) : ℝ) :=
            mul_le_mul hlp4 hp4 (by linarith) hL2pos.le
        _ = 1 * (((4 * P : ℕ) : ℝ) * Real.log ((4 * P : ℕ) : ℝ)) := by ring
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.sum_div] at hsum
    have hden : (0 : ℝ) < ((4 * P : ℕ) : ℝ) * Real.log ((4 * P : ℕ) : ℝ) := by positivity
    have hden' : ((4 * P : ℕ) : ℝ) * Real.log ((4 * P : ℕ) : ℝ) ≤
        4 * P * ((k + 3) * Real.log 2) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (by push_cast at hL2; exact hL2) (by positivity)
    calc 1 / (5 * (k : ℝ)) ≤ (P * Real.log 2) / (4 * P * ((k + 3) * Real.log 2)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (4 : ℝ) * (k + 3) ≤ 5 * k := by linarith
          have hPl : 0 < (P : ℝ) * Real.log 2 := by positivity
          nlinarith
      _ ≤ (∑ p ∈ S, Real.log p) / (((4 * P : ℕ) : ℝ) * Real.log ((4 * P : ℕ) : ℝ)) := by
          apply div_le_div₀ (by positivity) hmass hden hden'
      _ ≤ _ := hsum
  · -- upper bound via dyadic blocks
    have hsub : S ⊆ (Finset.Ico (2 ^ k) (2 ^ (k + 3))).filter Nat.Prime := by
      intro p hp
      simp only [hSdef, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico] at hp ⊢
      have : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by ring
      exact ⟨⟨by omega, by omega⟩, hp.2⟩
    calc _ ≤ ∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 3))).filter Nat.Prime, (1 : ℝ) / p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 4 * ((3 : ℕ) : ℝ) / k := E786.cw_dyadic_range_recip k (by omega) 3
      _ = 12 / k := by norm_num
