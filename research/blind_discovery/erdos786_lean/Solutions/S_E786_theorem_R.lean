import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Prime.Basic
import Definitions.Def_E786_DisproofDefs
import Theorems.Thm_E786_cheb_window
import Theorems.Thm_E786_pair_mass
import Theorems.Thm_E786_zstar_step
import Theorems.Thm_E786_bad_pairs
import Theorems.Thm_E786_bad_mass
import Theorems.Thm_E786_prime_overlap

open Classical
open E786

/-! Theorem R (note #15 Steps 1-6), proof by agent-5 (R_main.lean, R2_windows.lean),
assembled against the proved cards. -/

theorem L3_cheb_window : ∃ c₀ C₀ : ℝ, ∃ P₀ : ℕ, 0 < c₀ ∧ ∀ P : ℕ, P₀ ≤ P →
    c₀ / (Nat.log 2 P) ≤ ∑ p ∈ (Finset.Ioc P (4 * P)).filter Nat.Prime, (1 : ℝ) / p ∧
    ∑ p ∈ (Finset.Ioc P (4 * P)).filter Nat.Prime, (1 : ℝ) / p ≤ C₀ / (Nat.log 2 P) := by
  refine ⟨1/5, 12, 2^16, by norm_num, fun P hP => ?_⟩
  obtain ⟨h1, h2⟩ := E786.cheb_window P hP
  refine ⟨?_, h2⟩
  have : (1:ℝ)/5 / (Nat.log 2 P : ℝ) = 1 / (5 * (Nat.log 2 P : ℝ)) := by
    rw [div_div]
  rw [this]; exact h1

theorem L4a_pair_mass : ∃ c : ℝ, ∃ P : ℕ, 0 < c ∧ ∀ p : ℕ, P ≤ p →
    c / (Nat.log 2 p) ≤ ∑ w ∈ E786.pairFamily p, (1 : ℝ) / (w.1 * w.2) := by
  refine ⟨1/300, 2^120, by norm_num, fun p hp => ?_⟩
  have h := E786.pair_mass p hp
  have : (1:ℝ)/300 / (Nat.log 2 p : ℝ) = 1 / (300 * (Nat.log 2 p : ℝ)) := by
    rw [div_div]
  rw [this]; exact h

theorem L4b_step (A : Finset ℕ) (N M κ p q r : ℕ) (hp : 2 ^ 20 ≤ p) (hpM : 2 * p ≤ M)
    (hq3 : p < q ^ 3) (hq2 : 4 * q ^ 2 ≤ p) (hr1 : p < 2 * q * r) (hr2 : q * r ≤ 2 * p)
    (hpg : Good 4 A N p) (hqZ : InZstar A N M κ q) (hrZ : InZstar A N M κ r)
    (hqr : Good 4 A N (q * r)) : InZstar A N M κ p :=
  E786.zstar_step A N M κ p q r hp hpM hq3 hq2 hr1 hr2 hpg hqZ hrZ hqr

theorem L2a_bad_mass (A : Finset ℕ) (N : ℕ) (ε B : ℝ) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hE : ((Finset.Icc 1 N \ A).card : ℝ) ≤ ε * N)
    (F : Finset ℕ) (hF0 : ∀ f ∈ F, 0 < f) (hbad : ∀ f ∈ F, ¬ Good 4 A N f)
    (hlcm : ∑ f ∈ F, ∑ g ∈ F, (1 : ℝ) / (Nat.lcm f g) ≤
      B * (∑ f ∈ F, (1 : ℝ) / f) + (∑ f ∈ F, (1 : ℝ) / f) ^ 2) :
    (1 / 16 - ε) * (∑ f ∈ F, (1 : ℝ) / f) ≤ ε * B :=
  E786.bad_mass A N ε B hε hB hE F hF0 hbad hlcm

theorem L2c_prime_overlap (F : Finset ℕ) (hF : ∀ f ∈ F, f.Prime) :
    ∑ f ∈ F, ∑ g ∈ F, (1 : ℝ) / (Nat.lcm f g) ≤
      1 * (∑ f ∈ F, (1 : ℝ) / f) + (∑ f ∈ F, (1 : ℝ) / f) ^ 2 := E786.prime_overlap F hF

/-- Any set of primes inside `(B, 16B]` has `1/p`-mass `≤ C/log₂ B`. -/
theorem window16 : ∃ C : ℝ, ∃ P : ℕ, 0 ≤ C ∧ ∀ B : ℕ, P ≤ B → ∀ U : Finset ℕ,
    (∀ s ∈ U, s.Prime ∧ B < s ∧ s ≤ 16 * B) →
    ∑ s ∈ U, (1 : ℝ) / s ≤ C / (Nat.log 2 B) := by
  obtain ⟨c₀, C₀, P₀, _, hW⟩ := L3_cheb_window
  have hC₀ : 0 ≤ C₀ := by
    have h := (hW (max P₀ 2) (le_max_left _ _)).2
    have h0 : (0 : ℝ) ≤ ∑ p ∈ (Finset.Ioc (max P₀ 2) (4 * max P₀ 2)).filter Nat.Prime,
        (1 : ℝ) / p := Finset.sum_nonneg (fun p _ => by positivity)
    have hK : (0 : ℝ) < Nat.log 2 (max P₀ 2) := by
      have : 1 ≤ Nat.log 2 (max P₀ 2) :=
        Nat.le_log_of_pow_le (by norm_num) (by simpa using le_max_right P₀ 2)
      exact_mod_cast this
    have h1 : 0 ≤ C₀ / Nat.log 2 (max P₀ 2) := le_trans h0 h
    have := mul_nonneg h1 hK.le
    rwa [div_mul_cancel₀ _ hK.ne'] at this
  refine ⟨2 * C₀, max P₀ 2, by positivity, ?_⟩
  intro B hB U hU
  have hBP : P₀ ≤ B := le_of_max_le_left hB
  have hB2 : 2 ≤ B := le_of_max_le_right hB
  have hK : (0 : ℝ) < Nat.log 2 B := by
    have : 1 ≤ Nat.log 2 B := Nat.le_log_of_pow_le (by norm_num) (by simpa using hB2)
    exact_mod_cast this
  have hsub : U ⊆ (Finset.Ioc B (4 * B)).filter Nat.Prime ∪
      (Finset.Ioc (4 * B) (4 * (4 * B))).filter Nat.Prime := by
    intro s hs
    obtain ⟨hp, h1, h2⟩ := hU s hs
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioc]
    by_cases h : s ≤ 4 * B
    · left; exact ⟨⟨h1, h⟩, hp⟩
    · right; exact ⟨⟨by omega, by omega⟩, hp⟩
  set U1 := (Finset.Ioc B (4 * B)).filter Nat.Prime with hU1
  set U2 := (Finset.Ioc (4 * B) (4 * (4 * B))).filter Nat.Prime with hU2
  have h1 : ∑ s ∈ U, (1 : ℝ) / s ≤ ∑ s ∈ U1 ∪ U2, (1 : ℝ) / s :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => by positivity)
  have h2 : ∑ s ∈ U1 ∪ U2, (1 : ℝ) / s ≤ ∑ s ∈ U1, (1 : ℝ) / s + ∑ s ∈ U2, (1 : ℝ) / s := by
    rw [← Finset.sum_union_inter]
    have : (0 : ℝ) ≤ ∑ s ∈ U1 ∩ U2, (1 : ℝ) / s := Finset.sum_nonneg (fun s _ => by positivity)
    linarith
  have h3 := (hW B hBP).2
  have h4 := (hW (4 * B) (by omega)).2
  have hlog : (Nat.log 2 B : ℝ) ≤ Nat.log 2 (4 * B) := by
    exact_mod_cast Nat.log_mono_right (by omega)
  have h5 : C₀ / (Nat.log 2 (4 * B) : ℝ) ≤ C₀ / Nat.log 2 B :=
    div_le_div_of_nonneg_left hC₀ hK hlog
  have : 2 * C₀ / (Nat.log 2 B : ℝ) = C₀ / Nat.log 2 B + C₀ / Nat.log 2 B := by ring
  rw [this]
  linarith

/-- If `3 log₂ B ≥ log₂ p` then `C / log₂ B ≤ 3C / log₂ p` (and the variant with 4). -/
theorem div_log_le (C : ℝ) (hC : 0 ≤ C) (B p m : ℕ) (hB : 1 ≤ Nat.log 2 B)
    (hp : 1 ≤ Nat.log 2 p) (h : Nat.log 2 p ≤ m * Nat.log 2 B) :
    C / (Nat.log 2 B) ≤ (m * C) / (Nat.log 2 p) := by
  have hBR : (0 : ℝ) < Nat.log 2 B := by exact_mod_cast hB
  have hpR : (0 : ℝ) < Nat.log 2 p := by exact_mod_cast hp
  have hR : (Nat.log 2 p : ℝ) ≤ m * Nat.log 2 B := by exact_mod_cast h
  rw [div_le_div_iff₀ hBR hpR]
  nlinarith

/-- Step 5(a) window sum: pairs of `W_p` whose `q` lies in `X`. -/
theorem R2a_qrole : ∃ C : ℝ, ∃ P : ℕ, 0 ≤ C ∧ ∀ p : ℕ, P ≤ p → ∀ X : Finset ℕ,
    ∑ w ∈ (E786.pairFamily p).filter (fun w => w.1 ∈ X), (1 : ℝ) / (w.1 * w.2) ≤
      C / (Nat.log 2 p) * ∑ q ∈ X.filter (fun q => q < p), (1 : ℝ) / q := by
  obtain ⟨Cw, Pw, hCw, hW⟩ := window16
  refine ⟨3 * Cw, max (2 ^ 12) (Pw ^ 3), by positivity, ?_⟩
  intro p hp X
  have hp12 : 2 ^ 12 ≤ p := le_of_max_le_left hp
  have hpW : Pw ^ 3 ≤ p := le_of_max_le_right hp
  have hL : 12 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by norm_num) hp12
  have hp0 : p ≠ 0 := by
    have : 1 ≤ 2 ^ 12 := Nat.one_le_two_pow
    omega
  have hpL : 2 ^ (Nat.log 2 p) ≤ p := Nat.pow_log_le_self 2 hp0
  set t : ℕ → Finset ℕ := fun q => (Finset.range (2 * p + 1)).filter
    (fun r => q.Prime ∧ r.Prime ∧ p < q ^ 3 ∧ 4 * q ^ 2 ≤ p ∧ p < 2 * q * r ∧ q * r ≤ 2 * p)
    with ht
  have hsplit : ∑ w ∈ (E786.pairFamily p).filter (fun w => w.1 ∈ X), (1 : ℝ) / (w.1 * w.2) =
      ∑ q ∈ X.filter (fun q => q < p), ∑ r ∈ t q, (1 : ℝ) / (q * r) := by
    apply Finset.sum_finset_product
    intro w
    simp only [E786.pairFamily, ht, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    tauto
  rw [hsplit, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  have hfac : ∑ r ∈ t q, (1 : ℝ) / (q * r) = 1 / (q : ℝ) * ∑ r ∈ t q, (1 : ℝ) / r := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [one_div_mul_one_div]
  rw [hfac, mul_comm (3 * Cw / _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases Finset.eq_empty_or_nonempty (t q) with he | ⟨r0, hr0⟩
  · rw [he, Finset.sum_empty]; positivity
  · have hr0' := hr0
    simp only [ht, Finset.mem_filter] at hr0'
    obtain ⟨_, hqp, _, hq3, hq2, _, _⟩ := hr0'
    have hq0 : 0 < q := hqp.pos
    set B := p / (2 * q) with hB
    have hBq : 2 * q ≤ B := by
      rw [hB, Nat.le_div_iff_mul_le (by omega)]
      nlinarith
    have hBs : p < 2 * q * (B + 1) := by
      rw [hB]; exact Nat.lt_mul_div_succ p (by omega)
    have hqW : Pw ≤ q := by
      by_contra h
      push_neg at h
      have : q ^ 3 < Pw ^ 3 := Nat.pow_lt_pow_left h (by norm_num)
      omega
    have hBW : Pw ≤ B := by omega
    have hB2 : 2 ≤ B := by
      have : 2 ≤ q := hqp.two_le
      omega
    have hwin : ∀ r ∈ t q, r.Prime ∧ B < r ∧ r ≤ 16 * B := by
      intro r hr
      simp only [ht, Finset.mem_filter] at hr
      obtain ⟨_, _, hrp, _, _, h1, h2⟩ := hr
      refine ⟨hrp, ?_, ?_⟩
      · rw [hB]
        exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by nlinarith)
      · have : q * r < q * (4 * B + 4) := by nlinarith
        have := Nat.lt_of_mul_lt_mul_left this
        omega
    have h1 := hW B hBW (t q) hwin
    -- log₂ p ≤ 3 log₂ B
    set k := Nat.log 2 B with hk
    have hk1 : 1 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by simpa using hB2)
    have hBk : B + 1 ≤ 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) B
    have hsq : p < (B + 1) * (B + 1) := by nlinarith
    have hexp : Nat.log 2 p < 2 * k + 2 := by
      have : 2 ^ (Nat.log 2 p) < 2 ^ (2 * k + 2) := by
        calc 2 ^ (Nat.log 2 p) ≤ p := hpL
          _ < (B + 1) * (B + 1) := hsq
          _ ≤ 2 ^ (k + 1) * 2 ^ (k + 1) := Nat.mul_le_mul hBk hBk
          _ = 2 ^ (2 * k + 2) := by ring
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
    have h2 := div_log_le Cw hCw B p 3 hk1 (by omega) (by omega)
    push_cast at h2
    linarith

/-- Step 5(b) window sum: pairs of `W_p` whose `r` lies in `X`. -/
theorem R2b_rrole : ∃ C : ℝ, ∃ P : ℕ, 0 ≤ C ∧ ∀ p : ℕ, P ≤ p → ∀ X : Finset ℕ,
    ∑ w ∈ (E786.pairFamily p).filter (fun w => w.2 ∈ X), (1 : ℝ) / (w.1 * w.2) ≤
      C / (Nat.log 2 p) * ∑ r ∈ X.filter (fun r => r < p), (1 : ℝ) / r := by
  obtain ⟨Cw, Pw, hCw, hW⟩ := window16
  refine ⟨4 * Cw, max (2 ^ 40) ((4 * (Pw + 1)) ^ 3), by positivity, ?_⟩
  intro p hp X
  have hp40 : 2 ^ 40 ≤ p := le_of_max_le_left hp
  have hpW : (4 * (Pw + 1)) ^ 3 ≤ p := le_of_max_le_right hp
  have hL : 40 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by norm_num) hp40
  have hp0 : p ≠ 0 := by
    have : 1 ≤ 2 ^ 40 := Nat.one_le_two_pow
    omega
  have hpL : 2 ^ (Nat.log 2 p) ≤ p := Nat.pow_log_le_self 2 hp0
  set t : ℕ → Finset ℕ := fun r => (Finset.range p).filter
    (fun q => q.Prime ∧ r.Prime ∧ p < q ^ 3 ∧ 4 * q ^ 2 ≤ p ∧ p < 2 * q * r ∧ q * r ≤ 2 * p)
    with ht
  have hsplit : ∑ w ∈ (E786.pairFamily p).filter (fun w => w.2 ∈ X), (1 : ℝ) / (w.1 * w.2) =
      ∑ r ∈ X.filter (fun r => r < p), ∑ q ∈ t r, (1 : ℝ) / (q * r) := by
    apply Finset.sum_finset_product_right
    intro w
    simp only [E786.pairFamily, ht, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, hq, hr, h3, h4, h5, h6⟩, hX⟩
      have hq3 : 3 ≤ w.1 := by
        rcases Nat.lt_or_ge w.1 3 with h | h
        · have : w.1 ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left (by omega) 3
          omega
        · exact h
      have : w.2 < p := by nlinarith
      exact ⟨⟨hX, this⟩, h1, hq, hr, h3, h4, h5, h6⟩
    · rintro ⟨⟨hX, hlt⟩, h1, hq, hr, h3, h4, h5, h6⟩
      exact ⟨⟨⟨h1, by omega⟩, hq, hr, h3, h4, h5, h6⟩, hX⟩
  rw [hsplit, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  have hfac : ∑ q ∈ t r, (1 : ℝ) / (q * r) = 1 / (r : ℝ) * ∑ q ∈ t r, (1 : ℝ) / q := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [one_div_mul_one_div, mul_comm (r : ℝ)]
  rw [hfac, mul_comm (4 * Cw / _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases Finset.eq_empty_or_nonempty (t r) with he | ⟨q0, hq0⟩
  · rw [he, Finset.sum_empty]; positivity
  · have hq0' := hq0
    simp only [ht, Finset.mem_filter] at hq0'
    obtain ⟨_, hq0p, hrp, hq03, _, h05, h06⟩ := hq0'
    have hr0 : 0 < r := hrp.pos
    set B := r |> fun r => p / (2 * r) with hB
    have hBs : p < 2 * r * (B + 1) := by
      rw [hB]; exact Nat.lt_mul_div_succ p (by omega)
    have hqB : q0 < 4 * (B + 1) := by
      have : q0 * r < 4 * (B + 1) * r := by nlinarith
      exact Nat.lt_of_mul_lt_mul_right this
    have hpB : p < (4 * (B + 1)) ^ 3 := by
      have : q0 ^ 3 < (4 * (B + 1)) ^ 3 := Nat.pow_lt_pow_left hqB (by norm_num)
      omega
    have hBW : Pw ≤ B := by
      by_contra h
      push_neg at h
      have : (4 * (B + 1)) ^ 3 ≤ (4 * (Pw + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    -- log₂ p ≤ 4 log₂ B
    set k := Nat.log 2 B with hk
    have hB1 : B + 1 ≤ 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) B
    have hexp : Nat.log 2 p < 3 * k + 9 := by
      have : 2 ^ (Nat.log 2 p) < 2 ^ (3 * k + 9) := by
        calc 2 ^ (Nat.log 2 p) ≤ p := hpL
          _ < (4 * (B + 1)) ^ 3 := hpB
          _ ≤ (4 * 2 ^ (k + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          _ = 2 ^ (3 * k + 9) := by ring
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
    have hk8 : 8 ≤ k := by omega
    have hB2 : 2 ≤ B := by
      have : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk8
      have : 2 ^ k ≤ B := Nat.pow_log_le_self 2 (by
        intro h0; rw [h0] at hk; simp at hk; omega)
      omega
    have hwin : ∀ q ∈ t r, q.Prime ∧ B < q ∧ q ≤ 16 * B := by
      intro q hq
      simp only [ht, Finset.mem_filter] at hq
      obtain ⟨_, hqp, _, _, _, h1, h2⟩ := hq
      refine ⟨hqp, ?_, ?_⟩
      · rw [hB]
        exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by nlinarith)
      · have : q * r < (4 * B + 4) * r := by nlinarith
        have := Nat.lt_of_mul_lt_mul_right this
        omega
    have h1 := hW B hBW (t r) hwin
    have h2 := div_log_le Cw hCw B p 4 (by omega) (by omega) (by omega)
    push_cast at h2
    linarith
/-! ## L4.1: small integers are in `Z*` -/

theorem good_small (A : Finset ℕ) (N k : ℕ) (ε : ℝ)
    (hE : ((Finset.Icc 1 N \ A).card : ℝ) ≤ ε * N) (hk : 4 * (k : ℝ) * ε ≤ 1) :
    Good 4 A N k := by
  unfold Good defect
  have h1 : ((Finset.Icc 1 N \ A).filter (fun n => k ∣ n)).card ≤ (Finset.Icc 1 N \ A).card :=
    Finset.card_filter_le _ _
  have h1R : (((Finset.Icc 1 N \ A).filter (fun n => k ∣ n)).card : ℝ) ≤
      (Finset.Icc 1 N \ A).card := by exact_mod_cast h1
  have hN : (0 : ℝ) ≤ N := by positivity
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have : ((4 * k * ((Finset.Icc 1 N \ A).filter (fun n => k ∣ n)).card : ℕ) : ℝ) ≤ N := by
    push_cast
    calc 4 * (k : ℝ) * (((Finset.Icc 1 N \ A).filter (fun n => k ∣ n)).card : ℝ)
        ≤ 4 * k * (ε * N) := by
          apply mul_le_mul_of_nonneg_left (le_trans h1R hE) (by positivity)
      _ = (4 * k * ε) * N := by ring
      _ ≤ 1 * N := mul_le_mul_of_nonneg_right hk hN
      _ = N := one_mul _
  exact_mod_cast this

theorem chain_small (A : Finset ℕ) (N M : ℕ) (ε : ℝ)
    (hE : ((Finset.Icc 1 N \ A).card : ℝ) ≤ ε * N) (hε : 0 < ε) :
    ∀ m : ℕ, 1 ≤ m → m ≤ M → 4 * (m : ℝ) * ε ≤ 1 →
      ∃ l : List (ℕ × ℕ), l.length + 1 = m ∧ (∀ e ∈ l, Edge A N M e.1 e.2) ∧
        (m : ℚ) = (l.map fun e => (e.1 : ℚ) / e.2).prod := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hmM hm
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      exact ⟨[], rfl, by simp, by simp⟩
    · have hm' : 4 * (m : ℝ) * ε ≤ 1 := by
        have : (m : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.le_succ m
        nlinarith
      obtain ⟨l, hl, he, hp⟩ := ih hpos (by omega) hm'
      refine ⟨l ++ [(m + 1, m)], by simp [hl], ?_, ?_⟩
      · intro e hmem
        rcases List.mem_append.1 hmem with h | h
        · exact he e h
        · rw [List.mem_singleton] at h
          subst h
          exact ⟨by omega, hpos, hmM, by omega, by omega, by omega,
            good_small A N (m + 1) ε hE hm, good_small A N m ε hE hm'⟩
      · rw [List.map_append, List.prod_append, ← hp]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have : (m : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
        push_cast
        field_simp

theorem small_in_Zstar (A : Finset ℕ) (N M κ m : ℕ) (ε : ℝ)
    (hE : ((Finset.Icc 1 N \ A).card : ℝ) ≤ ε * N) (hε : 0 < ε) (hκ : 1 ≤ 4 * (κ : ℝ) * ε)
    (hm1 : 1 ≤ m) (hmM : m ≤ M) (hm : 4 * (m : ℝ) * ε ≤ 1) : InZstar A N M κ m := by
  obtain ⟨l, hl, he, hp⟩ := chain_small A N M ε hE hε m hm1 hmM hm
  refine ⟨by omega, hmM, good_small A N m ε hE hm, l, ?_, he, hp⟩
  have hmk : (m : ℝ) ≤ κ := by
    have : 4 * (m : ℝ) * ε ≤ 4 * (κ : ℝ) * ε := le_trans hm hκ
    have h4 : (0 : ℝ) < 4 * ε := by positivity
    nlinarith
  have hmk' : m ≤ κ := by exact_mod_cast hmk
  have : κ ≤ κ * (Nat.log 2 m + 1) ^ 2 := Nat.le_mul_of_pos_right κ (by positivity)
  omega

/-! ## Rloc: Steps 4–5 at one prime `p ∈ Y` -/

theorem Rloc (A : Finset ℕ) (N M κ p : ℕ) (hp : 2 ^ 20 ≤ p) (hpM : 2 * p ≤ M)
    (hpg : Good 4 A N p) (hpZ : ¬ InZstar A N M κ p) :
    ∑ w ∈ pairFamily p, (1 : ℝ) / (w.1 * w.2) ≤
      ∑ w ∈ (pairFamily p).filter (fun w => ¬ Good 4 A N (w.1 * w.2)), (1 : ℝ) / (w.1 * w.2) +
      ∑ w ∈ (pairFamily p).filter
          (fun w => w.1 ∈ (Finset.range p).filter (fun s => s.Prime ∧ ¬ InZstar A N M κ s)),
        (1 : ℝ) / (w.1 * w.2) +
      ∑ w ∈ (pairFamily p).filter
          (fun w => w.2 ∈ (Finset.range p).filter (fun s => s.Prime ∧ ¬ InZstar A N M κ s)),
        (1 : ℝ) / (w.1 * w.2) := by
  set X := (Finset.range p).filter (fun s => s.Prime ∧ ¬ InZstar A N M κ s) with hX
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w hw
  have hw' := hw
  simp only [pairFamily, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hw'
  obtain ⟨⟨h1, h2⟩, hq, hr, h3, h4, h5, h6⟩ := hw'
  have hf : (0 : ℝ) ≤ (1 : ℝ) / (w.1 * w.2) := by positivity
  have hr_lt : w.2 < p := by
    have hq3 : 3 ≤ w.1 := by
      rcases Nat.lt_or_ge w.1 3 with h | h
      · have : w.1 ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left (by omega) 3
        omega
      · exact h
    nlinarith
  by_cases hb : Good 4 A N (w.1 * w.2)
  · by_cases hqZ : InZstar A N M κ w.1
    · by_cases hrZ : InZstar A N M κ w.2
      · exact absurd (L4b_step A N M κ p w.1 w.2 hp hpM h3 h4 h5 h6 hpg hqZ hrZ hb) hpZ
      · have : w.2 ∈ X := by
          rw [hX, Finset.mem_filter, Finset.mem_range]; exact ⟨hr_lt, hr, hrZ⟩
        simp only [this, if_true]
        split_ifs <;> linarith
    · have : w.1 ∈ X := by
        rw [hX, Finset.mem_filter, Finset.mem_range]; exact ⟨h1, hq, hqZ⟩
      simp only [this, if_true]
      split_ifs <;> linarith
  · simp only [hb, not_false_eq_true, if_true]
    split_ifs <;> linarith

/-! ## P1: bad primes have mass `≤ 32 ε` -/

theorem bad_primes (A : Finset ℕ) (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 32)
    (hE : ((Finset.Icc 1 N \ A).card : ℝ) ≤ ε * N)
    (F : Finset ℕ) (hF : ∀ f ∈ F, f.Prime) (hbad : ∀ f ∈ F, ¬ Good 4 A N f) :
    ∑ f ∈ F, (1 : ℝ) / f ≤ 32 * ε := by
  have h := L2a_bad_mass A N ε 1 hε (by norm_num) hE F (fun f hf => (hF f hf).pos) hbad
    (L2c_prime_overlap F hF)
  have hμ : (0 : ℝ) ≤ ∑ f ∈ F, (1 : ℝ) / f := Finset.sum_nonneg (fun f _ => by positivity)
  nlinarith

/-! ## One `log₂`-class of primes sits in one Chebyshev window -/

theorem class_window (C₀ : ℝ) (P₀ : ℕ)
    (hW : ∀ P : ℕ, P₀ ≤ P →
      ∑ p ∈ (Finset.Ioc P (4 * P)).filter Nat.Prime, (1 : ℝ) / p ≤ C₀ / (Nat.log 2 P))
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (k : ℕ) (hk : 1 ≤ k) (hkP : P₀ ≤ 2 ^ (k - 1)) :
    ∑ p ∈ T.filter (fun p => Nat.log 2 p = k), (1 : ℝ) / p ≤ C₀ / ((k - 1 : ℕ) : ℝ) := by
  have hsub : T.filter (fun p => Nat.log 2 p = k) ⊆
      (Finset.Ioc (2 ^ (k - 1)) (4 * 2 ^ (k - 1))).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpT, hpk⟩ := hp
    have hp0 : p ≠ 0 := (hT p hpT).ne_zero
    have h1 : 2 ^ k ≤ p := hpk ▸ Nat.pow_log_le_self 2 hp0
    have h2 : p < 2 ^ (k + 1) := hpk ▸ Nat.lt_pow_succ_log_self (by norm_num) p
    have e1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    have e2 : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
      rw [show 4 = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    rw [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, ?_⟩, hT p hpT⟩
    · have : 0 < 2 ^ (k - 1) := by positivity
      omega
    · omega
  have h : ∑ p ∈ T.filter (fun p => Nat.log 2 p = k), (1 : ℝ) / p ≤
      ∑ p ∈ (Finset.Ioc (2 ^ (k - 1)) (4 * 2 ^ (k - 1))).filter Nat.Prime, (1 : ℝ) / p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
  refine le_trans h ?_
  have := hW _ hkP
  rwa [Nat.log_pow (by norm_num)] at this

/-! ## Separated primes have disjoint pair families -/

theorem sep_bad_sum (A : Finset ℕ) (N : ℕ) (S : Finset ℕ)
    (hsep : ∀ p ∈ S, ∀ p' ∈ S, p < p' → 4 * p < p') :
    ∑ p ∈ S, ∑ w ∈ (pairFamily p).filter (fun w => ¬ Good 4 A N (w.1 * w.2)),
        (1 : ℝ) / (w.1 * w.2) =
      ∑ w ∈ (S.biUnion pairFamily).filter (fun w => ¬ Good 4 A N (w.1 * w.2)),
        (1 : ℝ) / (w.1 * w.2) := by
  rw [Finset.filter_biUnion, Finset.sum_biUnion]
  intro p hp p' hp' hne
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro w hw hw'
  simp only [pairFamily, Finset.mem_filter] at hw hw'
  obtain ⟨⟨_, _, _, _, _, h1, h2⟩, _⟩ := hw
  obtain ⟨⟨_, _, _, _, _, h1', h2'⟩, _⟩ := hw'
  have e : 2 * w.1 * w.2 = 2 * (w.1 * w.2) := by ring
  rw [e] at h1 h1'
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := hsep p hp p' hp' h
    omega
  · have := hsep p' hp' p hp h
    omega

/-! ## L4: Theorem R -/

theorem CGSol.S_E786_theorem_R.solution : ∃ ε₁ K₁ : ℝ, 0 < ε₁ ∧ ∀ (A : Finset ℕ) (N M κ : ℕ) (ε : ℝ),
    0 < ε → ε ≤ ε₁ → A ⊆ Finset.Icc 1 N → M ≤ N →
    ((Finset.Icc 1 N \ A).card : ℝ) ≤ ε * N → 1 ≤ 4 * (κ : ℝ) * ε →
    ∑ p ∈ (Finset.range (M / 2 + 1)).filter
        (fun p => p.Prime ∧ Good 4 A N p ∧ ¬ InZstar A N M κ p), (1 : ℝ) / p ≤ K₁ * ε := by
  obtain ⟨c₀, C₀, P₀, hc₀, hW⟩ := L3_cheb_window
  obtain ⟨c, Pa, hc, hLa⟩ := L4a_pair_mass
  obtain ⟨Ca, PA, hCa, hRa⟩ := R2a_qrole
  obtain ⟨Cb, PB, hCb, hRb⟩ := R2b_rrole
  obtain ⟨Cbad, Pbad, hbad⟩ := bad_pairs
  set C₀' := max C₀ 0 with hC₀'
  set Cbad' := max Cbad 0 with hCbad'
  have hC₀'0 : 0 ≤ C₀' := le_max_right _ _
  have hCbad'0 : 0 ≤ Cbad' := le_max_right _ _
  set Pbig : ℕ := max (2 ^ 20) (max Pa (max PA (max PB (max Pbad (4 * P₀ + 4))))) with hPbig
  set K₁ : ℝ := 12 * C₀' * Cbad' / c with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set ε₁ : ℝ := min (1 / 32) (min (1 / (4 * (Pbig : ℝ)))
    (c / (2 * (Ca + Cb + 1) * (32 + K₁)))) with hε₁
  have hPbigR : (0 : ℝ) < Pbig := by
    have : 0 < Pbig := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    exact_mod_cast this
  refine ⟨ε₁, K₁, ?_, ?_⟩
  · apply lt_min (by norm_num)
    apply lt_min (by positivity)
    positivity
  intro A N M κ ε hε hεε₁ _ _ hE hκ
  have hε32 : ε ≤ 1 / 32 := le_trans hεε₁ (min_le_left _ _)
  have hεP : ε ≤ 1 / (4 * (Pbig : ℝ)) :=
    le_trans hεε₁ (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεc : ε ≤ c / (2 * (Ca + Cb + 1) * (32 + K₁)) :=
    le_trans hεε₁ (le_trans (min_le_right _ _) (min_le_right _ _))
  have hεc' : (Ca + Cb) * ((32 + K₁) * ε) ≤ c / 2 := by
    have hpos : (0 : ℝ) < 2 * (Ca + Cb + 1) * (32 + K₁) := by positivity
    rw [le_div_iff₀ hpos] at hεc
    have h0 : (0 : ℝ) ≤ (32 + K₁) * ε := by positivity
    nlinarith
  -- primes outside `Z*` with `2p ≤ M` are larger than `Pbig`
  have hYbig : ∀ p : ℕ, p.Prime → 2 * p ≤ M → ¬ InZstar A N M κ p → Pbig < p := by
    intro p hp hpM hpZ
    by_contra h
    push_neg at h
    apply hpZ
    apply small_in_Zstar A N M κ p ε hE hε hκ hp.one_lt.le (by omega)
    have : (p : ℝ) ≤ Pbig := by exact_mod_cast h
    rw [le_div_iff₀ (by positivity)] at hεP
    nlinarith
  -- the induction
  have key : ∀ x : ℕ, ∑ p ∈ (Finset.range x).filter
      (fun p => p.Prime ∧ 2 * p ≤ M ∧ Good 4 A N p ∧ ¬ InZstar A N M κ p), (1 : ℝ) / p
        ≤ K₁ * ε := by
    intro x
    induction x with
    | zero => simp; positivity
    | succ x ih =>
      set T := (Finset.range (x + 1)).filter
        (fun p => p.Prime ∧ 2 * p ≤ M ∧ Good 4 A N p ∧ ¬ InZstar A N M κ p) with hT
      have hTprops : ∀ p ∈ T, p < x + 1 ∧ p.Prime ∧ 2 * p ≤ M ∧ Good 4 A N p ∧
          ¬ InZstar A N M κ p ∧ Pbig < p := by
        intro p hp
        rw [hT, Finset.mem_filter, Finset.mem_range] at hp
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2,
          hYbig p hp.2.1 hp.2.2.1 hp.2.2.2.2⟩
      -- η bound
      have heta : ∀ p ∈ T, ∑ s ∈ ((Finset.range p).filter
          (fun s => s.Prime ∧ ¬ InZstar A N M κ s)).filter (fun s => s < p), (1 : ℝ) / s
            ≤ (32 + K₁) * ε := by
        intro p hp
        obtain ⟨hpx, _, hpM, _, _, _⟩ := hTprops p hp
        set Bad := (Finset.range x).filter (fun s => s.Prime ∧ ¬ Good 4 A N s) with hBad
        set Yx := (Finset.range x).filter
          (fun p => p.Prime ∧ 2 * p ≤ M ∧ Good 4 A N p ∧ ¬ InZstar A N M κ p) with hYx
        have hsub : ((Finset.range p).filter
            (fun s => s.Prime ∧ ¬ InZstar A N M κ s)).filter (fun s => s < p) ⊆ Bad ∪ Yx := by
          intro s hs
          simp only [Finset.mem_filter, Finset.mem_range] at hs
          obtain ⟨⟨hsp, hsprime, hsZ⟩, _⟩ := hs
          rw [Finset.mem_union]
          by_cases hg : Good 4 A N s
          · right
            rw [hYx, Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, hsprime, by omega, hg, hsZ⟩
          · left
            rw [hBad, Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, hsprime, hg⟩
        have h1 : ∑ s ∈ ((Finset.range p).filter
            (fun s => s.Prime ∧ ¬ InZstar A N M κ s)).filter (fun s => s < p), (1 : ℝ) / s
              ≤ ∑ s ∈ Bad ∪ Yx, (1 : ℝ) / s :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => by positivity)
        have h2 : ∑ s ∈ Bad ∪ Yx, (1 : ℝ) / s ≤ ∑ s ∈ Bad, (1 : ℝ) / s + ∑ s ∈ Yx, (1 : ℝ) / s := by
          rw [← Finset.sum_union_inter]
          have : (0 : ℝ) ≤ ∑ s ∈ Bad ∩ Yx, (1 : ℝ) / s :=
            Finset.sum_nonneg (fun s _ => by positivity)
          linarith
        have h3 : ∑ s ∈ Bad, (1 : ℝ) / s ≤ 32 * ε := by
          apply bad_primes A N ε hε.le hε32 hE Bad
          · intro s hs; rw [hBad, Finset.mem_filter] at hs; exact hs.2.1
          · intro s hs; rw [hBad, Finset.mem_filter] at hs; exact hs.2.2
        have h4 : ∑ s ∈ Yx, (1 : ℝ) / s ≤ K₁ * ε := ih
        linarith
      -- per-prime bound: `(c/2)/log₂ p ≤ μ(W_p^bad)`
      have hper : ∀ p ∈ T, (c / 2) / (Nat.log 2 p) ≤
          ∑ w ∈ (pairFamily p).filter (fun w => ¬ Good 4 A N (w.1 * w.2)),
            (1 : ℝ) / (w.1 * w.2) := by
        intro p hp
        obtain ⟨_, _, hpM, hpg, hpZ, hpbig⟩ := hTprops p hp
        have hp20 : 2 ^ 20 ≤ p := by have := le_max_left (2 ^ 20) (max Pa (max PA (max PB (max Pbad (4 * P₀ + 4))))); omega
        have hpa : Pa ≤ p := by
          have : Pa ≤ Pbig := le_trans (le_max_left _ _) (le_max_right _ _)
          omega
        have hpA : PA ≤ p := by
          have : PA ≤ Pbig :=
            le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
          omega
        have hpB : PB ≤ p := by
          have : PB ≤ Pbig := le_trans (le_trans (le_trans (le_max_left _ _)
            (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
          omega
        have hL : (0 : ℝ) < Nat.log 2 p := by
          have : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by norm_num) (by
            have : 2 ^ 1 ≤ 2 ^ 20 := by norm_num
            omega)
          exact_mod_cast this
        have h1 := hLa p hpa
        have h2 := Rloc A N M κ p hp20 hpM hpg hpZ
        set X := (Finset.range p).filter (fun s => s.Prime ∧ ¬ InZstar A N M κ s) with hX
        have h3 := hRa p hpA X
        have h4 := hRb p hpB X
        have h5 := heta p hp
        have h6 : Ca / (Nat.log 2 p) * ∑ q ∈ X.filter (fun q => q < p), (1 : ℝ) / q ≤
            Ca / (Nat.log 2 p) * ((32 + K₁) * ε) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
        have h7 : Cb / (Nat.log 2 p) * ∑ q ∈ X.filter (fun q => q < p), (1 : ℝ) / q ≤
            Cb / (Nat.log 2 p) * ((32 + K₁) * ε) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
        have h8 : Ca / (Nat.log 2 p) * ((32 + K₁) * ε) + Cb / (Nat.log 2 p) * ((32 + K₁) * ε)
            ≤ (c / 2) / (Nat.log 2 p) := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
          apply div_le_div_of_nonneg_right _ hL.le
          linarith
        have h9 : c / (Nat.log 2 p) = (c / 2) / (Nat.log 2 p) + (c / 2) / (Nat.log 2 p) := by
          ring
        linarith
      -- classes
      set I := T.image (Nat.log 2) with hI
      have hex : ∀ k ∈ I, ∃ p ∈ T, Nat.log 2 p = k := by
        intro k hk
        rw [hI, Finset.mem_image] at hk
        exact hk
      set g : ℕ → ℕ := fun k => if h : ∃ p ∈ T, Nat.log 2 p = k then h.choose else 0 with hg
      have hgT : ∀ k ∈ I, g k ∈ T ∧ Nat.log 2 (g k) = k := by
        intro k hk
        have h := hex k hk
        simp only [hg, dif_pos h]
        exact h.choose_spec
      have hTprime : ∀ p ∈ T, p.Prime := fun p hp => (hTprops p hp).2.1
      -- μ(T) as a sum over classes
      have hdecomp : ∑ p ∈ T, (1 : ℝ) / p =
          ∑ k ∈ I, ∑ p ∈ T.filter (fun p => Nat.log 2 p = k), (1 : ℝ) / p :=
        (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp) _).symm
      -- each class
      have hclass : ∀ k ∈ I, ∑ p ∈ T.filter (fun p => Nat.log 2 p = k), (1 : ℝ) / p ≤
          (4 * C₀' / c) * ∑ w ∈ (pairFamily (g k)).filter (fun w => ¬ Good 4 A N (w.1 * w.2)),
            (1 : ℝ) / (w.1 * w.2) := by
        intro k hk
        obtain ⟨hgkT, hgk⟩ := hgT k hk
        obtain ⟨_, hpp, _, _, _, hpbig⟩ := hTprops (g k) hgkT
        have hbig4 : 4 * P₀ + 4 ≤ Pbig := le_trans (le_trans (le_trans (le_trans
          (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
          (le_max_right _ _)
        have hk2 : 2 ≤ k := by
          rw [← hgk]
          apply Nat.le_log_of_pow_le (by norm_num)
          have : 2 ^ 20 ≤ Pbig := le_max_left _ _
          have : 2 ^ 2 ≤ 2 ^ 20 := by norm_num
          omega
        have hkP : P₀ ≤ 2 ^ (k - 1) := by
          have h1 : g k < 2 ^ (Nat.log 2 (g k) + 1) :=
            Nat.lt_pow_succ_log_self (by norm_num) (g k)
          rw [hgk] at h1
          have e2 : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
            rw [show 4 = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
          omega
        have hW' : ∀ P : ℕ, P₀ ≤ P →
            ∑ p ∈ (Finset.Ioc P (4 * P)).filter Nat.Prime, (1 : ℝ) / p ≤
              C₀' / (Nat.log 2 P) := by
          intro P hP
          exact le_trans (hW P hP).2 (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
        have h1 := class_window C₀' P₀ hW' T hTprime k (by omega) hkP
        have h2 := hper (g k) hgkT
        rw [hgk] at h2
        have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        have hk1R : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [hk1R] at h1
        have h3 : C₀' / ((k : ℝ) - 1) ≤ 2 * C₀' / k := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
        have h4 : 2 * C₀' / (k : ℝ) = (4 * C₀' / c) * ((c / 2) / k) := by
          field_simp
          ring
        have h5 : (4 * C₀' / c) * ((c / 2) / k) ≤ (4 * C₀' / c) *
            ∑ w ∈ (pairFamily (g k)).filter (fun w => ¬ Good 4 A N (w.1 * w.2)),
              (1 : ℝ) / (w.1 * w.2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith
      -- the bad sums over three residue classes
      have hthree : ∑ k ∈ I, ∑ w ∈ (pairFamily (g k)).filter
          (fun w => ¬ Good 4 A N (w.1 * w.2)), (1 : ℝ) / (w.1 * w.2) ≤ 3 * (Cbad' * ε) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => k % 3) (t := Finset.range 3)
          (fun k _ => Finset.mem_range.2 (Nat.mod_lt k (by norm_num)))]
        have hr : ∀ r ∈ Finset.range 3, ∑ k ∈ I.filter (fun k => k % 3 = r),
            ∑ w ∈ (pairFamily (g k)).filter (fun w => ¬ Good 4 A N (w.1 * w.2)),
              (1 : ℝ) / (w.1 * w.2) ≤ Cbad' * ε := by
          intro r _
          set Ir := I.filter (fun k => k % 3 = r) with hIr
          have hinj : Set.InjOn g Ir := by
            intro k hk k' hk' h
            have hk2 : k ∈ I := (Finset.mem_filter.1 hk).1
            have hk2' : k' ∈ I := (Finset.mem_filter.1 hk').1
            rw [← (hgT k hk2).2, ← (hgT k' hk2').2]
            rw [h]
          rw [← Finset.sum_image (f := fun p => ∑ w ∈ (pairFamily p).filter
            (fun w => ¬ Good 4 A N (w.1 * w.2)), (1 : ℝ) / (w.1 * w.2)) hinj]
          have hsep : ∀ p ∈ Ir.image g, ∀ p' ∈ Ir.image g, p < p' → 4 * p < p' := by
            intro p hp p' hp' hlt
            rw [Finset.mem_image] at hp hp'
            obtain ⟨k, hk, rfl⟩ := hp
            obtain ⟨k', hk', rfl⟩ := hp'
            rw [hIr, Finset.mem_filter] at hk hk'
            obtain ⟨hgkT, hgk⟩ := hgT k hk.1
            obtain ⟨hgkT', hgk'⟩ := hgT k' hk'.1
            have hne : k ≠ k' := by
              intro h; rw [h] at hlt; exact lt_irrefl _ hlt
            have hle : k ≤ k' := by
              rw [← hgk, ← hgk']; exact Nat.log_mono_right hlt.le
            have h3 : k + 3 ≤ k' := by omega
            have hp0 : g k' ≠ 0 := (hTprime _ hgkT').ne_zero
            have a1 : g k < 2 ^ (Nat.log 2 (g k) + 1) :=
              Nat.lt_pow_succ_log_self (by norm_num) (g k)
            rw [hgk] at a1
            have a2 : 2 ^ (Nat.log 2 (g k')) ≤ g k' := Nat.pow_log_le_self 2 hp0
            rw [hgk'] at a2
            have a3 : 2 ^ (k + 3) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) h3
            have e : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by ring
            omega
          rw [sep_bad_sum A N (Ir.image g) hsep]
          have hSprime : ∀ p ∈ Ir.image g, p.Prime ∧ Pbad ≤ p := by
            intro p hp
            rw [Finset.mem_image] at hp
            obtain ⟨k, hk, rfl⟩ := hp
            have hkI : k ∈ I := (Finset.mem_filter.1 hk).1
            obtain ⟨hgkT, _⟩ := hgT k hkI
            obtain ⟨_, hpp, _, _, _, hpbig⟩ := hTprops (g k) hgkT
            refine ⟨hpp, ?_⟩
            have : Pbad ≤ Pbig := le_trans (le_trans (le_trans (le_trans (le_max_left _ _)
              (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
            omega
          refine le_trans (hbad A N ε hε.le hε32 hE (Ir.image g) hSprime) ?_
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le
        calc ∑ r ∈ Finset.range 3, ∑ k ∈ I.filter (fun k => k % 3 = r),
              ∑ w ∈ (pairFamily (g k)).filter (fun w => ¬ Good 4 A N (w.1 * w.2)),
                (1 : ℝ) / (w.1 * w.2)
            ≤ ∑ r ∈ Finset.range 3, Cbad' * ε := Finset.sum_le_sum hr
          _ = 3 * (Cbad' * ε) := by simp
      calc ∑ p ∈ T, (1 : ℝ) / p
          = ∑ k ∈ I, ∑ p ∈ T.filter (fun p => Nat.log 2 p = k), (1 : ℝ) / p := hdecomp
        _ ≤ ∑ k ∈ I, (4 * C₀' / c) * ∑ w ∈ (pairFamily (g k)).filter
              (fun w => ¬ Good 4 A N (w.1 * w.2)), (1 : ℝ) / (w.1 * w.2) :=
            Finset.sum_le_sum hclass
        _ = (4 * C₀' / c) * ∑ k ∈ I, ∑ w ∈ (pairFamily (g k)).filter
              (fun w => ¬ Good 4 A N (w.1 * w.2)), (1 : ℝ) / (w.1 * w.2) := by
            rw [Finset.mul_sum]
        _ ≤ (4 * C₀' / c) * (3 * (Cbad' * ε)) :=
            mul_le_mul_of_nonneg_left hthree (by positivity)
        _ = K₁ * ε := by rw [hK₁]; field_simp; ring
  have hfin := key (M / 2 + 1)
  refine le_trans (le_of_eq ?_) hfin
  apply Finset.sum_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro p hp
  rw [Finset.mem_range] at hp
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h2, h3⟩
  · rintro ⟨h1, _, h2, h3⟩; exact ⟨h1, h2, h3⟩
