import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Definitions.Def_E786_DisproofDefs
import Theorems.Thm_E786_top_primes
import Theorems.Thm_E786_bad_mass
import Theorems.Thm_E786_prime_overlap
import Theorems.Thm_E786_theorem_R
import Theorems.Thm_E786_count_multiples

open Classical
open E786

/-! Assembly. -/

/-- Products of derivable numbers are derivable; lengths add. -/
lemma E786.s15_derivable_prod (A : Finset ℕ) (N M ℓ : ℕ) :
    ∀ ps : List ℕ, (∀ p ∈ ps, Derivable A N M p ℓ) → Derivable A N M ps.prod (ps.length * ℓ) := by
  intro ps
  induction ps with
  | nil =>
    intro _
    exact ⟨[], by simp, by simp, by simp⟩
  | cons p ps ih =>
    intro h
    obtain ⟨l1, hl1, he1, hp1⟩ := h p (by simp)
    obtain ⟨l2, hl2, he2, hp2⟩ := ih (fun q hq => h q (by simp [hq]))
    refine ⟨l1 ++ l2, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons]; nlinarith
    · intro e he
      rcases List.mem_append.mp he with h1 | h2
      · exact he1 e h1
      · exact he2 e h2
    · simp only [List.prod_cons, Nat.cast_mul, List.map_append, List.prod_append, hp1, hp2]

/-- P1: bad primes have mass `≤ 32 ε`. -/
lemma E786.s15_P1 (A : Finset ℕ) (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hε32 : ε ≤ 1 / 32)
    (hE : ((Finset.Icc 1 N \ A).card : ℝ) ≤ ε * N) (F : Finset ℕ)
    (hF : ∀ f ∈ F, f.Prime ∧ ¬ Good 4 A N f) :
    ∑ f ∈ F, (1 : ℝ) / f ≤ 32 * ε := by
  have h := E786.bad_mass A N ε 1 hε zero_le_one hE F (fun f hf => (hF f hf).1.pos)
    (fun f hf => (hF f hf).2) (E786.prime_overlap F (fun f hf => (hF f hf).1))
  have hμ : 0 ≤ ∑ f ∈ F, (1 : ℝ) / f := Finset.sum_nonneg (fun _ _ => by positivity)
  nlinarith

lemma E786.s15_sum_union_le (s t : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s ∪ t, f i ≤ ∑ i ∈ s, f i + ∑ i ∈ t, f i := by
  have := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h0 : 0 ≤ ∑ i ∈ s ∩ t, f i := Finset.sum_nonneg (fun i _ => hf i)
  linarith

theorem CGSol.S_E786_dense_derivation.solution : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ κ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N → (1 - ε₀) * (N : ℝ) ≤ A.card →
    ∃ a ∈ A, ∃ l : List (ℕ × ℕ), (a : ℚ) = (l.map fun e => (e.1 : ℚ) / e.2).prod ∧
      (∀ e ∈ l, Edge A N (N / (Nat.log 2 N) ^ 4) e.1 e.2) ∧
      l.length ≤ κ * (Nat.log 2 N + 1) ^ 3 := by
  obtain ⟨ε₁, K₁, hε₁, hR⟩ := E786.theorem_R
  set K := max K₁ 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  set ε₀ := min (min ε₁ (1 / 32)) (1 / (3 * (K + 34))) with hε₀
  have hε₀pos : 0 < ε₀ := by
    apply lt_min (lt_min hε₁ (by norm_num)); positivity
  have hε₀1 : ε₀ ≤ ε₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε₀32 : ε₀ ≤ 1 / 32 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε₀3 : ε₀ ≤ 1 / (3 * (K + 34)) := min_le_right _ _
  have hKε : (K + 33) * ε₀ ≤ 1 / 3 := by
    have h1 : (K + 33) * ε₀ ≤ (K + 34) * ε₀ := by nlinarith
    have h2 : (K + 34) * ε₀ ≤ (K + 34) * (1 / (3 * (K + 34))) :=
      mul_le_mul_of_nonneg_left hε₀3 (by linarith)
    have h3 : (K + 34) * (1 / (3 * (K + 34))) = 1 / 3 := by field_simp
    linarith
  obtain ⟨N₅, hN₅⟩ := E786.top_primes (1 / 3) (by norm_num)
  set κ := ⌈1 / (4 * ε₀)⌉₊ with hκ
  have hκε : 1 ≤ 4 * (κ : ℝ) * ε₀ := by
    have h := Nat.le_ceil (1 / (4 * ε₀))
    rw [← hκ] at h
    have h4 : 0 < 4 * ε₀ := by positivity
    rw [div_le_iff₀ h4] at h
    linarith
  refine ⟨ε₀, hε₀pos, κ, max N₅ 1, fun N hN A hA hcard => ?_⟩
  have hN5 : N₅ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  set L := Nat.log 2 N with hL
  set M := N / L ^ 4 with hM
  have hMN : M ≤ N := Nat.div_le_self _ _
  -- the deleted set
  have hEcard : ((Finset.Icc 1 N \ A).card : ℝ) ≤ ε₀ * N := by
    have h1 : (Finset.Icc 1 N \ A).card = N - A.card := by
      rw [Finset.card_sdiff_of_subset hA]; simp
    have h2 : A.card ≤ N := by
      have := Finset.card_le_card hA; simpa using this
    rw [h1, Nat.cast_sub h2]
    linarith
  -- exceptional primes
  set X1 := (Finset.range (M / 2 + 1)).filter (fun p => p.Prime ∧ ¬ InZstar A N M κ p) with hX1
  set Xg := (Finset.range (M / 2 + 1)).filter
    (fun p => p.Prime ∧ Good 4 A N p ∧ ¬ InZstar A N M κ p) with hXg
  set Xb := (Finset.range (M / 2 + 1)).filter (fun p => p.Prime ∧ ¬ Good 4 A N p) with hXb
  set X2 := (Finset.Ioc (N / (2 * L ^ 4)) N).filter Nat.Prime with hX2
  have hμg : ∑ p ∈ Xg, (1 : ℝ) / p ≤ K * ε₀ := by
    have := hR A N M κ ε₀ hε₀pos hε₀1 hA hMN hEcard hκε
    have h2 : K₁ * ε₀ ≤ K * ε₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) hε₀pos.le
    linarith
  have hμb : ∑ p ∈ Xb, (1 : ℝ) / p ≤ 32 * ε₀ :=
    E786.s15_P1 A N ε₀ hε₀pos.le hε₀32 hEcard Xb (fun f hf => by
      simp only [hXb, Finset.mem_filter] at hf; exact hf.2)
  have hμ2 : ∑ p ∈ X2, (1 : ℝ) / p ≤ 1 / 3 := hN₅ N hN5
  have hX1sub : X1 ⊆ Xg ∪ Xb := by
    intro p hp
    simp only [hX1, hXg, hXb, Finset.mem_filter, Finset.mem_union] at hp ⊢
    by_cases hg : Good 4 A N p
    · exact Or.inl ⟨hp.1, hp.2.1, hg, hp.2.2⟩
    · exact Or.inr ⟨hp.1, hp.2.1, hg⟩
  have hnn : ∀ i : ℕ, (0 : ℝ) ≤ 1 / (i : ℝ) := fun i => by positivity
  set X := X1 ∪ X2 with hX
  have hμX : ∑ p ∈ X, (1 : ℝ) / p ≤ (K + 32) * ε₀ + 1 / 3 := by
    have h1 := E786.s15_sum_union_le X1 X2 (fun i => (1 : ℝ) / i) hnn
    have h2 : ∑ p ∈ X1, (1 : ℝ) / p ≤ ∑ p ∈ Xg ∪ Xb, (1 : ℝ) / p :=
      Finset.sum_le_sum_of_subset_of_nonneg hX1sub (fun i _ _ => hnn i)
    have h3 := E786.s15_sum_union_le Xg Xb (fun i => (1 : ℝ) / i) hnn
    linarith
  -- some a ∈ A has no prime factor in X
  have hcount := E786.count_multiples N X
  obtain ⟨a, haA, haX⟩ : ∃ a ∈ A, ¬ ∃ p ∈ X, p ∣ a := by
    by_contra hcon
    push_neg at hcon
    have hsub : A ⊆ (Finset.Icc 1 N).filter (fun n => ∃ p ∈ X, p ∣ n) := by
      intro n hn
      exact Finset.mem_filter.mpr ⟨hA hn, hcon n hn⟩
    have h1 : (A.card : ℝ) ≤ ((Finset.Icc 1 N).filter (fun n => ∃ p ∈ X, p ∣ n)).card := by
      exact_mod_cast Finset.card_le_card hsub
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have h2 : (N : ℝ) * ∑ p ∈ X, (1 : ℝ) / p ≤ N * ((K + 32) * ε₀ + 1 / 3) :=
      mul_le_mul_of_nonneg_left hμX (by linarith)
    nlinarith
  push_neg at haX
  have haN : a ∈ Finset.Icc 1 N := hA haA
  simp only [Finset.mem_Icc] at haN
  have ha0 : a ≠ 0 := by omega
  -- every prime factor of a is in Z*
  have hM2 : M / 2 = N / (2 * L ^ 4) := by
    rw [hM, Nat.div_div_eq_div_mul, mul_comm]
  have hfac : ∀ p ∈ a.primeFactorsList, Derivable A N M p (κ * (L + 1) ^ 2) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactorsList hp
    have hpd : p ∣ a := Nat.dvd_of_mem_primeFactorsList hp
    have hpa : p ≤ a := Nat.le_of_dvd (by omega) hpd
    have hpX2 : p ∉ X2 := fun h => haX p (Finset.mem_union_right _ h) hpd
    have hpM : p ≤ M / 2 := by
      by_contra hlt
      apply hpX2
      simp only [hX2, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨by omega, by omega⟩, hpp⟩
    have hpX1 : p ∉ X1 := fun h => haX p (Finset.mem_union_left _ h) hpd
    have hZ : InZstar A N M κ p := by
      by_contra hz
      apply hpX1
      simp only [hX1, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hpp, hz⟩
    obtain ⟨_, _, _, l, hl, hle, hprod⟩ := hZ
    refine ⟨l, le_trans hl ?_, hle, hprod⟩
    have : Nat.log 2 p ≤ L := Nat.log_mono_right (by omega)
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_left (by omega) 2
  obtain ⟨l, hl, hle, hprod⟩ := E786.s15_derivable_prod A N M _ a.primeFactorsList hfac
  rw [Nat.prod_primeFactorsList ha0] at hprod
  refine ⟨a, haA, l, hprod, hle, le_trans hl ?_⟩
  -- the number of prime factors is at most log₂ a ≤ L
  have hlen : a.primeFactorsList.length ≤ L := by
    have h1 : 2 ^ a.primeFactorsList.length ≤ a.primeFactorsList.prod :=
      List.pow_card_le_prod _ _ (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
    rw [Nat.prod_primeFactorsList ha0] at h1
    have h2 : a.primeFactorsList.length ≤ Nat.log 2 a := Nat.le_log_of_pow_le (by norm_num) h1
    exact le_trans h2 (Nat.log_mono_right haN.2)
  calc a.primeFactorsList.length * (κ * (L + 1) ^ 2) ≤ (L + 1) * (κ * (L + 1) ^ 2) :=
        Nat.mul_le_mul_right _ (by omega)
    _ = κ * (L + 1) ^ 3 := by ring
