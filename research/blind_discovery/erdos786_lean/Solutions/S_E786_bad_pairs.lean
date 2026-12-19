import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Prime.Basic
import Definitions.Def_E786_DisproofDefs
import Mathlib.Tactic
import Theorems.Thm_E786_bad_mass
import Theorems.Thm_E786_pair_overlap
import Theorems.Thm_E786_mertens_upper

open Classical
open E786

/-- Uniform form of the prime-sum bound over `(X, X^3]`, valid for every `X`. -/
lemma E786BP.mertens_all : ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ,
    ∑ p ∈ (Finset.Ioc X (X ^ 3)).filter Nat.Prime, (1 : ℝ) / p ≤ C := by
  refine ⟨20, by norm_num, ?_⟩
  intro X
  by_cases hX : 2 ≤ X
  · exact E786.mertens_upper X hX
  · push Not at hX
    interval_cases X <;> simp

/-- Membership in a pair family, unfolded. -/
lemma E786BP.mem_pf {p : ℕ} {w : ℕ × ℕ} (h : w ∈ pairFamily p) :
    w.1.Prime ∧ w.2.Prime ∧ p < w.1 ^ 3 ∧ 4 * w.1 ^ 2 ≤ p ∧
      p < 2 * w.1 * w.2 ∧ w.1 * w.2 ≤ 2 * p := by
  unfold pairFamily at h
  simp only [Finset.mem_filter] at h
  exact h.2

/-- In a pair of a family at `p ≥ 10^6`: `q ≥ 100`, `2q < r`, `r < 2 q^2`. -/
lemma E786BP.pair_ineq {p q r : ℕ} (hP : 10 ^ 6 ≤ p) (hq : q.Prime)
    (h3 : p < q ^ 3) (h4 : 4 * q ^ 2 ≤ p) (h5 : p < 2 * q * r) (h6 : q * r ≤ 2 * p) :
    100 ≤ q ∧ 2 * q < r ∧ r < 2 * q ^ 2 := by
  have hq0 : 0 < q := hq.pos
  refine ⟨?_, ?_, ?_⟩
  · by_contra hc
    push_neg at hc
    have : q ^ 3 ≤ 99 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  · by_contra hc
    push_neg at hc
    have : 2 * q * r ≤ 2 * q * (2 * q) := Nat.mul_le_mul_left _ hc
    nlinarith
  · have : q * r < q * (2 * q ^ 2) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left this

/-- Degree bound for any subfamily of the union of pair families at primes `≥ 10^6`. -/
lemma E786BP.deg_bound (C : ℝ) (hC : ∀ X : ℕ,
      ∑ p ∈ (Finset.Ioc X (X ^ 3)).filter Nat.Prime, (1 : ℝ) / p ≤ C)
    (W : Finset (ℕ × ℕ)) (hW : ∀ w ∈ W, ∃ p, 10 ^ 6 ≤ p ∧ w ∈ pairFamily p) (s : ℕ) :
    ∑ w ∈ W.filter (fun w => w.1 = s ∨ w.2 = s), (1 : ℝ) / (w.1 * w.2 / s) ≤ 2 * C := by
  -- split the `or` filter
  have hsplit : ∑ w ∈ W.filter (fun w => w.1 = s ∨ w.2 = s), (1 : ℝ) / (w.1 * w.2 / s) ≤
      ∑ w ∈ W.filter (fun w => w.1 = s), (1 : ℝ) / (w.1 * w.2 / s) +
      ∑ w ∈ W.filter (fun w => w.2 = s), (1 : ℝ) / (w.1 * w.2 / s) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro w _
    have hnn : (0 : ℝ) ≤ 1 / (w.1 * w.2 / s) := by positivity
    by_cases h1 : w.1 = s <;> by_cases h2 : w.2 = s <;> simp [h1, h2, hnn]
  -- case 1: `s = q`, partner `r ∈ (s, s^3]`
  have hc1 : ∑ w ∈ W.filter (fun w => w.1 = s), (1 : ℝ) / (w.1 * w.2 / s) ≤ C := by
    have heq : ∑ w ∈ W.filter (fun w => w.1 = s), (1 : ℝ) / (w.1 * w.2 / s) =
        ∑ w ∈ W.filter (fun w => w.1 = s), (1 : ℝ) / (w.2 : ℕ) := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [Finset.mem_filter] at hw
      obtain ⟨p, _, hp⟩ := hW w hw.1
      have hs : (s : ℝ) ≠ 0 := by
        rw [← hw.2]; exact_mod_cast (E786BP.mem_pf hp).1.ne_zero
      rw [hw.2]; field_simp
    have hinj : Set.InjOn (fun w : ℕ × ℕ => w.2) (W.filter (fun w => w.1 = s) : Set (ℕ × ℕ)) := by
      intro a ha b hb hab
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
      exact Prod.ext (ha.2.trans hb.2.symm) hab
    rw [heq, ← Finset.sum_image (f := fun r : ℕ => (1 : ℝ) / (r : ℝ)) hinj]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) (hC s)
    intro r hr
    simp only [Finset.mem_image, Finset.mem_filter] at hr
    obtain ⟨w, ⟨hwW, hws⟩, rfl⟩ := hr
    obtain ⟨p, hP, hp⟩ := hW w hwW
    obtain ⟨hq, hr, h3, h4, h5, h6⟩ := E786BP.mem_pf hp
    obtain ⟨h100, hlt, hup⟩ := E786BP.pair_ineq hP hq h3 h4 h5 h6
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨by omega, ?_⟩, hr⟩
    rw [← hws]
    have : 2 * w.1 ^ 2 ≤ w.1 ^ 3 := by
      have : w.1 ^ 3 = w.1 * w.1 ^ 2 := by ring
      rw [this]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  -- case 2: `s = r`, partner `q ∈ (X, X^3]` with `X = ⌊√s⌋ / 2`
  have hc2 : ∑ w ∈ W.filter (fun w => w.2 = s), (1 : ℝ) / (w.1 * w.2 / s) ≤ C := by
    have heq : ∑ w ∈ W.filter (fun w => w.2 = s), (1 : ℝ) / (w.1 * w.2 / s) =
        ∑ w ∈ W.filter (fun w => w.2 = s), (1 : ℝ) / (w.1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [Finset.mem_filter] at hw
      obtain ⟨p, _, hp⟩ := hW w hw.1
      have hs : (s : ℝ) ≠ 0 := by
        rw [← hw.2]; exact_mod_cast (E786BP.mem_pf hp).2.1.ne_zero
      rw [hw.2]; field_simp
    have hinj : Set.InjOn (fun w : ℕ × ℕ => w.1) (W.filter (fun w => w.2 = s) : Set (ℕ × ℕ)) := by
      intro a ha b hb hab
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
      exact Prod.ext hab (ha.2.trans hb.2.symm)
    rw [heq, ← Finset.sum_image (f := fun r : ℕ => (1 : ℝ) / (r : ℝ)) hinj]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      (hC (Nat.sqrt s / 2))
    intro q hq'
    simp only [Finset.mem_image, Finset.mem_filter] at hq'
    obtain ⟨w, ⟨hwW, hws⟩, rfl⟩ := hq'
    obtain ⟨p, hP, hp⟩ := hW w hwW
    obtain ⟨hq, hr, h3, h4, h5, h6⟩ := E786BP.mem_pf hp
    obtain ⟨h100, hlt, hup⟩ := E786BP.pair_ineq hP hq h3 h4 h5 h6
    rw [hws] at hlt hup
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, ?_⟩, hq⟩
    · -- X < q
      set m := Nat.sqrt s
      have hm1 : m * m ≤ s := by have := Nat.sqrt_le' s; rw [sq] at this; exact this
      by_contra hc
      push_neg at hc
      have h2X : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
      have : w.1 * w.1 ≤ (m / 2) * (m / 2) := Nat.mul_le_mul hc hc
      nlinarith
    · -- q ≤ X^3
      set m := Nat.sqrt s
      have hm2 : s < (m + 1) * (m + 1) := by have := Nat.lt_succ_sqrt' s; rw [sq] at this; exact this
      set X := m / 2
      have hX : m ≤ 2 * X + 1 := by omega
      have hX7 : 7 ≤ X := by
        by_contra hc
        push_neg at hc
        have : m ≤ 13 := by omega
        have : (m + 1) * (m + 1) ≤ 14 * 14 := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hs4 : s < 4 * ((X + 1) * (X + 1)) := by
        have : (m + 1) * (m + 1) ≤ (2 * X + 2) * (2 * X + 2) := Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      have hcube : 4 * ((X + 1) * (X + 1)) ≤ 2 * X ^ 3 := by
        have : X ^ 3 = X * (X * X) := by ring
        rw [this]; nlinarith
      omega
  have := hc1; have := hc2
  linarith

/-- A product of two primes `q < r` determines the pair. -/
lemma E786BP.prod_inj (W : Finset (ℕ × ℕ)) (hW : ∀ w ∈ W, w.1.Prime ∧ w.2.Prime ∧ w.1 < w.2) :
    Set.InjOn (fun w : ℕ × ℕ => w.1 * w.2) (W : Set (ℕ × ℕ)) := by
  intro a ha b hb hab
  simp only at hab
  obtain ⟨ha1, ha2, ha3⟩ := hW a ha
  obtain ⟨hb1, hb2, hb3⟩ := hW b hb
  have hdvd : a.1 ∣ b.1 * b.2 := by rw [← hab]; exact Dvd.intro _ rfl
  · rcases (Nat.Prime.dvd_mul ha1).mp hdvd with h | h
    · have e1 : a.1 = b.1 := (Nat.prime_dvd_prime_iff_eq ha1 hb1).mp h
      have e2 : a.2 = b.2 := by
        rw [e1] at hab
        exact Nat.eq_of_mul_eq_mul_left hb1.pos hab
      exact Prod.ext e1 e2
    · have e1 : a.1 = b.2 := (Nat.prime_dvd_prime_iff_eq ha1 hb2).mp h
      have e2 : a.2 = b.1 := by
        rw [e1, mul_comm b.1] at hab
        exact Nat.eq_of_mul_eq_mul_left hb2.pos hab
      omega

theorem CGSol.S_E786_bad_pairs.solution : ∃ C : ℝ, ∃ P : ℕ, ∀ (A : Finset ℕ) (N : ℕ) (ε : ℝ), 0 ≤ ε → ε ≤ 1 / 32 →
    ((Finset.Icc 1 N \ A).card : ℝ) ≤ ε * N →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ P ≤ p) →
    ∑ w ∈ (S.biUnion pairFamily).filter (fun w => ¬ Good 4 A N (w.1 * w.2)),
      (1 : ℝ) / (w.1 * w.2) ≤ C * ε := by
  obtain ⟨C, hC0, hC⟩ := E786BP.mertens_all
  refine ⟨32 * (1 + 2 * (2 * C)), 10 ^ 6, ?_⟩
  intro A N ε hε0 hε1 hE S hS
  set W := (S.biUnion pairFamily).filter (fun w => ¬ Good 4 A N (w.1 * w.2)) with hWdef
  have hWmem : ∀ w ∈ W, ∃ p, 10 ^ 6 ≤ p ∧ w ∈ pairFamily p := by
    intro w hw
    rw [hWdef, Finset.mem_filter, Finset.mem_biUnion] at hw
    obtain ⟨⟨p, hpS, hp⟩, _⟩ := hw
    exact ⟨p, (hS p hpS).2, hp⟩
  have hWprop : ∀ w ∈ W, w.1.Prime ∧ w.2.Prime ∧ w.1 < w.2 := by
    intro w hw
    obtain ⟨p, hP, hp⟩ := hWmem w hw
    obtain ⟨hq, hr, h3, h4, h5, h6⟩ := E786BP.mem_pf hp
    obtain ⟨_, hlt, _⟩ := E786BP.pair_ineq hP hq h3 h4 h5 h6
    exact ⟨hq, hr, by omega⟩
  have hov := E786.pair_overlap W (2 * C) hWprop (E786BP.deg_bound C hC W hWmem)
  have hinj := E786BP.prod_inj W hWprop
  have hsumeq : ∑ w ∈ W, (1 : ℝ) / (w.1 * w.2) =
      ∑ f ∈ W.image (fun w => w.1 * w.2), (1 : ℝ) / f := by
    rw [Finset.sum_image (f := fun f : ℕ => (1 : ℝ) / (f : ℝ)) hinj]
    apply Finset.sum_congr rfl
    intro w _
    simp only [Nat.cast_mul]
  have hF0 : ∀ f ∈ W.image (fun w => w.1 * w.2), 0 < f := by
    intro f hf
    rw [Finset.mem_image] at hf
    obtain ⟨w, hw, rfl⟩ := hf
    obtain ⟨h1, h2, _⟩ := hWprop w hw
    exact Nat.mul_pos h1.pos h2.pos
  have hbad : ∀ f ∈ W.image (fun w => w.1 * w.2), ¬ Good 4 A N f := by
    intro f hf
    rw [Finset.mem_image] at hf
    obtain ⟨w, hw, rfl⟩ := hf
    exact (Finset.mem_filter.mp hw).2
  have hB : (0 : ℝ) ≤ 1 + 2 * (2 * C) := by linarith only [hC0]
  have hmass : (1 / 16 - ε) * (∑ f ∈ W.image (fun w => w.1 * w.2), (1 : ℝ) / f) ≤
      ε * (1 + 2 * (2 * C)) := by
    refine E786.bad_mass A N ε (1 + 2 * (2 * C)) hε0 hB ?_ (W.image (fun w => w.1 * w.2)) ?_ ?_ ?_
    · exact hE
    · exact hF0
    · exact hbad
    · convert hov using 4
  rw [hsumeq]
  have hμ : (0 : ℝ) ≤ ∑ f ∈ W.image (fun w => w.1 * w.2), (1 : ℝ) / f :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have h32 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 32 ≤ 1 / 16 - ε by linarith) hμ
  linarith
