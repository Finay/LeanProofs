import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Definitions.Def_MSTUB_Defs

namespace CGDistSet

variable {β : Type} [DecidableEq β] {M : ℕ}

/-- Number of coordinates where `p.1` and `p.2` differ. -/
def dist (p : (Fin M → β) × (Fin M → β)) : ℕ :=
  (Finset.univ.filter (fun i => p.1 i ≠ p.2 i)).card

/-- Ordered pairs of `A` that agree on `S` but differ in more than `M / t` coordinates. -/
def bad (A : Finset (Fin M → β)) (t : ℕ) (S : Finset (Fin M)) :
    Finset ((Fin M → β) × (Fin M → β)) :=
  (A ×ˢ A).filter (fun p => (∀ i ∈ S, p.1 i = p.2 i) ∧ M < dist p * t)

theorem bad_insert (A : Finset (Fin M → β)) (t : ℕ) (S : Finset (Fin M)) (i : Fin M) :
    bad A t (insert i S) = (bad A t S).filter (fun p => p.1 i = p.2 i) := by
  ext p
  simp only [bad, Finset.mem_filter, Finset.forall_mem_insert]
  tauto

theorem step (A : Finset (Fin M → β)) (t : ℕ) (ht : 0 < t) (S : Finset (Fin M)) :
    ∃ S' : Finset (Fin M), S'.card ≤ S.card + 1 ∧
      (bad A t S').card * t ≤ (bad A t S).card * (t - 1) := by
  rcases (bad A t S).eq_empty_or_nonempty with hB | hB
  · exact ⟨S, Nat.le_succ _, by rw [hB]; simp⟩
  -- some coordinate exists, since a bad pair differs somewhere
  obtain ⟨p0, hp0⟩ := hB
  have hp0' := (Finset.mem_filter.mp hp0).2.2
  have hd0 : 0 < dist p0 := by
    rcases Nat.eq_zero_or_pos (dist p0) with h | h
    · rw [h] at hp0'; simp at hp0'
    · exact h
  obtain ⟨i0, -⟩ := Finset.card_pos.mp hd0
  have huniv : (Finset.univ : Finset (Fin M)).Nonempty := ⟨i0, Finset.mem_univ _⟩
  -- double counting
  have hdc : ∑ p ∈ bad A t S, (Finset.univ.filter (fun i => p.1 i ≠ p.2 i)).card =
      ∑ i : Fin M, ((bad A t S).filter (fun p => p.1 i ≠ p.2 i)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (p : (Fin M → β) × (Fin M → β)) (i : Fin M) => p.1 i ≠ p.2 i)
  have hsum : ∑ _i : Fin M, (bad A t S).card ≤
      ∑ i : Fin M, ((bad A t S).filter (fun p => p.1 i ≠ p.2 i)).card * t := by
    rw [← Finset.sum_mul, ← hdc, Finset.sum_mul]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    calc M * (bad A t S).card = ∑ _p ∈ bad A t S, M := by simp [mul_comm]
      _ ≤ ∑ p ∈ bad A t S, (Finset.univ.filter (fun i => p.1 i ≠ p.2 i)).card * t := by
        apply Finset.sum_le_sum
        intro p hp
        have := (Finset.mem_filter.mp hp).2.2
        exact le_of_lt this
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le huniv hsum
  refine ⟨insert i S, Finset.card_insert_le i S, ?_⟩
  rw [bad_insert]
  have hsplit := Finset.card_filter_add_card_filter_not (s := bad A t S)
    (fun p => p.1 i = p.2 i)
  set c := ((bad A t S).filter (fun p => p.1 i = p.2 i)).card
  set s := ((bad A t S).filter (fun p => p.1 i ≠ p.2 i)).card
  set b := (bad A t S).card
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : b * t' = c * t' + s * t' := by rw [← hsplit, add_mul]
  have h2 : s * (t' + 1) = s * t' + s := by ring
  have h3 : c * (t' + 1) = c * t' + c := by ring
  omega

theorem iterate (A : Finset (Fin M → β)) (t : ℕ) (ht : 0 < t) :
    ∀ k : ℕ, ∃ S : Finset (Fin M), S.card ≤ k ∧
      (bad A t S).card * t ^ k ≤ (bad A t ∅).card * (t - 1) ^ k := by
  intro k
  induction k with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨S, hS, hb⟩ := ih
    obtain ⟨S', hS', hb'⟩ := step A t ht S
    refine ⟨S', by omega, ?_⟩
    calc (bad A t S').card * t ^ (k + 1) = (bad A t S').card * t * t ^ k := by ring
      _ ≤ (bad A t S).card * (t - 1) * t ^ k := Nat.mul_le_mul_right _ hb'
      _ = (bad A t S).card * t ^ k * (t - 1) := by ring
      _ ≤ (bad A t ∅).card * (t - 1) ^ k * (t - 1) := Nat.mul_le_mul_right _ hb
      _ = (bad A t ∅).card * (t - 1) ^ (k + 1) := by ring

/-- `a² (t-1)^k ≤ t^k` once `k > 2 t log a`. -/
theorem real_bound (a t k : ℕ) (ha : 1 ≤ a) (ht : 1 ≤ t)
    (hk : 2 * (t : ℝ) * Real.log a < k) :
    (a : ℝ) ^ 2 * ((t : ℝ) - 1) ^ k ≤ (t : ℝ) ^ k := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  have hdecomp : ((t : ℝ) - 1) ^ k = (t : ℝ) ^ k * (1 - 1 / (t : ℝ)) ^ k := by
    rw [← mul_pow]; congr 1; field_simp
  have h1 : 0 ≤ 1 - 1 / (t : ℝ) := by
    rw [sub_nonneg, div_le_one htpos]; exact_mod_cast ht
  have h2 : (1 - 1 / (t : ℝ)) ^ k ≤ Real.exp (-(k : ℝ) / t) := by
    have := Real.add_one_le_exp (-(1 / (t : ℝ)))
    calc (1 - 1 / (t : ℝ)) ^ k ≤ (Real.exp (-(1 / (t : ℝ)))) ^ k :=
          pow_le_pow_left₀ h1 (by linarith) k
      _ = Real.exp (-(k : ℝ) / t) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : Real.exp (2 * Real.log a) = (a : ℝ) ^ 2 := by
    rw [show (2 : ℝ) * Real.log a = ((2 : ℕ) : ℝ) * Real.log a by norm_num, Real.exp_nat_mul,
      Real.exp_log hapos]
  have h4 : 2 * Real.log a < (k : ℝ) / t := by
    rw [lt_div_iff₀ htpos]; linarith
  have h5 : (a : ℝ) ^ 2 * Real.exp (-(k : ℝ) / t) ≤ 1 := by
    rw [← h3, ← Real.exp_add, Real.exp_le_one_iff, neg_div]
    linarith
  calc (a : ℝ) ^ 2 * ((t : ℝ) - 1) ^ k = (t : ℝ) ^ k * ((a : ℝ) ^ 2 * (1 - 1 / (t : ℝ)) ^ k) := by
        rw [hdecomp]; ring
    _ ≤ (t : ℝ) ^ k * ((a : ℝ) ^ 2 * Real.exp (-(k : ℝ) / t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
    _ ≤ (t : ℝ) ^ k * 1 := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = (t : ℝ) ^ k := mul_one _

end CGDistSet

theorem CGSol.S_MSTUB_distinguishing_set.solution {β : Type} [DecidableEq β] (M t : ℕ) (ht : 0 < t)
    (A : Finset (Fin M → β)) :
    ∃ S : Finset (Fin M), (S.card : ℝ) ≤ 2 * t * (Real.log A.card + 1) + 1 ∧
      ∀ a ∈ A, ∀ b ∈ A, (∀ i ∈ S, a i = b i) →
        (Finset.univ.filter (fun i => a i ≠ b i)).card * t ≤ M := by
  have hlog : 0 ≤ Real.log A.card := Real.log_natCast_nonneg _
  have htR : (0 : ℝ) ≤ t := by positivity
  set k := ⌊2 * (t : ℝ) * Real.log A.card⌋₊ + 1 with hkdef
  have hk1 : (k : ℝ) ≤ 2 * t * Real.log A.card + 1 := by
    rw [hkdef]; push_cast
    have := Nat.floor_le (show 0 ≤ 2 * (t : ℝ) * Real.log A.card by positivity)
    linarith
  have hk2 : 2 * (t : ℝ) * Real.log A.card < k := by
    rw [hkdef]; push_cast; exact Nat.lt_floor_add_one _
  obtain ⟨S, hSk, hSb⟩ := CGDistSet.iterate A t ht k
  -- no bad pair is left
  have hzero : (CGDistSet.bad A t S).card = 0 := by
    by_contra hne
    have hc : 1 ≤ (CGDistSet.bad A t S).card := Nat.one_le_iff_ne_zero.mpr hne
    have htk : t ^ k ≤ (CGDistSet.bad A t ∅).card * (t - 1) ^ k :=
      le_trans (by simpa using Nat.mul_le_mul_right (t ^ k) hc) hSb
    have hb0 : 1 ≤ (CGDistSet.bad A t ∅).card := by
      rcases Nat.eq_zero_or_pos (CGDistSet.bad A t ∅).card with h | h
      · rw [h, zero_mul] at htk
        have : 0 < t ^ k := by positivity
        omega
      · exact h
    -- the bad pairs avoid the diagonal, so there are fewer than `|A|^2`
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hb0
    have hpA := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hlt : (CGDistSet.bad A t ∅).card < A.card ^ 2 := by
      rw [pow_two, ← Finset.card_product]
      apply Finset.card_lt_card
      refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
      have hd := hsub (show (p.1, p.1) ∈ A ×ˢ A from Finset.mem_product.mpr ⟨hpA, hpA⟩)
      have := (Finset.mem_filter.mp hd).2.2
      simp [CGDistSet.dist] at this
    have hA1 : 1 ≤ A.card := Finset.card_pos.mpr ⟨_, hpA⟩
    rcases Nat.lt_or_ge t 2 with ht2 | ht2
    · -- t = 1: `(t-1)^k = 0`
      have : t - 1 = 0 := by omega
      rw [this, zero_pow (by omega), mul_zero] at htk
      have : 0 < t ^ k := by positivity
      omega
    · have hreal := CGDistSet.real_bound A.card t k hA1 (by omega) hk2
      have htkR : ((t : ℝ)) ^ k ≤ ((CGDistSet.bad A t ∅).card : ℝ) * ((t : ℝ) - 1) ^ k := by
        have : ((t ^ k : ℕ) : ℝ) ≤ (((CGDistSet.bad A t ∅).card * (t - 1) ^ k : ℕ) : ℝ) := by
          exact_mod_cast htk
        push_cast [Nat.cast_sub (show 1 ≤ t by omega)] at this
        exact this
      have hltR : ((CGDistSet.bad A t ∅).card : ℝ) < (A.card : ℝ) ^ 2 := by exact_mod_cast hlt
      have hpos : (0 : ℝ) < ((t : ℝ) - 1) ^ k := by
        apply pow_pos; have : (2 : ℝ) ≤ t := by exact_mod_cast ht2
        linarith
      nlinarith
  refine ⟨S, ?_, ?_⟩
  · have : (S.card : ℝ) ≤ k := by exact_mod_cast hSk
    nlinarith
  · intro a ha b hb hab
    by_contra hcon
    push Not at hcon
    have hmem : (a, b) ∈ CGDistSet.bad A t S :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab, hcon⟩
    rw [Finset.card_eq_zero] at hzero
    rw [hzero] at hmem
    simp at hmem
