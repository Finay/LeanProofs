import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Field
import Definitions.Def_E786_DisproofDefs

open E786

theorem E786BM.cs_core (N : ℕ) (E W : Finset ℕ) (hE : E ⊆ Finset.Icc 1 N) (hW : ∀ w ∈ W, 0 < w) :
    (∑ w ∈ W, ((E.filter (fun n => w ∣ n)).card : ℝ)) ^ 2 ≤
      (E.card : ℝ) * ((N : ℝ) * ∑ w ∈ W, ∑ w' ∈ W, (1 : ℝ) / (Nat.lcm w w' : ℕ)) := by
  classical
  set X : ℕ → ℝ := fun n => ∑ w ∈ W, if w ∣ n then (1 : ℝ) else 0 with hX
  have h1 : ∑ w ∈ W, ((E.filter (fun n => w ∣ n)).card : ℝ) = ∑ n ∈ E, X n := by
    simp only [hX]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Finset.card_filter]; push_cast; rfl
  have hX0 : ∀ n, 0 ≤ X n := fun n => Finset.sum_nonneg (fun w _ => by split_ifs <;> norm_num)
  have h2 : (∑ n ∈ E, X n) ^ 2 ≤ (E.card : ℝ) * ∑ n ∈ E, X n ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h3 : ∑ n ∈ E, X n ^ 2 ≤ ∑ n ∈ Finset.Icc 1 N, X n ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hE (fun n _ _ => sq_nonneg _)
  have h4 : ∑ n ∈ Finset.Icc 1 N, X n ^ 2 =
      ∑ w ∈ W, ∑ w' ∈ W, (((Finset.Icc 1 N).filter (fun n => Nat.lcm w w' ∣ n)).card : ℝ) := by
    have : ∀ n, X n ^ 2 = ∑ w ∈ W, ∑ w' ∈ W, if Nat.lcm w w' ∣ n then (1 : ℝ) else 0 := by
      intro n
      rw [sq, hX, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun w' _ => ?_))
      by_cases h1 : w ∣ n <;> by_cases h2 : w' ∣ n <;>
        simp [h1, h2, Nat.lcm_dvd_iff]
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w' _ => ?_)
    rw [Finset.card_filter]; push_cast; rfl
  have h5 : ∀ w ∈ W, ∀ w' ∈ W,
      (((Finset.Icc 1 N).filter (fun n => Nat.lcm w w' ∣ n)).card : ℝ) ≤
        (N : ℝ) * ((1 : ℝ) / (Nat.lcm w w' : ℕ)) := by
    intro w hw w' hw'
    have hIcc : Finset.Icc 1 N = Finset.Ioc 0 N := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hIcc, Nat.Ioc_filter_dvd_card_eq_div]
    rw [mul_one_div]
    exact Nat.cast_div_le
  have h6 : ∑ w ∈ W, ∑ w' ∈ W, (((Finset.Icc 1 N).filter (fun n => Nat.lcm w w' ∣ n)).card : ℝ)
      ≤ (N : ℝ) * ∑ w ∈ W, ∑ w' ∈ W, (1 : ℝ) / (Nat.lcm w w' : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun w hw => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun w' hw' => h5 w hw w' hw')
  rw [h1]
  have hE0 : (0 : ℝ) ≤ E.card := by positivity
  calc (∑ n ∈ E, X n) ^ 2 ≤ (E.card : ℝ) * ∑ n ∈ E, X n ^ 2 := h2
    _ ≤ (E.card : ℝ) * ∑ n ∈ Finset.Icc 1 N, X n ^ 2 := mul_le_mul_of_nonneg_left h3 hE0
    _ ≤ _ := by rw [h4]; exact mul_le_mul_of_nonneg_left h6 hE0

theorem CGSol.S_E786_bad_mass.solution (A : Finset ℕ) (N : ℕ) (ε B : ℝ) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hE : ((Finset.Icc 1 N \ A).card : ℝ) ≤ ε * N)
    (F : Finset ℕ) (hF0 : ∀ f ∈ F, 0 < f) (hbad : ∀ f ∈ F, ¬ Good 4 A N f)
    (hlcm : ∑ f ∈ F, ∑ g ∈ F, (1 : ℝ) / (Nat.lcm f g) ≤
      B * (∑ f ∈ F, (1 : ℝ) / f) + (∑ f ∈ F, (1 : ℝ) / f) ^ 2) :
    (1 / 16 - ε) * (∑ f ∈ F, (1 : ℝ) / f) ≤ ε * B := by
  classical
  set m : ℝ := ∑ f ∈ F, (1 : ℝ) / f with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg (fun f _ => by positivity)
  set E := Finset.Icc 1 N \ A with hEdef
  have hEsub : E ⊆ Finset.Icc 1 N := Finset.sdiff_subset
  have hD : ∀ f ∈ F, (N : ℝ) / 4 * ((1 : ℝ) / f) ≤ ((E.filter (fun n => f ∣ n)).card : ℝ) := by
    intro f hf
    have h := hbad f hf
    unfold Good defect at h
    push_neg at h
    have hfpos : (0 : ℝ) < f := by exact_mod_cast hF0 f hf
    have h' : (N : ℝ) < 4 * f * ((E.filter (fun n => f ∣ n)).card : ℝ) := by exact_mod_cast h
    rw [show (N : ℝ) / 4 * ((1 : ℝ) / f) = N / (4 * f) by field_simp]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hS : (N : ℝ) / 4 * m ≤ ∑ f ∈ F, ((E.filter (fun n => f ∣ n)).card : ℝ) := by
    rw [hm, Finset.mul_sum]; exact Finset.sum_le_sum hD
  have hCS := E786BM.cs_core N E F hEsub hF0
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hS0 : 0 ≤ (N : ℝ) / 4 * m := by positivity
  have h1 : ((N : ℝ) / 4 * m) ^ 2 ≤ (E.card : ℝ) * ((N : ℝ) * (B * m + m ^ 2)) := by
    calc ((N : ℝ) / 4 * m) ^ 2 ≤ (∑ f ∈ F, ((E.filter (fun n => f ∣ n)).card : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hS0 hS 2
      _ ≤ _ := hCS
      _ ≤ (E.card : ℝ) * ((N : ℝ) * (B * m + m ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hlcm hN0
  have h2 : ((N : ℝ) / 4 * m) ^ 2 ≤ ε * N * ((N : ℝ) * (B * m + m ^ 2)) :=
    le_trans h1 (mul_le_mul_of_nonneg_right hE (by positivity))
  rcases eq_or_lt_of_le hN0 with hN | hN
  · have hFe : F = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro f hf
      apply hbad f hf
      unfold Good
      have : N = 0 := by exact_mod_cast hN.symm
      subst this
      simp [defect]
    simp [hm, hFe]
    positivity
  rcases eq_or_lt_of_le hm0 with hm' | hm'
  · rw [← hm']; simp; positivity
  have h3 : (N : ℝ) ^ 2 * (m * ((1 / 16 - ε) * m - ε * B)) ≤ 0 := by nlinarith
  have h4 : m * ((1 / 16 - ε) * m - ε * B) ≤ 0 := by
    by_contra hc; push_neg at hc
    have := mul_pos (pow_pos hN 2) hc
    linarith
  have h5 : (1 / 16 - ε) * m - ε * B ≤ 0 := by
    by_contra hc; push_neg at hc
    have := mul_pos hm' hc
    linarith
  linarith
