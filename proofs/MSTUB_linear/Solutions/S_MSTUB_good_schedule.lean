import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Definitions.Def_MSTUB_Defs

open Classical

theorem CGSol.S_MSTUB_good_schedule.solution (t m h : ℕ) (ht : 0 < t) (hh : 0 < h)
    (bad : Fin h → Fin m → Finset (Fin (t ^ 2))) (hbad : ∀ H e, (bad H e).card ≤ 2 * t) :
    ∃ ρ : Fin m → Fin (t ^ 2), ∀ H,
      ((Finset.univ.filter (fun e => ρ e ∈ bad H e)).card : ℝ) * Real.log 2
        ≤ Real.log h + 2 * m / t := by
  -- weight of a schedule for a history: 2 ^ (number of bad edges)
  set g : Fin h → (Fin m → Fin (t ^ 2)) → ℝ :=
    fun H ρ => ∏ e, (if ρ e ∈ bad H e then (2 : ℝ) else 1) with hg
  have hpow : ∀ H ρ, (2 : ℝ) ^ (Finset.univ.filter (fun e => ρ e ∈ bad H e)).card = g H ρ := by
    intro H ρ
    simp only [hg, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
  have hgnn : ∀ H ρ, 0 ≤ g H ρ := by
    intro H ρ
    exact Finset.prod_nonneg (fun e _ => by split_ifs <;> norm_num)
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  -- the sum over all schedules factorizes
  have hsumH : ∀ H, ∑ ρ : Fin m → Fin (t ^ 2), g H ρ ≤ ((t : ℝ) ^ 2 + 2 * t) ^ m := by
    intro H
    have hfac : ∑ ρ : Fin m → Fin (t ^ 2), g H ρ
        = ∏ e : Fin m, ∑ j : Fin (t ^ 2), (if j ∈ bad H e then (2 : ℝ) else 1) := by
      rw [Fintype.prod_sum]
    rw [hfac]
    calc ∏ e : Fin m, ∑ j : Fin (t ^ 2), (if j ∈ bad H e then (2 : ℝ) else 1)
        ≤ ∏ _e : Fin m, ((t : ℝ) ^ 2 + 2 * t) := by
          apply Finset.prod_le_prod
          · intro e _
            exact Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)
          · intro e _
            have hj : ∀ j : Fin (t ^ 2), (if j ∈ bad H e then (2 : ℝ) else 1)
                = 1 + (if j ∈ bad H e then (1 : ℝ) else 0) := by
              intro j; split_ifs <;> norm_num
            simp only [hj, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, Finset.sum_boole, nsmul_eq_mul, mul_one]
            have hc : (Finset.univ.filter (fun j => j ∈ bad H e)).card = (bad H e).card := by
              congr 1; ext j; simp
            rw [hc]
            have := hbad H e
            have h2 : ((bad H e).card : ℝ) ≤ 2 * t := by exact_mod_cast this
            push_cast
            linarith
      _ = ((t : ℝ) ^ 2 + 2 * t) ^ m := by simp [Finset.prod_const]
  -- average over schedules
  set c : ℝ := h * (1 + 2 / (t : ℝ)) ^ m with hc
  have : Nonempty (Fin (t ^ 2)) := ⟨⟨0, pow_pos ht 2⟩⟩
  have hcard : ∑ _ρ : Fin m → Fin (t ^ 2), c = h * ((t : ℝ) ^ 2 + 2 * t) ^ m := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, hc]
    push_cast
    have : ((t : ℝ) ^ 2) ^ m * (1 + 2 / (t : ℝ)) ^ m = ((t : ℝ) ^ 2 + 2 * t) ^ m := by
      rw [← mul_pow]; congr 1; field_simp
    rw [← this]; ring
  have hle : ∑ ρ : Fin m → Fin (t ^ 2), ∑ H, g H ρ ≤ ∑ _ρ : Fin m → Fin (t ^ 2), c := by
    rw [Finset.sum_comm, hcard]
    calc ∑ H, ∑ ρ : Fin m → Fin (t ^ 2), g H ρ ≤ ∑ _H : Fin h, ((t : ℝ) ^ 2 + 2 * t) ^ m :=
          Finset.sum_le_sum (fun H _ => hsumH H)
      _ = h * ((t : ℝ) ^ 2 + 2 * t) ^ m := by simp
  obtain ⟨ρ, -, hρ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hle
  refine ⟨ρ, fun H => ?_⟩
  set X := (Finset.univ.filter (fun e => ρ e ∈ bad H e)).card with hX
  have h1 : (2 : ℝ) ^ X ≤ c := by
    rw [hpow]
    exact le_trans (Finset.single_le_sum (fun H' _ => hgnn H' ρ) (Finset.mem_univ H)) hρ
  have h2 : c ≤ h * Real.exp (2 * m / t) := by
    rw [hc]
    apply mul_le_mul_of_nonneg_left _ hhR.le
    have hb : 1 + 2 / (t : ℝ) ≤ Real.exp (2 / t) := by
      have := Real.add_one_le_exp (2 / (t : ℝ)); linarith
    calc (1 + 2 / (t : ℝ)) ^ m ≤ Real.exp (2 / t) ^ m :=
          pow_le_pow_left₀ (by positivity) hb m
      _ = Real.exp (2 * m / t) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : Real.log ((2 : ℝ) ^ X) ≤ Real.log (h * Real.exp (2 * m / t)) :=
    Real.log_le_log (by positivity) (le_trans h1 h2)
  rw [Real.log_pow, Real.log_mul hhR.ne' (Real.exp_pos _).ne', Real.log_exp] at h3
  exact h3
