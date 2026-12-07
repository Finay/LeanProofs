import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Definitions.Def_MSTUB_Defs

namespace MSTUB.LogChooseAux

/-- `log (1 + s^2) ≤ s` for `s ≥ 0`, from `1 + s + s^2/2 + s^3/6 ≤ exp s`. -/
theorem log_one_add_sq_le (s : ℝ) (hs : 0 ≤ s) : Real.log (1 + s ^ 2) ≤ s := by
  have h := Real.sum_le_exp_of_nonneg hs 4
  simp [Finset.sum_range_succ, Nat.factorial] at h
  have h2 : 1 + s ^ 2 ≤ Real.exp s := by nlinarith [sq_nonneg (s - 3 / 2), sq_nonneg s]
  calc Real.log (1 + s ^ 2) ≤ Real.log (Real.exp s) :=
        Real.log_le_log (by positivity) h2
    _ = s := Real.log_exp s

/-- One term of the binomial expansion. -/
theorem choose_mul_le (n m : ℕ) :
    (m + n).choose n * (m ^ m * n ^ n) ≤ (m + n) ^ (m + n) := by
  rw [add_pow]
  have hmem : m ∈ Finset.range (m + n + 1) := Finset.mem_range.2 (by omega)
  have := Finset.single_le_sum (f := fun k => m ^ k * n ^ (m + n - k) * (m + n).choose k)
    (fun _ _ => Nat.zero_le _) hmem
  simp only [Nat.add_sub_cancel_left, Nat.cast_id] at this ⊢
  rw [Nat.choose_symm_add] at this
  calc (m + n).choose n * (m ^ m * n ^ n) = m ^ m * n ^ n * (m + n).choose n := by ring
    _ ≤ _ := this

end MSTUB.LogChooseAux

open MSTUB.LogChooseAux in
theorem CGSol.S_MSTUB_log_choose_le.solution (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    Real.log ((m + n).choose n) ≤ 2 * Real.sqrt (m * n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hC : (0 : ℝ) < (m + n).choose n := by
    exact_mod_cast Nat.choose_pos (by omega)
  -- log of the binomial bound
  have hbin : ((m + n).choose n : ℝ) * ((m : ℝ) ^ m * (n : ℝ) ^ n) ≤ ((m : ℝ) + n) ^ (m + n) := by
    exact_mod_cast choose_mul_le n m
  have hlog := Real.log_le_log (by positivity) hbin
  rw [Real.log_mul hC.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  -- set a = √m, b = √n
  set a := Real.sqrt m with ha
  set b := Real.sqrt n with hb
  have ha0 : 0 < a := Real.sqrt_pos.2 hmR
  have hb0 : 0 < b := Real.sqrt_pos.2 hnR
  have ha2 : a ^ 2 = m := Real.sq_sqrt hmR.le
  have hb2 : b ^ 2 = n := Real.sq_sqrt hnR.le
  have hsq : Real.sqrt (m * n) = a * b := by rw [ha, hb, Real.sqrt_mul hmR.le]
  -- log(m+n) - log n = log (1 + (a/b)^2)
  have e1 : Real.log ((m : ℝ) + n) - Real.log n = Real.log (1 + (a / b) ^ 2) := by
    rw [← Real.log_div (by positivity) hnR.ne', div_pow, ha2, hb2]
    congr 1; field_simp; ring
  have e2 : Real.log ((m : ℝ) + n) - Real.log m = Real.log (1 + (b / a) ^ 2) := by
    rw [← Real.log_div (by positivity) hmR.ne', div_pow, ha2, hb2]
    congr 1; field_simp
  have i1 := log_one_add_sq_le (a / b) (by positivity)
  have i2 := log_one_add_sq_le (b / a) (by positivity)
  have k1 : (n : ℝ) * Real.log (1 + (a / b) ^ 2) ≤ a * b := by
    calc (n : ℝ) * Real.log (1 + (a / b) ^ 2) ≤ n * (a / b) :=
          mul_le_mul_of_nonneg_left i1 hnR.le
      _ = a * b := by rw [← hb2]; field_simp
  have k2 : (m : ℝ) * Real.log (1 + (b / a) ^ 2) ≤ a * b := by
    calc (m : ℝ) * Real.log (1 + (b / a) ^ 2) ≤ m * (b / a) :=
          mul_le_mul_of_nonneg_left i2 hmR.le
      _ = a * b := by rw [← ha2]; field_simp
  rw [hsq]
  rw [← e1] at k1; rw [← e2] at k2
  nlinarith [k1, k2, hlog]
