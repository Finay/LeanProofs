import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Definitions.Def_MSTUB_Defs

namespace MSTUB.SumLogAux

/-- `log (1 + s^2) ≤ s` for `s ≥ 0`, from `1 + s + s^2/2 + s^3/6 ≤ exp s`. -/
theorem log_one_add_sq_le (s : ℝ) (hs : 0 ≤ s) : Real.log (1 + s ^ 2) ≤ s := by
  have h := Real.sum_le_exp_of_nonneg hs 4
  simp [Finset.sum_range_succ, Nat.factorial] at h
  have h2 : 1 + s ^ 2 ≤ Real.exp s := by nlinarith [sq_nonneg (s - 3 / 2), sq_nonneg s]
  calc Real.log (1 + s ^ 2) ≤ Real.log (Real.exp s) :=
        Real.log_le_log (by positivity) h2
    _ = s := Real.log_exp s

theorem log_add_one_le_sqrt (x : ℝ) (hx : 0 ≤ x) : Real.log (x + 1) ≤ Real.sqrt x := by
  have := log_one_add_sq_le (Real.sqrt x) (Real.sqrt_nonneg x)
  rwa [Real.sq_sqrt hx, add_comm] at this

end MSTUB.SumLogAux

open MSTUB.SumLogAux in
theorem CGSol.S_MSTUB_sum_log_le_sqrt.solution (n : ℕ) (d : Fin n → ℕ) :
    ∑ v, Real.log (d v + 1) ≤ Real.sqrt (n * ∑ v, (d v : ℝ)) := by
  have h1 : ∑ v, Real.log (d v + 1) ≤ ∑ v, Real.sqrt (d v : ℝ) :=
    Finset.sum_le_sum fun v _ => log_add_one_le_sqrt _ (Nat.cast_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ))
    (fun v => Real.sqrt (d v : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hsq : ∀ v, Real.sqrt (d v : ℝ) ^ 2 = (d v : ℝ) := fun v => Real.sq_sqrt (Nat.cast_nonneg _)
  simp only [hsq] at hcs
  have h2 : ∑ v, Real.sqrt (d v : ℝ) ≤ Real.sqrt (n * ∑ v, (d v : ℝ)) :=
    Real.le_sqrt_of_sq_le hcs
  exact h1.trans h2
