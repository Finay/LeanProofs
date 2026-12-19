import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

theorem CGSol.S_E786_prime_overlap.solution (F : Finset ℕ) (hF : ∀ f ∈ F, f.Prime) :
    ∑ f ∈ F, ∑ g ∈ F, (1 : ℝ) / (Nat.lcm f g) ≤
      1 * (∑ f ∈ F, (1 : ℝ) / f) + (∑ f ∈ F, (1 : ℝ) / f) ^ 2 := by
  have key : ∀ f ∈ F, ∀ g ∈ F, (1 : ℝ) / (Nat.lcm f g) ≤
      (if f = g then (1 : ℝ) / f else 0) + (1 / f) * (1 / g) := by
    intro f hf g hg
    have hf0 : (0 : ℝ) < f := by exact_mod_cast (hF f hf).pos
    have hg0 : (0 : ℝ) < g := by exact_mod_cast (hF g hg).pos
    by_cases hfg : f = g
    · subst hfg
      simp only [Nat.lcm_self, if_true]
      have : (0 : ℝ) ≤ 1 / f * (1 / f) := by positivity
      linarith
    · rw [if_neg hfg, (Nat.coprime_primes (hF f hf) (hF g hg)).2 hfg |>.lcm_eq_mul]
      push_cast
      rw [zero_add, one_div_mul_one_div]
  calc ∑ f ∈ F, ∑ g ∈ F, (1 : ℝ) / (Nat.lcm f g)
      ≤ ∑ f ∈ F, ∑ g ∈ F, ((if f = g then (1 : ℝ) / f else 0) + (1 / f) * (1 / g)) := by
        apply Finset.sum_le_sum; intro f hf
        apply Finset.sum_le_sum; intro g hg
        exact key f hf g hg
    _ = 1 * (∑ f ∈ F, (1 : ℝ) / f) + (∑ f ∈ F, (1 : ℝ) / f) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, sq, Finset.sum_mul_sum, one_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro f hf
        simp [hf]
