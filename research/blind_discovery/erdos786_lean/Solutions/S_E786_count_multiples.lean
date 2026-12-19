import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

theorem CGSol.S_E786_count_multiples.solution (N : ℕ) (X : Finset ℕ) :
    (((Finset.Icc 1 N).filter (fun n => ∃ p ∈ X, p ∣ n)).card : ℝ) ≤
      N * ∑ p ∈ X, (1 : ℝ) / p := by
  classical
  have hsub : (Finset.Icc 1 N).filter (fun n => ∃ p ∈ X, p ∣ n) ⊆
      X.biUnion (fun p => (Finset.Ioc 0 N).filter (fun n => p ∣ n)) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, p, hp, hpn⟩ := hn
    rw [Finset.mem_biUnion]
    exact ⟨p, hp, Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨h1, h2⟩, hpn⟩⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : (((Finset.Icc 1 N).filter (fun n => ∃ p ∈ X, p ∣ n)).card : ℝ) ≤
      ∑ p ∈ X, ((N / p : ℕ) : ℝ) := by
    have : ((Finset.Icc 1 N).filter (fun n => ∃ p ∈ X, p ∣ n)).card ≤ ∑ p ∈ X, N / p := by
      refine h1.trans (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro p _
      exact Nat.Ioc_filter_dvd_card_eq_div N p
    exact_mod_cast this
  refine h2.trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  calc ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := Nat.cast_div_le
    _ = N * (1 / p) := by ring
