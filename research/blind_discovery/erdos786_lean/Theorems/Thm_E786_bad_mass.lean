import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic
import Definitions.Def_E786_DisproofDefs
import CG.Util
import Solutions.S_E786_bad_mass

open E786

theorem E786.bad_mass (A : Finset ℕ) (N : ℕ) (ε B : ℝ) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hE : ((Finset.Icc 1 N \ A).card : ℝ) ≤ ε * N)
    (F : Finset ℕ) (hF0 : ∀ f ∈ F, 0 < f) (hbad : ∀ f ∈ F, ¬ Good 4 A N f)
    (hlcm : ∑ f ∈ F, ∑ g ∈ F, (1 : ℝ) / (Nat.lcm f g) ≤
      B * (∑ f ∈ F, (1 : ℝ) / f) + (∑ f ∈ F, (1 : ℝ) / f) ^ 2) :
    (1 / 16 - ε) * (∑ f ∈ F, (1 : ℝ) / f) ≤ ε * B := by
  cg_exact_reverting @_root_.CGSol.S_E786_bad_mass.solution
