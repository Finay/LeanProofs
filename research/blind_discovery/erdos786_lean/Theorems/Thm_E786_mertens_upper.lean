import Mathlib.NumberTheory.Primorial
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import CG.Util
import Solutions.S_E786_mertens_upper

theorem E786.mertens_upper (X : ℕ) (hX : 2 ≤ X) :
    ∑ p ∈ (Finset.Ioc X (X ^ 3)).filter Nat.Prime, (1 : ℝ) / p ≤ 20 := by
  cg_exact_reverting @_root_.CGSol.S_E786_mertens_upper.solution
