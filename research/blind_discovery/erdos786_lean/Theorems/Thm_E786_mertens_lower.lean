import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.BigOperators.Field
import CG.Util
import Solutions.S_E786_mertens_lower

theorem E786.mertens_lower (p : ℕ) (hp : 2 ^ 120 ≤ p) :
    1 / 60 ≤ ∑ q ∈ (Finset.range p).filter (fun q => q.Prime ∧ p < q ^ 3 ∧ 4 * q ^ 2 ≤ p),
      (1 : ℝ) / q := by
  cg_exact_reverting @_root_.CGSol.S_E786_mertens_lower.solution
