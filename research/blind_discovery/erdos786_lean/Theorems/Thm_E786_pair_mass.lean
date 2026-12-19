import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.BigOperators.Field
import Definitions.Def_E786_DisproofDefs
import CG.Util
import Solutions.S_E786_pair_mass

open E786

theorem E786.pair_mass (p : ℕ) (hp : 2 ^ 120 ≤ p) :
    1 / (300 * (Nat.log 2 p : ℝ)) ≤ ∑ w ∈ pairFamily p, (1 : ℝ) / (w.1 * w.2) := by
  cg_exact_reverting @_root_.CGSol.S_E786_pair_mass.solution
