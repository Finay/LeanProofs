import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Definitions.Def_E786_DisproofDefs
import CG.Util
import Solutions.S_E786_witnesses_lower

open E786

theorem E786.witnesses_lower (d : ℕ) (A : Finset ℕ) (N x y r : ℕ) (hd : 0 < d) (hx : 0 < x)
    (hxy : x ≤ y) (hr : y ≤ r * x) (hgx : Good d A N x) (hgy : Good d A N y) :
    (N : ℝ) / y * (1 - (1 + r : ℝ) / d) - 1 ≤ (witnesses A N x y).card := by
  cg_exact_reverting @_root_.CGSol.S_E786_witnesses_lower.solution
