import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Prime.Basic
import Definitions.Def_E786_DisproofDefs
import CG.Util
import Solutions.S_E786_zstar_step

open Classical
open E786

theorem E786.zstar_step (A : Finset ℕ) (N M κ p q r : ℕ) (hp : 2 ^ 20 ≤ p) (hpM : 2 * p ≤ M)
    (hq3 : p < q ^ 3) (hq2 : 4 * q ^ 2 ≤ p) (hr1 : p < 2 * q * r) (hr2 : q * r ≤ 2 * p)
    (hpg : Good 4 A N p) (hqZ : InZstar A N M κ q) (hrZ : InZstar A N M κ r)
    (hqr : Good 4 A N (q * r)) : InZstar A N M κ p := by
  cg_exact_reverting @_root_.CGSol.S_E786_zstar_step.solution
