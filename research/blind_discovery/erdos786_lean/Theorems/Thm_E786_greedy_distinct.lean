import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Definitions.Def_E786_DisproofDefs
import CG.Util
import Solutions.S_E786_greedy_distinct

open E786

theorem E786.greedy_distinct (A : Finset ℕ) (N a : ℕ) (ha : a ∈ A) (l : List (ℕ × ℕ))
    (hprod : (a : ℚ) = (l.map fun e => (e.1 : ℚ) / e.2).prod)
    (hT : ∀ e ∈ l, 2 * l.length + 1 ≤ (witnesses A N e.1 e.2).card) :
    ¬ E786.Admissible A := by
  cg_exact_reverting @_root_.CGSol.S_E786_greedy_distinct.solution
