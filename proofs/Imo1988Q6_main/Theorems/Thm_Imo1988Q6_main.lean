import Mathlib.Tactic
import CG.Util
import Solutions.S_Imo1988Q6_main

theorem Imo1988Q6.main (a b : ℕ) (h : a * b + 1 ∣ a ^ 2 + b ^ 2) :
    IsSquare ((a ^ 2 + b ^ 2) / (a * b + 1)) := by
  cg_exact_reverting @_root_.CGSol.S_Imo1988Q6_main.solution
