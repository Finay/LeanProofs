import Mathlib.Tactic
import CG.Util
import Solutions.S_Imo2001Q6_main

theorem Imo2001Q6.main (a b c d : ℤ) (hd : 0 < d) (hdc : d < c) (hcb : c < b) (hba : b < a)
    (h : a * c + b * d = (b + d + a - c) * (b + d - a + c)) :
    ¬ Prime (a * b + c * d) := by
  cg_exact_reverting @_root_.CGSol.S_Imo2001Q6_main.solution
