import Mathlib.Tactic
import CG.Util
import Solutions.S_SylvesterGallai_main

theorem SylvesterGallai.main (S : Finset (ℝ × ℝ))
    (h : ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S,
      (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) ≠ 0) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∀ r ∈ S,
      (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) = 0 → r = p ∨ r = q := by
  cg_exact_reverting @_root_.CGSol.S_SylvesterGallai_main.solution
