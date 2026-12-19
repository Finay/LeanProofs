import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic
import CG.Util
import Solutions.S_E786_pair_overlap

theorem E786.pair_overlap (W : Finset (ℕ × ℕ)) (Δ : ℝ)
    (hW : ∀ w ∈ W, w.1.Prime ∧ w.2.Prime ∧ w.1 < w.2)
    (hdeg : ∀ s : ℕ, ∑ w ∈ W.filter (fun w => w.1 = s ∨ w.2 = s),
        (1 : ℝ) / (w.1 * w.2 / s) ≤ Δ) :
    ∑ f ∈ W.image (fun w => w.1 * w.2), ∑ g ∈ W.image (fun w => w.1 * w.2),
        (1 : ℝ) / (Nat.lcm f g) ≤
      (1 + 2 * Δ) * (∑ f ∈ W.image (fun w => w.1 * w.2), (1 : ℝ) / f) +
        (∑ f ∈ W.image (fun w => w.1 * w.2), (1 : ℝ) / f) ^ 2 := by
  cg_exact_reverting @_root_.CGSol.S_E786_pair_overlap.solution
