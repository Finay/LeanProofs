import CG.Util
import Definitions.Def_E786_Defs
import Solutions.S_E786_root_disproof

/-- The negation of the original card `E786.erdos_786`, restated verbatim from problems/blind_erdos786. -/
theorem E786.erdos_786_negated : ¬ ( 
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ E786.Admissible A ∧
        (1 - ε) * (N : ℝ) ≤ (A.card : ℝ) ) := E786.erdos_786_false

#print axioms E786.erdos_786_negated
#cg_assert_axioms E786.erdos_786_negated
