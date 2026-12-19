theorem E786.erdos_786 :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ E786.Admissible A ∧
        (1 - ε) * (N : ℝ) ≤ (A.card : ℝ) := by sorry
