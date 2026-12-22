theorem LTC.regular_counterexamples :
    ∀ t : ℕ, 3 ≤ t → ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ ∃ G : SimpleGraph (Fin n),
      G.Connected ∧ LTC.IsRegular G t ∧
        ∃ k : ℕ, LTC.TotalColorable G k ∧ ¬ LTC.TotalChoosable G k := by sorry
