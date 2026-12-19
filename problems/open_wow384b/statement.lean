theorem WOW.conjecture384b :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → 2 < n →
      2 * WOW.gamma2 G + (WOW.triangleCounts G).card ≤ 2 * n := by sorry
