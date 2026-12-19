theorem WOW.conjecture402 :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → 2 < n →
      WOW.gamma2 G ≤ 2 * (WOW.isolatesMinDeg G + WOW.oneMaxNbr G + WOW.gammaT G) := by sorry
