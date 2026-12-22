theorem BJ.bougard_joret :
    ∀ n α k : ℕ, 2 ≤ α → 3 ≤ k → 2 * α ≤ n → α + k ≤ n → n ≤ k * α →
      ∃ G : SimpleGraph (Fin n), BJ.KConnected G k ∧ G.indepNum = α ∧
        BJ.edgeCount G ≤ (n * k + 1) / 2 := by sorry
