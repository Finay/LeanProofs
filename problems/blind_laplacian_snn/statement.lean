theorem LS.no_Snn : ∀ n : ℕ, 2 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (G.lapMatrix ℝ).charpoly ≠ LS.snnPoly n := by sorry
