theorem SC.schmeisser : ∀ p : Polynomial ℂ, 2 ≤ p.natDegree → (∀ z ∈ SC.zeros p, ‖z‖ ≤ 1) →
    ∀ ξ ∈ convexHull ℝ (SC.zeros p), ∃ ζ ∈ SC.zeros (Polynomial.derivative p), ‖ξ - ζ‖ ≤ 1 := by sorry
