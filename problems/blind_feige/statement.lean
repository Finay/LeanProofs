theorem FG.feige : ∀ (n : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (X : Fin n → Ω → ℝ), FG.Hyp μ X →
    Real.exp (-1) ≤ (μ {ω | ∑ i, X i ω < n + 1}).toReal := by sorry
