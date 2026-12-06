theorem SylvesterGallai.main (S : Finset (ℝ × ℝ))
    (h : ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S,
      (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) ≠ 0) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∀ r ∈ S,
      (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) = 0 → r = p ∨ r = q := by sorry
