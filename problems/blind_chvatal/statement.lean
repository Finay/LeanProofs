theorem CHV.chvatal :
    ∀ (n : ℕ) (D : Finset (Finset (Fin n))), 0 < n → CHV.IsDownset D →
      ∃ i : Fin n, ∀ F : Finset (Finset (Fin n)), F ⊆ D → CHV.Intersecting F →
        F.card ≤ (CHV.star D i).card := by sorry
