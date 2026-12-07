theorem MSTB.sub_alpha :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n),
      ∃ T : MSTB.DTree m (Finset (Fin m)),
        ∀ w : Fin m → ℝ, Function.Injective w →
          (T.cost w : ℝ) ≤ ε * m * MSTB.alpha m n + C * m ∧ MSTB.IsMSF ends w (T.eval w) := by sorry
