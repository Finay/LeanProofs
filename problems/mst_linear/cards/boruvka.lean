theorem MSTUB.boruvka_bound :
    ∃ C : ℕ, ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n),
      ∃ T : MSTUB.DTree m (Finset (Fin m)),
        ∀ w : Fin m → ℝ, Function.Injective w →
          T.cost w ≤ C * m * (Nat.log 2 n + 1) ∧ MSTUB.IsMSF ends w (T.eval w) := by sorry
