theorem MSTUB.certificate :
    ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n),
      (∀ v : Fin n, ∃ e, (ends e).1 = v ∨ (ends e).2 = v) →
      ∃ T : MSTUB.OTree m (Finset (Fin m)),
        ∀ w : Fin m → ℝ, Function.Injective w →
          MSTUB.IsForest ends (T.eval w) ∧
          (T.cmps w : ℝ) ≤ Cε * m ∧
          (((T.eval w).card + (MSTUB.unsupported ends w (T.eval w)).card + T.oracleEdges w : ℕ) : ℝ)
            ≤ ε * m + Cε * Real.sqrt (n * m) := by sorry
