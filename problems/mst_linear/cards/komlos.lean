theorem MSTUB.komlos :
    ∃ C : ℕ, ∀ (n m q : ℕ) (ends : Fin m → Fin n × Fin n) (F : Finset (Fin m)),
      MSTUB.IsForest ends F → ∀ qs : Fin q → Fin n × Fin n,
      ∃ T : MSTUB.DTree m (Fin q → Option (Fin m)),
        ∀ w : Fin m → ℝ, Function.Injective w →
          T.cost w ≤ C * (n + q) ∧
          ∀ i : Fin q,
            (T.eval w i = none ↔ ∀ e, ¬ MSTUB.OnPath ends F (qs i).1 (qs i).2 e) ∧
            ∀ e, T.eval w i = some e →
              MSTUB.OnPath ends F (qs i).1 (qs i).2 e ∧
              ∀ f, MSTUB.OnPath ends F (qs i).1 (qs i).2 f → w f ≤ w e := by sorry
