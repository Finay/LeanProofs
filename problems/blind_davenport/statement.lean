theorem DAV.gao_geroldinger :
    ∀ (r : ℕ) (n : Fin r → ℕ), (∀ i, 1 < n i) → (∀ i j : Fin r, i ≤ j → n i ∣ n j) →
      ∀ S : Multiset (DAV.Grp n), DAV.ZeroSumFree S →
        Multiset.card S ≤ (∑ i, (n i - 1)) + (r - 1) := by sorry
