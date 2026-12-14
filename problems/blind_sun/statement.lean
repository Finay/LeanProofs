theorem SUN.central_binomial_congruence :
    ∀ p : ℕ, p.Prime → 5 < p →
      SUN.QCong p 2
        (∑ k ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((k : ℚ) ^ 4 * ((2 * k).choose k : ℚ)))
        (SUN.harm 1 (p - 1) / (p : ℚ) ^ 3 - 7 / 45 * (p : ℚ) * bernoulli (p - 5)) := by sorry
