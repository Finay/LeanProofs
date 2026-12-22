theorem TQ.tang_conjecture : ∀ m s : ℕ, m % 4 = 1 → 1 < m → s ≤ (m - 1) / 4 →
    TQ.Cong (TQ.qintPoly m * (Polynomial.cyclotomic m ℚ) ^ 2) (TQ.lhs m s) (TQ.rhs m s) := by sorry
