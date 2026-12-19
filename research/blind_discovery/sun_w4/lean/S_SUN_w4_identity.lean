import Definitions.Def_SUN_Defs
import Definitions.Def_SUN_W4Cert
import Theorems.Thm_SUN_w4_S_eq_T

theorem CGSol.S_SUN_w4_identity.solution : ∀ n : ℕ,
      17 * SUN.harm 4 n =
        36 * ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / ((k : ℚ) ^ 4 * ((2 * k).choose k : ℚ)) +
        ∑ k ∈ Finset.Icc 1 n,
          (1 / 2 * (SUN.harm 1 (k - 1) ^ 2 - SUN.harm 2 (k - 1))
            - 6 * SUN.harm 1 (k - 1) * (SUN.harm 1 (n + k) - SUN.harm 1 n)
            - SUN.harm 1 (k - 1) * (SUN.harm 1 n - SUN.harm 1 (n - k))
            + 6 * (SUN.harm 1 (n + k) - SUN.harm 1 n) * (SUN.harm 1 n - SUN.harm 1 (n - k))
            + 1 / 2 * (SUN.harm 1 n - SUN.harm 1 (n - k)) ^ 2
            - 11 / 2 * (SUN.harm 2 n - SUN.harm 2 (n - k)))
          / ((k : ℚ) ^ 2 * ((n + k).choose k : ℚ)) := by
  intro n
  have h := SUN.w4_S_eq_T n
  unfold SUN.w4S SUN.w4T SUN.w4F SUN.w4Q at h
  rw [h]
  ring
