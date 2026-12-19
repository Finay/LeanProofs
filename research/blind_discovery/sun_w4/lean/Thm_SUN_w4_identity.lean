import Definitions.Def_SUN_Defs
import CG.Util
import Solutions.S_SUN_w4_identity

theorem SUN.w4_identity : ∀ n : ℕ,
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
  cg_exact_reverting @_root_.CGSol.S_SUN_w4_identity.solution
