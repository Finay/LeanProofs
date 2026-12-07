import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.Def_MSTUB_CertP
import CG.Util
import Solutions.S_MSTUB_cert_level
open Classical

theorem MSTUB.cert_level : ∃ (A : ℝ) (a c : ℕ), 0 ≤ A ∧ ∀ γ : ℕ, 1 ≤ γ → ∀ B g : ℕ → ℝ,
    (∀ d, 0 ≤ B d) → (∀ d, 0 ≤ g d) →
    (∀ d : ℕ, 1 ≤ d → (c : ℝ) * ((γ : ℝ) * d) ^ a + B (d + 1) / 2 ≤ B d) →
    (∀ d : ℕ, 1 ≤ d → 64 / ((γ : ℝ) * (d : ℝ) ^ 2) + g (d + 1) ≤ g d) →
    ∀ (m d : ℕ), 1 ≤ d → ∀ I : MSTUB.CertInst m, (∀ e, (I.record e).length ≤ 2 * (d - 1)) →
      (∀ I' : MSTUB.CertInst m, I'.p < I.p → (∀ e, (I'.record e).length ≤ 2 * d) →
        ∃ T' : MSTUB.OTree m (Finset (Fin I'.k) × Finset (Fin I'.k) × (Fin I'.k → ℕ)),
          MSTUB.CertSpecP A B g (d + 1) I' T') →
      ∃ T : MSTUB.OTree m (Finset (Fin I.k) × Finset (Fin I.k) × (Fin I.k → ℕ)),
        MSTUB.CertSpecP A B g d I T := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_cert_level.solution
