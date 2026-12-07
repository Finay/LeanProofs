import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.Def_MSTUB_CertP
import CG.Util
import Solutions.S_MSTUB_cert_level_run
open Classical

theorem MSTUB.cert_level_run : ∃ (A C : ℝ) (a : ℕ), 0 ≤ A ∧ 0 ≤ C ∧
    ∀ γ : ℕ, 1 ≤ γ → ∀ Bc gc : ℝ, 0 ≤ Bc → 0 ≤ gc →
    ∀ (m d : ℕ), 1 ≤ d → ∀ I : MSTUB.CertInst m, (∀ e, (I.record e).length ≤ 2 * (d - 1)) →
      (∀ I' : MSTUB.CertInst m, I'.p < I.p → (∀ e, (I'.record e).length ≤ 2 * d) →
        ∃ T' : MSTUB.OTree m (Finset (Fin I'.k) × Finset (Fin I'.k) × (Fin I'.k → ℕ)),
          MSTUB.CertSpecP A (fun _ => Bc) (fun _ => gc) 0 I' T') →
      ∃ T : MSTUB.OTree m (Finset (Fin I.k) × Finset (Fin I.k) × (Fin I.k → ℕ)),
        ∀ w : Fin m → ℝ, Function.Injective w →
          MSTUB.IsForest I.ends (T.eval w).1 ∧
          (∀ e ∈ (T.eval w).1, I.Adm w e) ∧
          (∀ e ∈ (T.eval w).2.1, ¬ I.Adm w e ∧ (T.eval w).2.2 e = I.badPos w e) ∧
          (((MSTUB.unsupported I.ends (w ∘ I.lab) (T.eval w).1 \ (T.eval w).2.1).card : ℝ)
            ≤ Bc / 2 * I.size + gc * I.k + C * ((γ : ℝ) * d) ^ a * I.size
              + 4 * I.k / ((γ : ℝ) * (d : ℝ) ^ 3)) ∧
          ((T.cmps w : ℝ) ≤ A * I.k + 3 * ∑ e ∈ (T.eval w).2.1, (I.firstBad w e : ℝ)
            + Bc / 2 * I.size + gc * I.k + C * ((γ : ℝ) * d) ^ a * I.size
              + 24 * I.k / ((γ : ℝ) * (d : ℝ) ^ 2)) ∧
          ((T.oracleEdges w : ℝ) ≤ Bc / 2 * I.size + gc * I.k + C * ((γ : ℝ) * d) ^ a * I.size
              + 4 * I.k / ((γ : ℝ) * (d : ℝ) ^ 3)) := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_cert_level_run.solution
