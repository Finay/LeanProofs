import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.Def_MSTUB_CertP
import Theorems.Thm_MSTUB_cert_level_run
open Classical

theorem CGSol.S_MSTUB_cert_level.solution : ∃ (A : ℝ) (a c : ℕ), 0 ≤ A ∧ ∀ γ : ℕ, 1 ≤ γ → ∀ B g : ℕ → ℝ,
    (∀ d, 0 ≤ B d) → (∀ d, 0 ≤ g d) →
    (∀ d : ℕ, 1 ≤ d → (c : ℝ) * ((γ : ℝ) * d) ^ a + B (d + 1) / 2 ≤ B d) →
    (∀ d : ℕ, 1 ≤ d → 64 / ((γ : ℝ) * (d : ℝ) ^ 2) + g (d + 1) ≤ g d) →
    ∀ (m d : ℕ), 1 ≤ d → ∀ I : MSTUB.CertInst m, (∀ e, (I.record e).length ≤ 2 * (d - 1)) →
      (∀ I' : MSTUB.CertInst m, I'.p < I.p → (∀ e, (I'.record e).length ≤ 2 * d) →
        ∃ T' : MSTUB.OTree m (Finset (Fin I'.k) × Finset (Fin I'.k) × (Fin I'.k → ℕ)),
          MSTUB.CertSpecP A B g (d + 1) I' T') →
      ∃ T : MSTUB.OTree m (Finset (Fin I.k) × Finset (Fin I.k) × (Fin I.k → ℕ)),
        MSTUB.CertSpecP A B g d I T := by
  obtain ⟨A, C, a, hA, hC, hrun⟩ := MSTUB.cert_level_run
  refine ⟨A, a, ⌈C⌉₊, hA, ?_⟩
  intro γ hγ B g hB0 hg0 hB hg m d hd I hI hch
  obtain ⟨T, hT⟩ := hrun γ hγ (B (d + 1)) (g (d + 1)) (hB0 _) (hg0 _) m d hd I hI hch
  refine ⟨T, ?_⟩
  unfold MSTUB.CertSpecP
  intro w hw
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hT w hw
  have hs : 0 ≤ I.size := by unfold MSTUB.CertInst.size; positivity
  have hk : (0 : ℝ) ≤ I.k := Nat.cast_nonneg _
  have hγ' : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpow : 0 ≤ ((γ : ℝ) * d) ^ a := by positivity
  have hCc : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  have hBsz : B (d + 1) / 2 * I.size + C * ((γ : ℝ) * d) ^ a * I.size ≤ B d * I.size := by
    have h0 := hB d hd
    have h' : B (d + 1) / 2 + C * ((γ : ℝ) * d) ^ a ≤ B d := by nlinarith
    nlinarith
  have hγd2 : 0 < (γ : ℝ) * (d : ℝ) ^ 2 := by positivity
  have hγd3 : 0 < (γ : ℝ) * (d : ℝ) ^ 3 := by positivity
  have h23 : (γ : ℝ) * (d : ℝ) ^ 2 ≤ (γ : ℝ) * (d : ℝ) ^ 3 := by
    have : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := pow_le_pow_right₀ hd' (by norm_num)
    nlinarith
  have hgd := hg d hd
  have hg4 : 4 * (I.k : ℝ) / ((γ : ℝ) * (d : ℝ) ^ 3) + g (d + 1) * I.k ≤ g d * I.k := by
    have e1 : 4 / ((γ : ℝ) * (d : ℝ) ^ 3) ≤ 64 / ((γ : ℝ) * (d : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ hγd3 hγd2]; nlinarith
    have e2 : 4 / ((γ : ℝ) * (d : ℝ) ^ 3) + g (d + 1) ≤ g d := by linarith
    calc 4 * (I.k : ℝ) / ((γ : ℝ) * (d : ℝ) ^ 3) + g (d + 1) * I.k
        = (4 / ((γ : ℝ) * (d : ℝ) ^ 3) + g (d + 1)) * I.k := by ring
      _ ≤ g d * I.k := mul_le_mul_of_nonneg_right e2 hk
  have hg24 : 24 * (I.k : ℝ) / ((γ : ℝ) * (d : ℝ) ^ 2) + g (d + 1) * I.k ≤ g d * I.k := by
    have e1 : 24 / ((γ : ℝ) * (d : ℝ) ^ 2) ≤ 64 / ((γ : ℝ) * (d : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right (by norm_num) hγd2.le
    have e2 : 24 / ((γ : ℝ) * (d : ℝ) ^ 2) + g (d + 1) ≤ g d := by linarith
    calc 24 * (I.k : ℝ) / ((γ : ℝ) * (d : ℝ) ^ 2) + g (d + 1) * I.k
        = (24 / ((γ : ℝ) * (d : ℝ) ^ 2) + g (d + 1)) * I.k := by ring
      _ ≤ g d * I.k := mul_le_mul_of_nonneg_right e2 hk
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
