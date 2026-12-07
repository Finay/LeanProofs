import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.Def_MSTUB_CertRun
import Definitions.Def_MSTUB_Rounds
open Classical

theorem CGSol.S_MSTUB_sum_size_half.solution {ι : Type} (s : Finset ι) (pc kc : ι → ℝ) (p k : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ pc i) (hk : ∀ i ∈ s, 0 ≤ kc i)
    (hP : ∑ i ∈ s, pc i ≤ p / 4) (hK : ∑ i ∈ s, kc i ≤ k) :
    ∑ i ∈ s, (pc i + Real.sqrt (kc i * pc i)) ≤ (p + Real.sqrt (k * p)) / 2 := by
  set P : ℝ := ∑ i ∈ s, pc i with hPdef
  set K : ℝ := ∑ i ∈ s, kc i with hKdef
  have hP0 : 0 ≤ P := Finset.sum_nonneg hp
  have hK0 : 0 ≤ K := Finset.sum_nonneg hk
  have hp0 : 0 ≤ p := by linarith
  have hk0 : 0 ≤ k := by linarith
  rw [Finset.sum_add_distrib]
  have hsplit : ∑ i ∈ s, Real.sqrt (kc i * pc i)
      = ∑ i ∈ s, Real.sqrt (max (kc i) 0) * Real.sqrt (max (pc i) 0) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [max_eq_left (hk i hi), max_eq_left (hp i hi)]
    exact Real.sqrt_mul (hk i hi) _
  have hcs := Real.sum_sqrt_mul_sqrt_le s (f := fun i => max (kc i) 0) (g := fun i => max (pc i) 0)
    (fun _ => le_max_right _ _) (fun _ => le_max_right _ _)
  have hKe : ∑ i ∈ s, max (kc i) 0 = K :=
    Finset.sum_congr rfl (fun i hi => max_eq_left (hk i hi))
  have hPe : ∑ i ∈ s, max (pc i) 0 = P :=
    Finset.sum_congr rfl (fun i hi => max_eq_left (hp i hi))
  simp only [hKe, hPe] at hcs
  have hsK : Real.sqrt K ≤ Real.sqrt k := Real.sqrt_le_sqrt hK
  have hsP : Real.sqrt P ≤ Real.sqrt p / 2 := by
    have h1 : (Real.sqrt p / 2) ^ 2 = p / 4 := by
      rw [div_pow, Real.sq_sqrt hp0]; norm_num
    calc Real.sqrt P ≤ Real.sqrt ((Real.sqrt p / 2) ^ 2) := Real.sqrt_le_sqrt (by rw [h1]; linarith)
      _ = Real.sqrt p / 2 := Real.sqrt_sq (by positivity)
  have hkp : Real.sqrt (k * p) = Real.sqrt k * Real.sqrt p := Real.sqrt_mul hk0 _
  have hprod : Real.sqrt K * Real.sqrt P ≤ Real.sqrt k * (Real.sqrt p / 2) :=
    mul_le_mul hsK hsP (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [hsplit, hkp]
  nlinarith [Real.sqrt_nonneg k, Real.sqrt_nonneg p]
