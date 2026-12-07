import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.Def_MSTUB_CertRun
import Definitions.Def_MSTUB_Rounds
import CG.Util
import Solutions.S_MSTUB_sum_size_half
open Classical

theorem MSTUB.sum_size_half {ι : Type} (s : Finset ι) (pc kc : ι → ℝ) (p k : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ pc i) (hk : ∀ i ∈ s, 0 ≤ kc i)
    (hP : ∑ i ∈ s, pc i ≤ p / 4) (hK : ∑ i ∈ s, kc i ≤ k) :
    ∑ i ∈ s, (pc i + Real.sqrt (kc i * pc i)) ≤ (p + Real.sqrt (k * p)) / 2 := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_sum_size_half.solution
