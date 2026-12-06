import Mathlib.Tactic
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Algebra.Module.ZLattice.Basic

namespace CGSol.S_Legendre_minkowski_ternary


open MeasureTheory

theorem solution (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.det ≠ 0) (r : ℝ)
    (hr : 0 < r) (hvol : 6 * |M.det| < Real.pi * r ^ 3) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ ∑ i, (M.mulVec (fun j => (v j : ℝ)) i) ^ 2 < r ^ 2 := by
  classical
  let b := Pi.basisFun ℝ (Fin 3)
  have fund := ZSpan.isAddFundamentalDomain' b (volume : Measure (Fin 3 → ℝ))
  have hF : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have h1 : Matrix.of ⇑(Pi.basisFun ℝ (Fin 3)) = 1 := by
      ext i j
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    simp [b, h1]
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  let T : Set (Fin 3 → ℝ) := (WithLp.toLp 2) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r
  let s : Set (Fin 3 → ℝ) := (Matrix.toLin' M) ⁻¹' T
  have hmem : ∀ x, x ∈ s ↔ ∑ i, (M.mulVec x i) ^ 2 < r ^ 2 := by
    intro x
    simp only [s, T, Set.mem_preimage, Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq,
      Matrix.toLin'_apply, Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_lt' hr
  have hsymm : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    rw [hmem] at hx ⊢
    simpa [Matrix.mulVec_neg] using hx
  have hconv : Convex ℝ s := by
    have hT : Convex ℝ T :=
      (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) r).linear_preimage
        (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
    exact hT.linear_preimage _
  have hvolT : volume T = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    rw [(PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet, EuclideanSpace.volume_ball_fin_three]
  have hdet' : LinearMap.det (Matrix.toLin' M) ≠ 0 := by rwa [LinearMap.det_toLin']
  have hvols : volume s =
      ENNReal.ofReal |M.det⁻¹| * (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
    rw [MeasureTheory.Measure.addHaar_preimage_linearMap _ hdet', LinearMap.det_toLin', hvolT]
  have key : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin 3 → ℝ)
      < volume s := by
    rw [hF, hvols, Module.finrank_fin_fun]
    rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (abs_nonneg _), one_mul,
      show (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 by rw [ENNReal.ofReal_ofNat]; norm_num,
      ENNReal.ofReal_lt_ofReal_iff (by positivity), abs_inv]
    have hd : 0 < |M.det| := abs_pos.2 hM
    rw [inv_mul_eq_div, lt_div_iff₀ hd]
    nlinarith
  obtain ⟨x, hx0, hxs⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund hsymm hconv key
  have hxmem : (x : Fin 3 → ℝ) ∈ Submodule.span ℤ (Set.range b) := x.2
  rw [b.mem_span_iff_repr_mem ℤ] at hxmem
  choose v hv using hxmem
  have hxv : (x : Fin 3 → ℝ) = fun j => (v j : ℝ) := by
    funext j
    have := hv j
    simp [b] at this
    exact this.symm
  refine ⟨v, ?_, ?_⟩
  · intro hv0
    apply hx0
    ext1
    rw [hxv, hv0]
    funext j
    simp
  · have := (hmem _).1 hxs
    rwa [hxv] at this


end CGSol.S_Legendre_minkowski_ternary
