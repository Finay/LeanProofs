import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Theorems.Thm_Legendre_minkowski_ternary

namespace CGSol.S_Legendre_ankeny_lattice


theorem solution (m a : ℕ) (b h t : ℤ) (hm : 0 < m) (ha : 0 < a)
    (hdisc : (a : ℤ) * h - b ^ 2 = m) (ht : (m : ℤ) ∣ a * t ^ 2 + 1) :
    ∃ x y z : ℤ, (t * (a * x + b * y) + m * z) ^ 2 + (a * x ^ 2 + 2 * b * x * y + h * y ^ 2) = m := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set s : ℝ := Real.sqrt a with hs
  set u : ℝ := Real.sqrt m with hu
  have hs0 : 0 < s := Real.sqrt_pos.2 haR
  have hu0 : 0 < u := Real.sqrt_pos.2 hmR
  have hss : s ^ 2 = a := Real.sq_sqrt haR.le
  have huu : u ^ 2 = m := Real.sq_sqrt hmR.le
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![(t : ℝ) * a, (t : ℝ) * b, (m : ℝ); s, (b : ℝ) / s, 0; 0, u / s, 0]
  have hdet : M.det = m * u := by
    simp only [M, Matrix.det_fin_three]
    simp
    field_simp
  have hdet0 : M.det ≠ 0 := by rw [hdet]; positivity
  have hr : (0 : ℝ) < u * Real.sqrt 2 := by positivity
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hvol : 6 * |M.det| < Real.pi * (u * Real.sqrt 2) ^ 3 := by
    rw [hdet, abs_of_pos (by positivity)]
    have hpi := Real.pi_gt_three
    have e : Real.pi * (u * Real.sqrt 2) ^ 3 = (m * u) * (2 * Real.sqrt 2 * Real.pi) := by
      rw [← huu]; ring_nf; rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, h2]
      ring
    rw [e]
    have : (6 : ℝ) < 2 * Real.sqrt 2 * Real.pi := by nlinarith
    have hmu : 0 < (m : ℝ) * u := by positivity
    nlinarith
  obtain ⟨v, hv0, hvlt⟩ := Legendre.minkowski_ternary M hdet0 _ hr hvol
  set x := v 0
  set y := v 1
  set z := v 2
  set Q : ℤ := (t * (a * x + b * y) + m * z) ^ 2 + (a * x ^ 2 + 2 * b * x * y + h * y ^ 2) with hQ
  have hsum : ∑ i, (M.mulVec (fun j => (v j : ℝ)) i) ^ 2 = (Q : ℝ) := by
    simp only [Fin.sum_univ_three, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
      Matrix.head_fin_const, Matrix.tail_cons]
    have hh : (h : ℝ) = ((b : ℝ) ^ 2 + m) / a := by
      have : ((a : ℤ) * h - b ^ 2 : ℝ) = (m : ℝ) := by exact_mod_cast hdisc
      push_cast at this
      field_simp; linarith
    simp only [hQ, x, y, z]; push_cast
    rw [hh]
    field_simp
    linear_combination ((a : ℝ) * (v 1 : ℝ) ^ 2) * huu
      + ((a : ℝ) * (v 0 : ℝ) ^ 2 * s ^ 2 - (b : ℝ) ^ 2 * (v 1 : ℝ) ^ 2
        - (v 1 : ℝ) ^ 2 * m) * hss
  rw [hsum] at hvlt
  have hlt : Q < 2 * m := by
    have : (u * Real.sqrt 2) ^ 2 = 2 * m := by rw [mul_pow, huu, h2]; ring
    rw [this] at hvlt; exact_mod_cast hvlt
  -- algebraic identity: a * Q = a R^2 + (ax+by)^2 + m y^2
  have hid : (a : ℤ) * Q = a * (t * (a * x + b * y) + m * z) ^ 2 + (a * x + b * y) ^ 2
      + m * y ^ 2 := by
    rw [hQ, ← hdisc]; ring
  have hQnn : 0 ≤ Q := by
    have : 0 ≤ (a : ℤ) * Q := by rw [hid]; positivity
    have haZ : (0 : ℤ) < a := by exact_mod_cast ha
    by_contra hneg
    push Not at hneg
    nlinarith
  have hQpos : 0 < Q := by
    rcases hQnn.lt_or_eq with h | h
    · exact h
    exfalso
    have h0 : (a : ℤ) * Q = 0 := by rw [← h]; ring
    rw [hid] at h0
    have haZ : (0 : ℤ) < a := by exact_mod_cast ha
    have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
    have e1 : (t * (a * x + b * y) + m * z) ^ 2 = 0 := by nlinarith [sq_nonneg (t * (a * x + b * y) + m * z), sq_nonneg (a * x + b * y), sq_nonneg y]
    have e2 : (a * x + b * y) ^ 2 = 0 := by nlinarith [sq_nonneg (t * (a * x + b * y) + m * z), sq_nonneg (a * x + b * y), sq_nonneg y]
    have e3 : y ^ 2 = 0 := by nlinarith [sq_nonneg (t * (a * x + b * y) + m * z), sq_nonneg (a * x + b * y), sq_nonneg y]
    have hy : y = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e3
    have hx : x = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e2
      rw [hy] at this
      have : (a : ℤ) * x = 0 := by simpa using this
      rcases mul_eq_zero.1 this with h | h
      · omega
      · exact h
    have hz : z = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e1
      rw [hy, hx] at this
      have : (m : ℤ) * z = 0 := by simpa using this
      rcases mul_eq_zero.1 this with h | h
      · omega
      · exact h
    apply hv0
    funext i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  obtain ⟨k, hk⟩ := ht
  have hdvd : (m : ℤ) ∣ a * Q := by
    rw [hid]
    refine ⟨k * (a * x + b * y) ^ 2 + 2 * a * t * (a * x + b * y) * z + a * m * z ^ 2 + y ^ 2, ?_⟩
    linear_combination (a * x + b * y) ^ 2 * hk
  have hcop : IsCoprime (m : ℤ) (a : ℤ) := ⟨k, -t ^ 2, by linear_combination -hk⟩
  obtain ⟨j, hj⟩ := hcop.dvd_of_dvd_mul_left hdvd
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
  have hj1 : j = 1 := by
    rw [hj] at hQpos hlt
    have : 0 < j := pos_of_mul_pos_right hQpos hmZ.le
    have : j < 2 := by nlinarith
    omega
  exact ⟨x, y, z, by rw [← hQ, hj, hj1, mul_one]⟩


end CGSol.S_Legendre_ankeny_lattice
