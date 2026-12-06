import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CG.Util
import Solutions.S_Legendre_minkowski_ternary

theorem Legendre.minkowski_ternary (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.det ≠ 0) (r : ℝ)
    (hr : 0 < r) (hvol : 6 * |M.det| < Real.pi * r ^ 3) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ ∑ i, (M.mulVec (fun j => (v j : ℝ)) i) ^ 2 < r ^ 2 := by
  cg_exact_reverting @_root_.CGSol.S_Legendre_minkowski_ternary.solution
