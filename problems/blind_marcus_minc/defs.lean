import Mathlib

namespace MM

/-- The Marcus–Minc transform `τ_n(A) = (J − A)/(n − 1)`, where `J` is the all-ones matrix.
For a doubly stochastic `A` it is again doubly stochastic. -/
noncomputable def tau (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ((n : ℝ) - 1)⁻¹ • (Matrix.of (fun _ _ => (1 : ℝ)) - A)

end MM
