import Mathlib

namespace LS

open Polynomial

/-- The characteristic polynomial `∏_{k<n} (X − k)` of a matrix with spectrum
`S_{n,n} = {0, 1, …, n − 1}` (each eigenvalue once). -/
noncomputable def snnPoly (n : ℕ) : ℝ[X] := ∏ k ∈ Finset.range n, (X - C (k : ℝ))

end LS
