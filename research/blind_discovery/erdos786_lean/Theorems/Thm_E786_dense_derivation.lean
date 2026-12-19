import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Prime.Basic
import Definitions.Def_E786_DisproofDefs
import CG.Util
import Solutions.S_E786_dense_derivation

open Classical
open E786

theorem E786.dense_derivation : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ κ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N → (1 - ε₀) * (N : ℝ) ≤ A.card →
    ∃ a ∈ A, ∃ l : List (ℕ × ℕ), (a : ℚ) = (l.map fun e => (e.1 : ℚ) / e.2).prod ∧
      (∀ e ∈ l, Edge A N (N / (Nat.log 2 N) ^ 4) e.1 e.2) ∧
      l.length ≤ κ * (Nat.log 2 N + 1) ^ 3 := by
  cg_exact_reverting @_root_.CGSol.S_E786_dense_derivation.solution
