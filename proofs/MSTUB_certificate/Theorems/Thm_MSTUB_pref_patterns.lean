import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Choose.Basic
import Definitions.Def_MSTUB_Pref
import CG.Util
import Solutions.S_MSTUB_pref_patterns

theorem MSTUB.pref_patterns {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (σ : Fin n → Option (Fin m)) (hσ : MSTUB.IsSpokes ends σ)
    (F : Finset (Fin m)) (hF : MSTUB.IsForest ends F) (A : Finset (Fin m)) :
    {a : A → Bool | ∃ w : Fin m → ℝ, Function.Injective w ∧
        ∀ e : A, a e = MSTUB.pref ends w σ F e}.ncard
      ≤ (2 * n + A.card).choose A.card := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_pref_patterns.solution
