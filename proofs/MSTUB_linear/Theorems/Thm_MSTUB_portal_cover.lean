import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Definitions.Def_MSTUB_Defs
import CG.Util
import Solutions.S_MSTUB_portal_cover

theorem MSTUB.portal_cover (n r : ℕ) (hr : 0 < r) (I : Finset (Fin n))
    (S : Fin n → Finset (Fin n)) (hS : ∀ v ∈ I, (S v).card = r ^ 2) :
    ∃ P : Finset (Fin n), P.card * r ≤ 2 * n ∧ ∀ v ∈ I, (S v ∩ P).Nonempty := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_portal_cover.solution
