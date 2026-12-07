import Definitions.Def_MSTUB_Defs
import Definitions.Def_MSTUB_Contract
import CG.Util
import Solutions.S_MSTUB_contract_msf

open Classical

theorem MSTUB.contract_msf {n m : ℕ} (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) :
    ∃ (n' m' : ℕ) (ends' : Fin m' → Fin n' × Fin n') (idx : Fin m' ↪ Fin m),
      (∀ v : Fin n', ∃ e, (ends' e).1 = v ∨ (ends' e).2 = v) ∧ n' ≤ MSTUB.activeCount ends S ∧
      ∀ w : Fin m → ℝ, Function.Injective w → (∀ M, MSTUB.IsMSF ends w M → S ⊆ M) →
        ∀ F', MSTUB.IsMSF ends' (w ∘ idx) F' → MSTUB.IsMSF ends w (S ∪ F'.map idx) := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_contract_msf.solution
