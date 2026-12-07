import Definitions.Def_MSTUB_Pref
import CG.Util
import Solutions.S_MSTUB_batch_guarantee
open Classical

theorem MSTUB.batch_guarantee {n m : ℕ} (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ)
    (B : Finset (Fin m)) (k : ℕ) (sel fail : Fin n → Finset (Fin m))
    (hinc : ∀ v, ∀ s ∈ sel v, (ends s).1 = v ∨ (ends s).2 = v)
    (hsel : ∀ v, ∀ e ∈ B, ((ends e).1 = v ∨ (ends e).2 = v) → e ∉ fail v →
      (∃ s ∈ sel v, MSTUB.other ends v s = MSTUB.other ends v e ∧ w s ≤ w e) ∨
        ((sel v).card = k ∧ ∀ s ∈ sel v, w s ≤ w e))
    (Fnew : Finset (Fin m))
    (hF : ∀ (a : ℝ) (x y : Fin n),
      MSTUB.Conn ends ((Finset.univ.biUnion sel).filter (fun f => w f ≤ a)) x y →
        MSTUB.Conn ends (Fnew.filter (fun f => w f ≤ a)) x y)
    (σ : Fin n → Option (Fin m))
    (hσ : ∀ v, (sel v).card = k → ∃ s c, σ v = some s ∧ c ∈ sel v ∧ w s ≤ w c) :
    ∀ e ∈ B, (∀ v, e ∉ fail v) →
      MSTUB.Supported ends w Fnew e ∨
        ∃ a b, σ (ends e).1 = some a ∧ σ (ends e).2 = some b ∧ w a ≤ w e ∧ w b ≤ w e := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_batch_guarantee.solution
