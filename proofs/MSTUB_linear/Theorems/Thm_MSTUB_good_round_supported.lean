import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Definitions.Def_MSTUB_Rounds
import Definitions.Def_MSTUB_Cert
import CG.Util
import Solutions.S_MSTUB_good_round_supported
open Classical

theorem MSTUB.good_round_supported {p k : ℕ} (ends : Fin k → Fin p × Fin p) (w : Fin k → ℝ)
    (t : ℕ) (σ : ℕ → Fin p → Option (Fin k)) (Fs : ℕ → Finset (Fin k))
    (hmono : ∀ i (x : ℝ) u v, MSTUB.Conn ends ((Fs i).filter (fun f => w f ≤ x)) u v →
      MSTUB.Conn ends ((Fs (i + 1)).filter (fun f => w f ≤ x)) u v)
    (hblock : ∀ i, (i + 1) % t ≠ 0 → σ (i + 1) = σ i)
    (hspoke : ∀ i v s, σ i v = some s →
      MSTUB.Conn ends ((Fs i).filter (fun f => w f ≤ w s)) v (MSTUB.other ends v s))
    (hpersist : ∀ i v s, σ i v = some s → ∃ s', σ (i + 1) v = some s' ∧ w s' ≤ w s)
    (e : Fin k) (j : ℕ) (hj : j < t ^ 2) :
    let a : ℕ → Bool := fun i => MSTUB.pref ends w (σ i) (Fs i) e
    let u := (ends e).1
    let v := (ends e).2
    ((a j = true →
        MSTUB.Supported ends w (Fs ((j / t + 1) * t)) e ∨
        ∃ su sv, σ ((j / t + 1) * t) u = some su ∧ σ ((j / t + 1) * t) v = some sv ∧
          w su ≤ w e ∧ w sv ≤ w e) →
      (a j = false → ∀ su sv, σ j u = some su → σ j v = some sv →
        MSTUB.Conn ends ((Fs (j + 1)).filter (fun f => w f ≤ max (w e) (max (w su) (w sv)))) u v) →
      ¬ MSTUB.BadRound t a j → MSTUB.Supported ends w (Fs (t ^ 2)) e) ∧
    (a j = false → ∀ su sv, σ j u = some su → σ j v = some sv → w e < max (w su) (w sv) →
      MSTUB.Conn ends ((Fs (j + 1)).filter (fun f => w f ≤ max (w su) (w sv))) u v →
      MSTUB.BadRound t a j) := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_good_round_supported.solution
