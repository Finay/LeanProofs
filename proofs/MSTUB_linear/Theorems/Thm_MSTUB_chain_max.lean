import Definitions.Def_MSTUB_Defs
import CG.Util
import Solutions.S_MSTUB_chain_max

theorem MSTUB.chain_max :
    ∃ C : ℕ, ∀ (N m q : ℕ) (par : ℕ → ℕ) (lab : ℕ → Fin m) (qs : Fin q → ℕ × ℕ),
      (∀ h : ℕ, ((Finset.univ.filter (fun i : Fin q => h < (qs i).2)).image
          (fun i : Fin q => par^[h] (qs i).1)).card * 2 ^ h ≤ N) →
      ∃ T : MSTUB.DTree m (Fin q → Option (Fin m)),
        ∀ w : Fin m → ℝ, Function.Injective w →
          T.cost w ≤ C * (N + q) ∧
          ∀ i : Fin q,
            (T.eval w i = none ↔ (qs i).2 = 0) ∧
            ∀ e, T.eval w i = some e →
              (∃ j < (qs i).2, lab (par^[j] (qs i).1) = e) ∧
              ∀ j < (qs i).2, w (lab (par^[j] (qs i).1)) ≤ w e := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_chain_max.solution
