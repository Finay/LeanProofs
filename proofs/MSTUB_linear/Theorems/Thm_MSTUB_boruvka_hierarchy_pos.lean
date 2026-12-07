import Definitions.Def_MSTUB_Defs
import CG.Util
import Solutions.S_MSTUB_boruvka_hierarchy_pos

open Classical

theorem MSTUB.boruvka_hierarchy_pos :
    ∃ C : ℕ, ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n) (F : Finset (Fin m)),
      0 < m → MSTUB.IsForest ends F →
      ∃ T : MSTUB.DTree m ((ℕ → ℕ) × (ℕ → Fin m)),
        ∀ w : Fin m → ℝ, Function.Injective w →
          T.cost w ≤ C * n ∧
          (∀ h : ℕ, ((Finset.univ.filter (fun u : Fin n => ∃ v : Fin n,
              (T.eval w).1^[h] (u : ℕ) ≠ (T.eval w).1^[h] (v : ℕ) ∧
              ∃ k : ℕ, (T.eval w).1^[k] (u : ℕ) = (T.eval w).1^[k] (v : ℕ))).image
              (fun u : Fin n => (T.eval w).1^[h] (u : ℕ))).card * 2 ^ h ≤ n) ∧
          ∀ u v : Fin n,
            ((∀ k : ℕ, (T.eval w).1^[k] (u : ℕ) ≠ (T.eval w).1^[k] (v : ℕ)) →
              ∀ e, ¬ MSTUB.OnPath ends F u v e) ∧
            ∀ k : ℕ, (T.eval w).1^[k] (u : ℕ) = (T.eval w).1^[k] (v : ℕ) →
              (∀ j < k, (T.eval w).1^[j] (u : ℕ) ≠ (T.eval w).1^[j] (v : ℕ)) →
              ∀ e, ((MSTUB.OnPath ends F u v e ∧ ∀ f, MSTUB.OnPath ends F u v f → w f ≤ w e) ↔
                ((∃ j < k, e = (T.eval w).2 ((T.eval w).1^[j] (u : ℕ)) ∨
                    e = (T.eval w).2 ((T.eval w).1^[j] (v : ℕ))) ∧
                  ∀ j < k, w ((T.eval w).2 ((T.eval w).1^[j] (u : ℕ))) ≤ w e ∧
                    w ((T.eval w).2 ((T.eval w).1^[j] (v : ℕ))) ≤ w e)) := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_boruvka_hierarchy_pos.solution
