import Definitions.Def_MSTUB_Defs
import CG.Util
import Solutions.S_MSTUB_compile_oracle

theorem MSTUB.compile_oracle {α : Type} (K M : ℕ)
    (hK : ∀ (n' k : ℕ) (ends' : Fin k → Fin n' × Fin n'), k < M →
      ∃ T : MSTUB.DTree k (Finset (Fin k)),
        ∀ w' : Fin k → ℝ, Function.Injective w' → T.cost w' ≤ K * k ∧ MSTUB.IsMSF ends' w' (T.eval w'))
    {m : ℕ} (T : MSTUB.OTree m α) (hT : ∀ w : Fin m → ℝ, Function.Injective w → T.oracleEdges w < M) :
    ∃ D : MSTUB.DTree m α, ∀ w : Fin m → ℝ, Function.Injective w →
      D.eval w = T.eval w ∧ D.cost w ≤ T.cmps w + K * T.oracleEdges w := by
  cg_exact_reverting @_root_.CGSol.S_MSTUB_compile_oracle.solution
