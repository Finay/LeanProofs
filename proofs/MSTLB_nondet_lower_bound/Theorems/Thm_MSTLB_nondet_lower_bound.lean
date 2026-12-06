import Definitions.Def_MSTLB_Defs
import CG.Util
import Solutions.S_MSTLB_nondet_lower_bound

theorem MSTLB.nondet_lower_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (w : Sym2 V → ℝ) (hw : Set.InjOn w G.edgeSet)
    (C : Finset (Sym2 V × Sym2 V)) (hC : MSTLB.Certifies G C w) :
    MSTLB.nonBridgeCount G ≤ 2 * C.card := by
  cg_exact_reverting @_root_.CGSol.S_MSTLB_nondet_lower_bound.solution
