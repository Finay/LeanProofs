theorem MSTLB.nondet_lower_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (w : Sym2 V → ℝ) (hw : Set.InjOn w G.edgeSet)
    (C : Finset (Sym2 V × Sym2 V)) (hC : MSTLB.Certifies G C w) :
    MSTLB.nonBridgeCount G ≤ 2 * C.card := by sorry
