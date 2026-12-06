import Definitions.Def_MSTLB_Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace CGSol.S_MSTLB_nondet_lower_bound


open Classical

namespace MSTLBaux

variable {V : Type} [Fintype V]

theorem weight_split (w u : Sym2 V → ℝ) (e : Sym2 V) (hu : ∀ f, f ≠ e → u f = w f)
    (T : SimpleGraph V) :
    MSTLB.weight u T = (if e ∈ T.edgeSet then u e else 0) +
      ∑ f ∈ Finset.univ.filter (fun f : Sym2 V => f ∈ T.edgeSet ∧ f ≠ e), w f := by
  unfold MSTLB.weight
  have hs : Finset.univ.filter (fun f : Sym2 V => f ∈ T.edgeSet) =
      (Finset.univ.filter (fun f : Sym2 V => f ∈ T.edgeSet ∧ f = e)) ∪
      (Finset.univ.filter (fun f : Sym2 V => f ∈ T.edgeSet ∧ f ≠ e)) := by
    ext f; simp; tauto
  rw [hs, Finset.sum_union]
  · congr 1
    · by_cases he : e ∈ T.edgeSet
      · have : Finset.univ.filter (fun f : Sym2 V => f ∈ T.edgeSet ∧ f = e) = {e} := by
          ext f; simp; intro h; subst h; exact he
        rw [this, if_pos he, Finset.sum_singleton]
      · have : Finset.univ.filter (fun f : Sym2 V => f ∈ T.edgeSet ∧ f = e) = ∅ := by
          ext f; simp; intro h h'; subst h'; exact he h
        rw [this, if_neg he, Finset.sum_empty]
    · exact Finset.sum_congr rfl (fun f hf => hu f (Finset.mem_filter.mp hf).2.2)
  · rw [Finset.disjoint_filter]; intro f _ h1 h2; exact h2.2 h1.2

theorem rest_bound (G : SimpleGraph V) (w : Sym2 V → ℝ) (e : Sym2 V) (T : SimpleGraph V)
    (hT : T ≤ G) :
    |∑ f ∈ Finset.univ.filter (fun f : Sym2 V => f ∈ T.edgeSet ∧ f ≠ e), w f| ≤
      ∑ f ∈ Finset.univ.filter (fun f : Sym2 V => f ∈ G.edgeSet), |w f| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact SimpleGraph.edgeSet_mono hT hf.1
  · intros; exact abs_nonneg _

theorem single_bound (G : SimpleGraph V) (w : Sym2 V → ℝ) (f : Sym2 V) (hf : f ∈ G.edgeSet) :
    |w f| ≤ ∑ f ∈ Finset.univ.filter (fun f : Sym2 V => f ∈ G.edgeSet), |w f| :=
  Finset.single_le_sum (f := fun f => |w f|) (fun _ _ => abs_nonneg _)
    (by simp [hf])

theorem exists_mst (G : SimpleGraph V) (hG : G.Connected) (w : Sym2 V → ℝ) :
    ∃ T, MSTLB.IsMST G w T := by
  obtain ⟨T0, hle, htree⟩ := hG.exists_isTree_le
  obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun T : SimpleGraph V => T ≤ G ∧ T.IsTree)) (MSTLB.weight w)
    ⟨T0, by simp [hle, htree]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
  exact ⟨T, hT.1, hT.2, fun T' h1 h2 => hmin T' (by simp [h1, h2])⟩

theorem compared (G : SimpleGraph V) (hG : G.Connected) (w : Sym2 V → ℝ)
    (hw : Set.InjOn w G.edgeSet) (C : Finset (Sym2 V × Sym2 V))
    (hC : MSTLB.Certifies G C w) (e : Sym2 V) (heG : e ∈ G.edgeSet) (hbr : ¬ G.IsBridge e) :
    e ∈ C.image Prod.fst ∪ C.image Prod.snd := by
  by_contra hnot
  have hfst : ∀ p ∈ C, p.1 ≠ e := by
    intro p hp h; apply hnot; rw [Finset.mem_union]; left
    exact Finset.mem_image.mpr ⟨p, hp, h⟩
  have hsnd : ∀ p ∈ C, p.2 ≠ e := by
    intro p hp h; apply hnot; rw [Finset.mem_union]; right
    exact Finset.mem_image.mpr ⟨p, hp, h⟩
  obtain ⟨T, hT⟩ := exists_mst G hG w
  set S := ∑ f ∈ Finset.univ.filter (fun f : Sym2 V => f ∈ G.edgeSet), |w f| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  set M : ℝ := 2 * S + 1 with hM
  set c : ℝ := if e ∈ T.edgeSet then M else -M with hc
  set w' := Function.update w e c with hw'
  have hw'e : w' e = c := by simp [hw']
  have hw'f : ∀ f, f ≠ e → w' f = w f := fun f hf => by simp [hw', hf]
  have hcabs : S < |c| := by
    have hMpos : 0 < M := by rw [hM]; linarith
    rw [hc]; split_ifs
    · rw [abs_of_pos hMpos]; linarith
    · rw [abs_neg, abs_of_pos hMpos]; linarith
  have hinj : Set.InjOn w' G.edgeSet := by
    intro f hf g hg hfg
    by_cases hfe : f = e
    · by_cases hge : g = e
      · rw [hfe, hge]
      · exfalso
        rw [hfe, hw'e, hw'f g hge] at hfg
        have := single_bound G w g hg
        rw [hfg] at hcabs; linarith
    · by_cases hge : g = e
      · exfalso
        rw [hge, hw'e, hw'f f hfe] at hfg
        have := single_bound G w f hf
        rw [← hfg] at hcabs; linarith
      · rw [hw'f f hfe, hw'f g hge] at hfg
        exact hw hf hg hfg
  have hcons : MSTLB.Consistent C w w' := by
    intro p hp
    rw [hw'f _ (hfst p hp), hw'f _ (hsnd p hp)]
  have hT' := hC w' hinj hcons T hT
  obtain ⟨_, _, hmin⟩ := hT'
  have hsplit := weight_split w w' e hw'f
  by_cases heT : e ∈ T.edgeSet
  · -- a tree avoiding e
    have hconn : (G.deleteEdges {e}).Connected := by
      induction e using Sym2.ind with
      | h x y => exact hG.connected_delete_edge_of_not_isBridge hbr
    obtain ⟨T', hle', htree'⟩ := hconn.exists_isTree_le
    have hT'G : T' ≤ G := hle'.trans (SimpleGraph.deleteEdges_le _)
    have heT' : e ∉ T'.edgeSet := by
      intro h
      have := SimpleGraph.edgeSet_mono hle' h
      rw [SimpleGraph.edgeSet_deleteEdges] at this
      exact this.2 rfl
    have h1 := hmin T' hT'G htree'
    rw [hsplit T, hsplit T', if_pos heT, if_neg heT', hw'e] at h1
    have b1 := abs_le.mp (rest_bound G w e T hT.1)
    have b2 := abs_le.mp (rest_bound G w e T' hT'G)
    have : c = M := by rw [hc, if_pos heT]
    rw [this] at h1
    linarith [b1.1, b2.2]
  · -- a tree containing e
    have hH : (SimpleGraph.fromEdgeSet {e}).IsAcyclic := by
      rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
      intro a b hab
      have hab' := (SimpleGraph.fromEdgeSet_adj _).mp hab
      rw [Set.mem_singleton_iff] at hab'
      rw [SimpleGraph.isBridge_iff]
      have hbot : (SimpleGraph.fromEdgeSet {e}).deleteEdges {s(a, b)} = ⊥ := by
        ext x y
        simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj,
          Set.mem_singleton_iff, SimpleGraph.bot_adj, iff_false, not_and, not_not]
        intro h1
        rw [h1.1, hab'.1]
      rw [hbot, SimpleGraph.reachable_bot]
      exact hab'.2
    have hHle : SimpleGraph.fromEdgeSet {e} ≤ G := by
      intro a b h
      have h' := (SimpleGraph.fromEdgeSet_adj _).mp h
      rw [Set.mem_singleton_iff] at h'
      rw [← SimpleGraph.mem_edgeSet, h'.1]; exact heG
    obtain ⟨T', hHT', hT'G, htree'⟩ := hG.exists_isTree_le_of_le_of_isAcyclic hHle hH
    have heT' : e ∈ T'.edgeSet := by
      apply SimpleGraph.edgeSet_mono hHT'
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      refine ⟨rfl, ?_⟩
      exact G.not_isDiag_of_mem_edgeSet heG
    have h1 := hmin T' hT'G htree'
    rw [hsplit T, hsplit T', if_neg heT, if_pos heT', hw'e] at h1
    have b1 := abs_le.mp (rest_bound G w e T hT.1)
    have b2 := abs_le.mp (rest_bound G w e T' hT'G)
    have : c = -M := by rw [hc, if_neg heT]
    rw [this] at h1
    linarith [b1.1, b2.2]

end MSTLBaux

theorem solution {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (w : Sym2 V → ℝ) (hw : Set.InjOn w G.edgeSet)
    (C : Finset (Sym2 V × Sym2 V)) (hC : MSTLB.Certifies G C w) :
    MSTLB.nonBridgeCount G ≤ 2 * C.card := by
  unfold MSTLB.nonBridgeCount
  calc (Finset.univ.filter (fun e : Sym2 V => e ∈ G.edgeSet ∧ ¬ G.IsBridge e)).card
      ≤ (C.image Prod.fst ∪ C.image Prod.snd).card := by
        apply Finset.card_le_card
        intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact MSTLBaux.compared G hG w hw C hC e he.1 he.2
    _ ≤ (C.image Prod.fst).card + (C.image Prod.snd).card := Finset.card_union_le _ _
    _ ≤ C.card + C.card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * C.card := (two_mul _).symm


end CGSol.S_MSTLB_nondet_lower_bound
