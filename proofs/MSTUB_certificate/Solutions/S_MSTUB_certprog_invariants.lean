import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.Def_MSTUB_CertRun
import Definitions.Def_MSTUB_Rounds
import Theorems.Thm_MSTUB_sort_tree
import Theorems.Thm_MSTUB_kruskal_greedy
import Theorems.Thm_MSTUB_msf_of_supported
import Theorems.Thm_MSTUB_msf_threshold_conn
open Classical

namespace MSTUB.InvAux

open MSTUB

theorem exists_msf {n m : ℕ} (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ)
    (hw : Function.Injective w) : ∃ S, IsMSF ends w S := by
  obtain ⟨C, hC⟩ := MSTUB.sort_tree
  obtain ⟨T, hT⟩ := hC m (Finset.univ : Finset (Fin m)).toList (Finset.nodup_toList _)
  obtain ⟨hperm, hsorted, -⟩ := hT w hw
  obtain ⟨kr, hkr⟩ := MSTUB.kruskal_greedy n m ends
  have h := hkr w (T.eval w) hsorted
    (fun e => Or.inl (hperm.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ e))))
  exact ⟨kr (T.eval w), MSTUB.msf_of_supported ends w _ h.1 h.2⟩

theorem msfOf_spec {n m : ℕ} (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ)
    (hw : Function.Injective w) : IsMSF ends w (msfOf ends w) := by
  have h := exists_msf ends w hw
  unfold msfOf
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem adj_map {n m k : ℕ} (ends : Fin m → Fin n × Fin n) (idx : Fin k ↪ Fin m)
    (B : Finset (Fin k)) : Adj ends (B.map idx) = Adj (fun j => ends (idx j)) B := by
  funext u v
  simp only [Adj, Finset.mem_map]
  apply propext
  constructor
  · rintro ⟨e, ⟨j, hj, rfl⟩, h⟩; exact ⟨j, hj, h⟩
  · rintro ⟨j, hj, h⟩; exact ⟨idx j, ⟨j, hj, rfl⟩, h⟩

theorem conn_map {n m k : ℕ} (ends : Fin m → Fin n × Fin n) (idx : Fin k ↪ Fin m)
    (B : Finset (Fin k)) : Conn ends (B.map idx) = Conn (fun j => ends (idx j)) B := by
  unfold Conn; rw [adj_map]

theorem conn_mono {n m : ℕ} (ends : Fin m → Fin n × Fin n) {A B : Finset (Fin m)}
    (h : A ⊆ B) {u v : Fin n} (huv : Conn ends A u v) : Conn ends B u v := by
  induction huv with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨e, he, hab⟩ := hab
    exact ih.tail ⟨e, h he, hab⟩

theorem conn_symm {n m : ℕ} (ends : Fin m → Fin n × Fin n) (A : Finset (Fin m)) {u v : Fin n}
    (h : Conn ends A u v) : Conn ends A v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨e, he, hab⟩ := hab
    exact Relation.ReflTransGen.head ⟨e, he, hab.symm⟩ ih

theorem conn_lift {n m : ℕ} (ends : Fin m → Fin n × Fin n) {A B : Finset (Fin m)}
    (hAB : ∀ f ∈ A, Conn ends B (ends f).1 (ends f).2) {u v : Fin n}
    (huv : Conn ends A u v) : Conn ends B u v := by
  induction huv with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨f, hf, hfe⟩ := hab
    refine ih.trans ?_
    rcases hfe with h | h
    · have := hAB f hf; rw [h] at this; exact this
    · have := hAB f hf; rw [h] at this; exact conn_symm ends B this

variable {m : ℕ}

/-- The oracle merge: the answer is a forest inside `M` that keeps every threshold
connectivity of `M`. -/
theorem merge_spec (I : CertInst m) (M : Finset (Fin I.k)) (w : Fin m → ℝ)
    (hw : Function.Injective w) :
    IsForest I.ends ((mergeMSF I M).eval w) ∧ (mergeMSF I M).eval w ⊆ M ∧
    ∀ (x : ℝ) (u v : Fin I.p), Conn I.ends (M.filter (fun f => (w ∘ I.lab) f ≤ x)) u v →
      Conn I.ends (((mergeMSF I M).eval w).filter (fun f => (w ∘ I.lab) f ≤ x)) u v := by
  set ι : Fin M.card ↪ Fin I.k := M.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
    with hι
  have hev : (mergeMSF I M).eval w =
      (msfOf (fun j => I.ends (ι j)) ((w ∘ I.lab) ∘ ι)).map ι := by
    simp only [mergeMSF, OTree.eval_bind, OTree.eval_callMSF, OTree.eval_leaf]
    rfl
  have hwi : Function.Injective ((w ∘ I.lab) ∘ ι) :=
    (hw.comp I.lab.injective).comp ι.injective
  set S := msfOf (fun j => I.ends (ι j)) ((w ∘ I.lab) ∘ ι)
  have hS : IsMSF (fun j => I.ends (ι j)) ((w ∘ I.lab) ∘ ι) S := msfOf_spec _ _ hwi
  have hιM : ∀ j, ι j ∈ M := fun j => by simp [hι]
  rw [hev]
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 he
    obtain ⟨h1, h2⟩ := hS.1.1 j hj
    refine ⟨h1, ?_⟩
    rw [← Finset.map_erase, conn_map]
    exact h2
  · intro e he
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 he
    exact hιM j
  · intro x u v h
    refine conn_lift I.ends (fun f hf => ?_) h
    obtain ⟨hfM, hfx⟩ := Finset.mem_filter.1 hf
    obtain ⟨j, rfl⟩ : ∃ j, ι j = f := ⟨M.equivFin ⟨f, hfM⟩, by simp [hι]⟩
    have hc : Conn (fun j => I.ends (ι j))
        (Finset.univ.filter (fun i => ((w ∘ I.lab) ∘ ι) i ≤ x))
        (I.ends (ι j)).1 (I.ends (ι j)).2 :=
      Relation.ReflTransGen.single ⟨j, by simpa using hfx, Or.inl rfl⟩
    have := MSTUB.msf_threshold_conn _ _ hwi S hS x _ _ hc
    rw [Finset.filter_map, conn_map]
    exact this

theorem mem_filter' {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := @Finset.mem_filter α p inst s a

theorem fi_ge {α : Type} {p : α → Bool} {l1 l2 : List α}
    (h : l1.length ≤ (l1 ++ l2).findIdx p) : ∀ x ∈ l1, p x = false := by
  intro x hx
  by_contra hpx
  have hlt : l1.findIdx p < l1.length :=
    List.findIdx_lt_length_of_exists ⟨x, hx, by simpa using hpx⟩
  rw [List.findIdx_append, if_pos hlt] at h
  omega

theorem fi_lt {α : Type} {p : α → Bool} {l1 l2 : List α}
    (h : (l1 ++ l2).findIdx p < l1.length) :
    (l1 ++ l2).findIdx p = l1.findIdx p ∧ ∃ x ∈ l1, p x := by
  rw [List.findIdx_append] at h ⊢
  split_ifs at h ⊢ with h1
  · exact ⟨rfl, List.findIdx_lt_length.1 h1⟩
  · omega

/-- The invariant of the state between rounds (with `c` finished blocks). -/
def Inv {I : CertInst m} (r : ℕ) (w : Fin m → ℝ) (s : CertState I) (c : ℕ) : Prop :=
  IsForest I.ends s.F ∧ (∀ e ∈ s.F, I.Adm w e) ∧
  (∀ e ∈ s.R, ¬ I.Adm w e ∧ s.pos e = I.badPos w e) ∧
  IsSpokes I.ends s.σ ∧
  (∀ v x, s.σ v = some x → other I.ends v x ∈ s.P ∧
    Conn I.ends (s.F.filter (fun f => (w ∘ I.lab) f ≤ (w ∘ I.lab) x)) v (other I.ends v x)) ∧
  s.P.card * r ≤ 2 * I.p * c

theorem Inv.mono {I : CertInst m} {r : ℕ} {w : Fin m → ℝ} {s : CertState I} {c c' : ℕ}
    (h : Inv r w s c) (hc : c ≤ c') : Inv r w s c' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, le_trans h6 (Nat.mul_le_mul_left _ hc)⟩

theorem init_inv (I : CertInst m) (r : ℕ) (w : Fin m → ℝ) : Inv r w (CertState.init I) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [CertState.init, IsForest, IsSpokes]

section round

variable {I : CertInst m} (Q : CertParams I) (w : Fin m → ℝ)

theorem mid_pos_up (i : ℕ) (j : Fin (Q.childI w i).k) (hj : j ∈ Q.up w i) :
    (Q.mid w i).pos (Q.childEmb w i j) = (Q.childOut w i).2.2 j := by
  rw [CertParams.up, CertParams.R2, Finset.mem_sdiff, Finset.mem_filter] at hj
  unfold CertParams.mid roundStep
  rw [OTree.eval_bind, OTree.eval_ofDTree, DTree.eval_relabel]
  simp only [OTree.eval_bind, OTree.eval_leaf]
  split_ifs with h
  · obtain ⟨-, h2⟩ := h.choose_spec
    have hc : h.choose = j := (Q.childEmb w i).injective h2
    rw [hc]
    rfl
  · exfalso; apply h
    refine ⟨j, ?_, rfl⟩
    exact Finset.mem_sdiff.2 ⟨hj.1, fun h' => hj.2 (mem_filter'.1 h')⟩

theorem mid_pos_not (i : ℕ) (e : Fin I.k) (he : ¬ ∃ j ∈ Q.up w i, Q.childEmb w i j = e) :
    (Q.mid w i).pos e = (Q.st w i).pos e := by
  unfold CertParams.mid roundStep
  rw [OTree.eval_bind, OTree.eval_ofDTree, DTree.eval_relabel]
  simp only [OTree.eval_bind, OTree.eval_leaf]
  split_ifs with h
  · exfalso; apply he
    obtain ⟨j, hj, hje⟩ := h
    refine ⟨j, ?_, hje⟩
    obtain ⟨hj1, hj2⟩ := Finset.mem_sdiff.1 hj
    exact Finset.mem_sdiff.2 ⟨hj1, fun h' => hj2 (mem_filter'.2 (mem_filter'.1 h'))⟩
  · rfl

theorem childI_p (i : ℕ) : (Q.childI w i).p = (Q.st w i).P.card := rfl

theorem childI_lab (i : ℕ) (j : Fin (Q.childI w i).k) :
    (Q.childI w i).lab j = I.lab (Q.childEmb w i j) := rfl

theorem childI_record (i : ℕ) (j : Fin (Q.childI w i).k) :
    (Q.childI w i).record j = I.record (Q.childEmb w i j) ++
      (((Q.st w i).σ (I.ends (Q.childEmb w i j)).1).toList ++
        ((Q.st w i).σ (I.ends (Q.childEmb w i j)).2).toList).map I.lab := rfl

theorem childI_record_len (d : ℕ) (hrec : ∀ e, (I.record e).length ≤ 2 * (d - 1)) (hd : 1 ≤ d)
    (i : ℕ) (j : Fin (Q.childI w i).k) : ((Q.childI w i).record j).length ≤ 2 * d := by
  rw [childI_record]
  simp only [List.length_append, List.length_map]
  have h1 := hrec (Q.childEmb w i j)
  have ha : ∀ o : Option (Fin I.k), o.toList.length ≤ 1 := fun o => by cases o <;> simp
  have h2 := ha ((Q.st w i).σ (I.ends (Q.childEmb w i j)).1)
  have h3 := ha ((Q.st w i).σ (I.ends (Q.childEmb w i j)).2)
  omega

theorem round_inv (A : ℝ) (B g : ℕ → ℝ) (d r : ℕ) (hd : 1 ≤ d)
    (hrec : ∀ e, (I.record e).length ≤ 2 * (d - 1))
    (hchild : ∀ I' : CertInst m, I'.p < I.p → (∀ e, (I'.record e).length ≤ 2 * d) →
      CertSpecP A B g (d + 1) I' (Q.child I'))
    (hw : Function.Injective w) (i c : ℕ) (hinv : Inv r w (Q.st w i) c)
    (hP : (Q.st w i).P.card < I.p) :
    Inv r w (Q.mid w i) c ∧
    (∀ (x : ℝ) u v, Conn I.ends ((Q.st w i).F.filter (fun f => (w ∘ I.lab) f ≤ x)) u v →
        Conn I.ends ((Q.mid w i).F.filter (fun f => (w ∘ I.lab) f ≤ x)) u v) := by
  obtain ⟨hF, hFa, hR, hσ, hsp, hPc⟩ := hinv
  have hspec := hchild (Q.childI w i) hP (childI_record_len Q w d hrec hd i) w hw
  obtain ⟨-, hF'a, hR', -⟩ := hspec
  obtain ⟨hMF, hMsub, hMconn⟩ := merge_spec I (Q.mergeSet w i) w hw
  have hFsub : (Q.st w i).F ⊆ Q.mergeSet w i := fun e he => by
    unfold CertParams.mergeSet
    exact Finset.mem_union_left _ (Finset.mem_union_left _ he)
  have hmono : ∀ (x : ℝ) u v,
      Conn I.ends ((Q.st w i).F.filter (fun f => (w ∘ I.lab) f ≤ x)) u v →
      Conn I.ends ((Q.mid w i).F.filter (fun f => (w ∘ I.lab) f ≤ x)) u v := by
    intro x u v h
    rw [Q.mid_F w i]
    exact hMconn x u v (conn_mono _ (Finset.filter_subset_filter _ hFsub) h)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hmono⟩
  · rw [Q.mid_F]; exact hMF
  · intro e he
    rw [Q.mid_F] at he
    have hm := hMsub he
    unfold CertParams.mergeSet at hm
    simp only [Finset.mem_union, Finset.mem_map] at hm
    rcases hm with (h | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
    · exact hFa e h
    · have hj' := hF'a j hj
      intro s hs
      have := hj' s (by rw [childI_record]; exact List.mem_append_left _ hs)
      rwa [childI_lab] at this
    · obtain ⟨hjR, hlen⟩ := Finset.mem_filter.1 hj
      obtain ⟨-, hpos⟩ := hR' j hjR
      change (I.record (Q.childEmb w i j)).length ≤ (Q.childOut w i).2.2 j at hlen
      change (Q.childOut w i).2.2 j = _ at hpos
      rw [hpos] at hlen
      unfold CertInst.badPos at hlen
      rw [childI_record] at hlen
      have hfa := fi_ge hlen
      intro s hs
      have := hfa s hs
      rw [childI_lab] at this
      simpa using this
  · intro e he
    by_cases hex : ∃ j ∈ Q.up w i, Q.childEmb w i j = e
    · obtain ⟨j, hj, rfl⟩ := hex
      rw [mid_pos_up Q w i j hj]
      have hj2 := hj
      rw [CertParams.up, Finset.mem_sdiff] at hj2
      obtain ⟨hjR, hjn⟩ := hj2
      obtain ⟨-, hpos⟩ := hR' j hjR
      change (Q.childOut w i).2.2 j = _ at hpos
      have hlt : (Q.childOut w i).2.2 j < (I.record (Q.childEmb w i j)).length := by
        by_contra hc
        exact hjn (Finset.mem_filter.2 ⟨hjR, by omega⟩)
      rw [hpos] at hlt ⊢
      unfold CertInst.badPos at hlt ⊢
      rw [childI_record] at hlt ⊢
      obtain ⟨heq, x, hx, hpx⟩ := fi_lt hlt
      rw [childI_lab] at heq hpx
      refine ⟨fun hadm => ?_, heq⟩
      have := hadm x hx
      simp at hpx
      linarith
    · rw [mid_pos_not Q w i e hex]
      rw [Q.mid_R] at he
      rcases Finset.mem_union.1 he with h | h
      · exact hR e h
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
        exact absurd ⟨j, hj, rfl⟩ hex
  · rw [Q.mid_σ]; exact hσ
  · intro v x hvx
    rw [Q.mid_σ] at hvx
    rw [Q.mid_P]
    obtain ⟨h1, h2⟩ := hsp v x hvx
    exact ⟨h1, hmono _ _ _ h2⟩
  · rw [Q.mid_P]; exact hPc

end round

section block

variable {I : CertInst m} (Q : CertParams I) (w : Fin m → ℝ)

theorem block_eval (s : CertState I) :
    (blockEnd I Q.batch Q.rescan s).eval w =
      { F := (mergeMSF I (s.F ∪ ((Q.batch s.σ s.Bt).eval w).1)).eval w
        R := s.R ∪ ((Q.batch s.σ s.Bt).eval w).2.2.2
        pos := fun e => if e ∈ ((Q.batch s.σ s.Bt).eval w).2.2.2 then
          (Q.rescan ((Q.batch s.σ s.Bt).eval w).2.2.2).eval w e else s.pos e
        P := s.P ∪ ((Q.batch s.σ s.Bt).eval w).2.1
        σ := ((Q.batch s.σ s.Bt).eval w).2.2.1
        Bt := ∅ } := by
  simp only [blockEnd, OTree.eval_bind, OTree.eval_ofDTree, OTree.eval_leaf]

theorem block_inv (r : ℕ)
    (hbatch : ∀ (σ : Fin I.p → Option (Fin I.k)) (Bt : Finset (Fin I.k)) (w : Fin m → ℝ),
      Function.Injective w →
      let D := (Q.batch σ Bt).eval w |>.1
      let P' := (Q.batch σ Bt).eval w |>.2.1
      let σ' := (Q.batch σ Bt).eval w |>.2.2.1
      let fail := (Q.batch σ Bt).eval w |>.2.2.2
      D ⊆ Bt ∧ (∀ e ∈ D, I.Adm w e) ∧ P'.card * r ≤ 2 * I.p ∧
      fail ⊆ Bt ∧ (∀ e ∈ fail, ¬ I.Adm w e) ∧
      (∀ v s, σ' v = some s → σ v = some s ∨
        (s ∈ D ∧ ((I.ends s).1 = v ∨ (I.ends s).2 = v) ∧ MSTUB.other I.ends v s ∈ P')) ∧
      (∀ v s, σ v = some s → ∃ s', σ' v = some s' ∧ w (I.lab s') ≤ w (I.lab s)))
    (hrescan : ∀ (S : Finset (Fin I.k)) (w : Fin m → ℝ), Function.Injective w →
      (∀ e ∈ S, ¬ I.Adm w e) → ∀ e ∈ S, (Q.rescan S).eval w e = I.badPos w e)
    (hw : Function.Injective w) (s : CertState I) (c : ℕ) (hinv : Inv r w s c) :
    Inv r w ((blockEnd I Q.batch Q.rescan s).eval w) (c + 1) ∧
    (∀ (x : ℝ) u v, Conn I.ends (s.F.filter (fun f => (w ∘ I.lab) f ≤ x)) u v →
      Conn I.ends (((blockEnd I Q.batch Q.rescan s).eval w).F.filter
        (fun f => (w ∘ I.lab) f ≤ x)) u v) ∧
    (∀ v x, s.σ v = some x → ∃ x', ((blockEnd I Q.batch Q.rescan s).eval w).σ v = some x' ∧
      (w ∘ I.lab) x' ≤ (w ∘ I.lab) x) := by
  rw [block_eval]
  obtain ⟨hF, hFa, hR, hσ, hsp, hPc⟩ := hinv
  have hb := hbatch s.σ s.Bt w hw
  simp only [] at hb
  obtain ⟨-, hDa, hP', -, hfa, hnew, hold⟩ := hb
  set b := (Q.batch s.σ s.Bt).eval w
  obtain ⟨hMF, hMsub, hMconn⟩ := merge_spec I (s.F ∪ b.1) w hw
  have hmono : ∀ (x : ℝ) u v, Conn I.ends (s.F.filter (fun f => (w ∘ I.lab) f ≤ x)) u v →
      Conn I.ends (((mergeMSF I (s.F ∪ b.1)).eval w).filter (fun f => (w ∘ I.lab) f ≤ x)) u v :=
    fun x u v h => hMconn x u v
      (conn_mono _ (Finset.filter_subset_filter _ Finset.subset_union_left) h)
  refine ⟨⟨hMF, ?_, ?_, ?_, ?_, ?_⟩, hmono, ?_⟩
  · intro e he
    rcases Finset.mem_union.1 (hMsub he) with h | h
    · exact hFa e h
    · exact hDa e h
  · intro e he
    dsimp only
    by_cases hef : e ∈ b.2.2.2
    · rw [if_pos hef]; exact ⟨hfa e hef, hrescan _ w hw hfa e hef⟩
    · rw [if_neg hef]
      rcases Finset.mem_union.1 he with h | h
      · exact hR e h
      · exact absurd h hef
  · intro v x hvx
    rcases hnew v x hvx with h | ⟨-, hinc, -⟩
    · exact hσ v x h
    · exact hinc
  · intro v x hvx
    rcases hnew v x hvx with h | ⟨hxD, hinc, hport⟩
    · obtain ⟨h1, h2⟩ := hsp v x h
      exact ⟨Finset.mem_union_left _ h1, hmono _ _ _ h2⟩
    · refine ⟨Finset.mem_union_right _ hport, hMconn _ _ _ ?_⟩
      apply Relation.ReflTransGen.single
      refine ⟨x, Finset.mem_filter.2 ⟨Finset.mem_union_right _ hxD, le_refl _⟩, ?_⟩
      unfold other
      by_cases h1 : (I.ends x).1 = v
      · left; rw [if_pos h1]; exact Prod.ext h1 rfl
      · right; rw [if_neg h1]
        rcases hinc with h | h
        · exact absurd h h1
        · exact Prod.ext rfl h
  · dsimp only
    have hc := Finset.card_union_le s.P b.2.1
    calc (s.P ∪ b.2.1).card * r ≤ (s.P.card + b.2.1.card) * r := Nat.mul_le_mul_right _ hc
      _ = s.P.card * r + b.2.1.card * r := by ring
      _ ≤ 2 * I.p * c + 2 * I.p := by omega
      _ = 2 * I.p * (c + 1) := by ring
  · intro v x hvx
    exact hold v x hvx

end block

end MSTUB.InvAux

open MSTUB.InvAux in
theorem CGSol.S_MSTUB_certprog_invariants.solution {m : ℕ} (A : ℝ) (B g : ℕ → ℝ) (d r : ℕ)
    (I : MSTUB.CertInst m) (Q : MSTUB.CertParams I)
    (ht : 0 < Q.t) (hr : 2 * Q.t < r) (hk : 0 < I.k) (hd : 1 ≤ d)
    (hrec : ∀ e, (I.record e).length ≤ 2 * (d - 1))
    (hbatch : ∀ (σ : Fin I.p → Option (Fin I.k)) (Bt : Finset (Fin I.k)) (w : Fin m → ℝ),
      Function.Injective w →
      let D := (Q.batch σ Bt).eval w |>.1
      let P' := (Q.batch σ Bt).eval w |>.2.1
      let σ' := (Q.batch σ Bt).eval w |>.2.2.1
      let fail := (Q.batch σ Bt).eval w |>.2.2.2
      D ⊆ Bt ∧ (∀ e ∈ D, I.Adm w e) ∧ P'.card * r ≤ 2 * I.p ∧
      fail ⊆ Bt ∧ (∀ e ∈ fail, ¬ I.Adm w e) ∧
      (∀ v s, σ' v = some s → σ v = some s ∨
        (s ∈ D ∧ ((I.ends s).1 = v ∨ (I.ends s).2 = v) ∧ MSTUB.other I.ends v s ∈ P')) ∧
      (∀ v s, σ v = some s → ∃ s', σ' v = some s' ∧ w (I.lab s') ≤ w (I.lab s)))
    (hrescan : ∀ (S : Finset (Fin I.k)) (w : Fin m → ℝ), Function.Injective w →
      (∀ e ∈ S, ¬ I.Adm w e) → ∀ e ∈ S, (Q.rescan S).eval w e = I.badPos w e)
    (hchild : ∀ I' : MSTUB.CertInst m, I'.p < I.p → (∀ e, (I'.record e).length ≤ 2 * d) →
      MSTUB.CertSpecP A B g (d + 1) I' (Q.child I'))
    (w : Fin m → ℝ) (hw : Function.Injective w) :
    let wk : Fin I.k → ℝ := w ∘ I.lab
    (∀ i, i ≤ Q.t ^ 2 →
      MSTUB.IsForest I.ends (Q.st w i).F ∧ (∀ e ∈ (Q.st w i).F, I.Adm w e) ∧
      (∀ e ∈ (Q.st w i).R, ¬ I.Adm w e ∧ (Q.st w i).pos e = I.badPos w e) ∧
      MSTUB.IsSpokes I.ends (Q.st w i).σ ∧
      (∀ v s, (Q.st w i).σ v = some s → MSTUB.other I.ends v s ∈ (Q.st w i).P ∧
        MSTUB.Conn I.ends ((Q.st w i).F.filter (fun f => wk f ≤ wk s)) v (MSTUB.other I.ends v s)) ∧
      (Q.st w i).P.card * r ≤ 2 * I.p * (i / Q.t)) ∧
    (∀ i, i < Q.t ^ 2 →
      (Q.childI w i).p < I.p ∧ (∀ j, ((Q.childI w i).record j).length ≤ 2 * d) ∧
      (∀ (x : ℝ) u v, MSTUB.Conn I.ends ((Q.st w i).F.filter (fun f => wk f ≤ x)) u v →
        MSTUB.Conn I.ends ((Q.st w (i + 1)).F.filter (fun f => wk f ≤ x)) u v) ∧
      (∀ v s, (Q.st w i).σ v = some s → ∃ s', (Q.st w (i + 1)).σ v = some s' ∧ wk s' ≤ wk s) ∧
      ((i + 1) % Q.t ≠ 0 → (Q.st w (i + 1)).σ = (Q.st w i).σ)) := by
  intro wk
  have hp : 0 < I.p := Fin.pos (I.ends ⟨0, hk⟩).1
  -- the portal count stays below p during the run
  have hPlt : ∀ i, i < Q.t ^ 2 → ∀ c, c ≤ i / Q.t → ∀ s : MSTUB.CertState I,
      s.P.card * r ≤ 2 * I.p * c → s.P.card < I.p := by
    intro i hi c hc s hs
    have h1 : i / Q.t < Q.t := Nat.div_lt_of_lt_mul (by rw [sq] at hi; exact hi)
    have h2 : 2 * c < r := by omega
    by_contra hcon
    push_neg at hcon
    have h3 : I.p * r ≤ s.P.card * r := Nat.mul_le_mul_right _ hcon
    have h4 : 2 * I.p * c < I.p * r := by
      calc 2 * I.p * c = I.p * (2 * c) := by ring
        _ < I.p * r := Nat.mul_lt_mul_of_pos_left h2 hp
    omega
  have hdivs : ∀ i, (i + 1) % Q.t = 0 → (i + 1) / Q.t = i / Q.t + 1 := by
    intro i hmod
    rw [Nat.succ_div, if_pos (Nat.dvd_of_mod_eq_zero hmod)]
  have key : ∀ i, i ≤ Q.t ^ 2 → Inv r w (Q.st w i) (i / Q.t) := by
    intro i
    induction i with
    | zero => intro _; rw [Q.st_zero, Nat.zero_div]; exact init_inv I r w
    | succ i ih =>
      intro hi
      have hi' : i < Q.t ^ 2 := by omega
      have h := ih (by omega)
      have hP := hPlt i hi' (i / Q.t) le_rfl _ h.2.2.2.2.2
      obtain ⟨hmid, -⟩ := round_inv Q w A B g d r hd hrec hchild hw i _ h hP
      rw [Q.st_succ]
      split_ifs with hmod
      · have := (block_inv Q w r hbatch hrescan hw (Q.mid w i) (i / Q.t) hmid).1
        rwa [hdivs i hmod]
      · exact hmid.mono (Nat.div_le_div_right (by omega))
  refine ⟨key, ?_⟩
  intro i hi
  have h := key i (le_of_lt hi)
  have hP := hPlt i hi (i / Q.t) le_rfl _ h.2.2.2.2.2
  obtain ⟨hmid, hmono⟩ := round_inv Q w A B g d r hd hrec hchild hw i _ h hP
  refine ⟨hP, childI_record_len Q w d hrec hd i, ?_, ?_, ?_⟩
  · intro x u v huv
    rw [Q.st_succ]
    split_ifs with hmod
    · exact (block_inv Q w r hbatch hrescan hw (Q.mid w i) (i / Q.t) hmid).2.1 x u v
        (hmono x u v huv)
    · exact hmono x u v huv
  · intro v x hvx
    rw [Q.st_succ]
    split_ifs with hmod
    · rw [← Q.mid_σ w i] at hvx
      exact (block_inv Q w r hbatch hrescan hw (Q.mid w i) (i / Q.t) hmid).2.2 v x hvx
    · rw [Q.mid_σ w i]; exact ⟨x, hvx, le_rfl⟩
  · intro hmod
    rw [Q.st_succ, if_neg hmod, Q.mid_σ w i]
