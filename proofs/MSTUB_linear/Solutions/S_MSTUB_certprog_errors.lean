import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.Def_MSTUB_CertRun
import Definitions.Def_MSTUB_Rounds
import Theorems.Thm_MSTUB_certprog_invariants
import Theorems.Thm_MSTUB_good_round_supported
import Theorems.Thm_MSTUB_lift_support
import Theorems.Thm_MSTUB_msf_threshold_conn
import Theorems.Thm_MSTUB_sort_tree
import Theorems.Thm_MSTUB_kruskal_greedy
import Theorems.Thm_MSTUB_msf_of_supported

open Classical

namespace MSTUB.ErrAux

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

theorem conn_filter_mono {n m : ℕ} (ends : Fin m → Fin n × Fin n) (wk : Fin m → ℝ)
    {A B : Finset (Fin m)} (h : A ⊆ B) {x y : ℝ} (hxy : x ≤ y) {u v : Fin n}
    (huv : Conn ends (A.filter (fun f => wk f ≤ x)) u v) :
    Conn ends (B.filter (fun f => wk f ≤ y)) u v :=
  conn_mono ends (fun f hf => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hf
    exact Finset.mem_filter.2 ⟨h h1, le_trans h2 hxy⟩) huv

theorem conn_edge {n m : ℕ} (ends : Fin m → Fin n × Fin n) (wk : Fin m → ℝ)
    {A : Finset (Fin m)} {e : Fin m} (he : e ∈ A) {x : ℝ} (hx : wk e ≤ x) :
    Conn ends (A.filter (fun f => wk f ≤ x)) (ends e).1 (ends e).2 :=
  Relation.ReflTransGen.single ⟨e, Finset.mem_filter.2 ⟨he, hx⟩, Or.inl rfl⟩

variable {m : ℕ}

/-- The oracle merge dominates its edge set at every threshold. -/
theorem mergeMSF_dom (I : CertInst m) (M : Finset (Fin I.k)) (w : Fin m → ℝ)
    (hw : Function.Injective w) (x : ℝ) (u v : Fin I.p)
    (h : Conn I.ends (M.filter (fun f => (w ∘ I.lab) f ≤ x)) u v) :
    Conn I.ends (((mergeMSF I M).eval w).filter (fun f => (w ∘ I.lab) f ≤ x)) u v := by
  set emb : Fin M.card ↪ Fin I.k :=
    M.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _) with hemb
  have hev : (mergeMSF I M).eval w =
      (msfOf (fun j => I.ends (emb j)) (w ∘ (emb.trans I.lab))).map emb := by
    simp only [mergeMSF, OTree.eval_bind, OTree.eval_callMSF, OTree.eval_leaf]
    rfl
  rw [hev]
  set S := msfOf (fun j => I.ends (emb j)) (w ∘ (emb.trans I.lab)) with hS
  have hwi : Function.Injective (w ∘ (emb.trans I.lab)) := hw.comp (emb.trans I.lab).injective
  have hM : IsMSF (fun j => I.ends (emb j)) (w ∘ (emb.trans I.lab)) S := msfOf_spec _ _ hwi
  refine conn_lift I.ends (fun f hf => ?_) h
  obtain ⟨hfM, hfx⟩ := Finset.mem_filter.1 hf
  have hfr : ∃ j, emb j = f := ⟨M.equivFin ⟨f, hfM⟩, by simp [hemb]⟩
  obtain ⟨j, rfl⟩ := hfr
  have hc : Conn (fun j => I.ends (emb j))
      (Finset.univ.filter (fun i => (w ∘ (emb.trans I.lab)) i ≤ (w ∘ (emb.trans I.lab)) j))
      (I.ends (emb j)).1 (I.ends (emb j)).2 :=
    Relation.ReflTransGen.single ⟨j, by simp, Or.inl rfl⟩
  have h2 := MSTUB.msf_threshold_conn _ _ hwi S hM _ _ _ hc
  rw [← conn_map] at h2
  refine conn_mono I.ends (fun g hg => ?_) h2
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hg
  obtain ⟨hiS, hiw⟩ := Finset.mem_filter.1 hi
  refine Finset.mem_filter.2 ⟨Finset.mem_map_of_mem _ hiS, ?_⟩
  exact le_trans hiw hfx

theorem badRound_congr (t : ℕ) (a b : ℕ → Bool) (h : ∀ i, i < t ^ 2 → a i = b i) (j : ℕ)
    (hj : j < t ^ 2) : BadRound t a j ↔ BadRound t b j := by
  unfold BadRound
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by rw [← h j hj]; exact h1, fun i hi h3 h4 => by rw [← h i hi]; exact h2 i hi h3 h4⟩
    · exact Or.inr ⟨by rw [← h j hj]; exact h1, fun i hi h3 => h2 i hi (by rw [h i hi]; exact h3)⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by rw [h j hj]; exact h1, fun i hi h3 h4 => by rw [h i hi]; exact h2 i hi h3 h4⟩
    · exact Or.inr ⟨by rw [h j hj]; exact h1, fun i hi h3 => h2 i hi (by rw [← h i hi]; exact h3)⟩

theorem findIdx_append_ge {α : Type} (p : α → Bool) (l1 l2 : List α)
    (h : l1.length ≤ (l1 ++ l2).findIdx p) (hx : ∃ x ∈ l1 ++ l2, p x) : ∃ x ∈ l2, p x := by
  by_contra hn
  push Not at hn
  obtain ⟨x, hx, hpx⟩ := hx
  rcases List.mem_append.1 hx with h1 | h2
  · have hlt : l1.findIdx p < l1.length := List.findIdx_lt_length_of_exists ⟨x, h1, hpx⟩
    rw [List.findIdx_append, if_pos hlt] at h
    omega
  · exact absurd hpx (by simpa using hn x h2)

/-! ### Block end -/

section
variable (I : CertInst m)
  (batch : (Fin I.p → Option (Fin I.k)) → Finset (Fin I.k) →
      DTree m (Finset (Fin I.k) × Finset (Fin I.p) × (Fin I.p → Option (Fin I.k)) × Finset (Fin I.k)))
  (rescan : Finset (Fin I.k) → DTree m (Fin I.k → ℕ)) (s : CertState I) (w : Fin m → ℝ)

theorem blockEnd_F : ((blockEnd I batch rescan s).eval w).F =
    (mergeMSF I (s.F ∪ ((batch s.σ s.Bt).eval w).1)).eval w := by
  simp [blockEnd]

theorem blockEnd_R : ((blockEnd I batch rescan s).eval w).R =
    s.R ∪ ((batch s.σ s.Bt).eval w).2.2.2 := by
  simp [blockEnd]

theorem blockEnd_σ : ((blockEnd I batch rescan s).eval w).σ =
    ((batch s.σ s.Bt).eval w).2.2.1 := by
  simp [blockEnd]

end

/-! ### The run -/

section
variable {I : CertInst m} (Q : CertParams I) (w : Fin m → ℝ)

theorem R_step (i : ℕ) : (Q.st w i).R ⊆ (Q.st w (i + 1)).R := by
  rw [Q.st_succ w i]
  split
  · rw [blockEnd_R, Q.mid_R]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  · rw [Q.mid_R]; exact Finset.subset_union_left

theorem R_mono (i n : ℕ) : (Q.st w i).R ⊆ (Q.st w (i + n)).R := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact ih.trans (R_step Q w (i + n))

theorem up_sub (i : ℕ) : (Q.up w i).map (Q.childEmb w i) ⊆ (Q.st w (i + 1)).R := by
  have h : (Q.up w i).map (Q.childEmb w i) ⊆ (Q.mid w i).R := by
    rw [Q.mid_R]; exact Finset.subset_union_right
  rw [Q.st_succ w i]
  split
  · rw [blockEnd_R]; exact h.trans Finset.subset_union_left
  · exact h

theorem fail_sub (i : ℕ) (hi : (i + 1) % Q.t = 0) :
    (Q.batchOut w i).2.2.2 ⊆ (Q.st w (i + 1)).R := by
  rw [Q.st_succ w i, if_pos hi, blockEnd_R]
  exact Finset.subset_union_right

theorem mid_conn (hw : Function.Injective w) (i : ℕ) (x : ℝ) (u v : Fin I.p)
    (h : Conn I.ends ((Q.mid w i).F.filter (fun f => (w ∘ I.lab) f ≤ x)) u v) :
    Conn I.ends ((Q.st w (i + 1)).F.filter (fun f => (w ∘ I.lab) f ≤ x)) u v := by
  rw [Q.st_succ w i]
  split
  · rw [blockEnd_F]
    exact mergeMSF_dom I _ w hw x u v
      (conn_filter_mono I.ends _ Finset.subset_union_left le_rfl h)
  · exact h

theorem merge_conn (hw : Function.Injective w) (i : ℕ) (x : ℝ) (u v : Fin I.p)
    (h : Conn I.ends ((Q.mergeSet w i).filter (fun f => (w ∘ I.lab) f ≤ x)) u v) :
    Conn I.ends ((Q.st w (i + 1)).F.filter (fun f => (w ∘ I.lab) f ≤ x)) u v := by
  apply mid_conn Q w hw
  rw [Q.mid_F]
  exact mergeMSF_dom I _ w hw x u v h

theorem not_mult (t q c : ℕ) (h1 : q * t < c) (h2 : c < (q + 1) * t) : c % t ≠ 0 := by
  intro h
  have hc : c = (c / t) * t := by
    have := Nat.div_add_mod c t; rw [h] at this; linarith
  rw [hc] at h1 h2
  have a1 := Nat.lt_of_mul_lt_mul_right h1
  have a2 := Nat.lt_of_mul_lt_mul_right h2
  omega

theorem Bt_acc (j : ℕ) (e : Fin I.k) (he : e ∈ Q.rnd j)
    (hp : e ∉ projSet I (Q.st w j).σ (Q.st w j).P (Q.projX w j)) :
    ∀ n, j + n < (j / Q.t + 1) * Q.t → e ∈ (Q.mid w (j + n)).Bt := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [Q.mid_Bt]
    exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨he, hp⟩)
  | succ n ih =>
    intro hlt
    have hprev := ih (by omega)
    have hq : j / Q.t * Q.t ≤ j := Nat.div_mul_le_self j Q.t
    have hnm : (j + n + 1) % Q.t ≠ 0 := not_mult Q.t (j / Q.t) (j + n + 1) (by omega) (by omega)
    rw [show j + (n + 1) = (j + n) + 1 by omega, Q.mid_Bt, Q.st_succ w (j + n), if_neg hnm]
    exact Finset.mem_union_left _ hprev

theorem childEmb_mem (i : ℕ) (j : Fin (Q.childI w i).k) :
    Q.childEmb w i j ∈ projSet I (Q.st w i).σ (Q.st w i).P (Q.projX w i) :=
  ((projSet I (Q.st w i).σ (Q.st w i).P (Q.projX w i)).equivFin.symm j).2

theorem childEmb_rnd (i : ℕ) (j : Fin (Q.childI w i).k) : Q.ρ (Q.childEmb w i j) = i := by
  have h := childEmb_mem Q w i j
  unfold projSet at h
  have h2 := (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).1
  simpa [CertParams.rnd] using h2

theorem childEmb_surj (i : ℕ) (e : Fin I.k)
    (he : e ∈ projSet I (Q.st w i).σ (Q.st w i).P (Q.projX w i)) :
    ∃ j, Q.childEmb w i j = e :=
  ⟨(projSet I (Q.st w i).σ (Q.st w i).P (Q.projX w i)).equivFin ⟨e, he⟩, by
    show (((projSet I (Q.st w i).σ (Q.st w i).P (Q.projX w i)).equivFin.symm
      ((projSet I (Q.st w i).σ (Q.st w i).P (Q.projX w i)).equivFin ⟨e, he⟩) : Fin I.k)) = e
    rw [Equiv.symm_apply_apply]⟩

theorem child_lab (i : ℕ) (j : Fin (Q.childI w i).k) :
    (Q.childI w i).lab j = I.lab (Q.childEmb w i j) := rfl

theorem child_record (i : ℕ) (j : Fin (Q.childI w i).k) :
    (Q.childI w i).record j = I.record (Q.childEmb w i j) ++
      (((Q.st w i).σ (I.ends (Q.childEmb w i j)).1).toList ++
        ((Q.st w i).σ (I.ends (Q.childEmb w i j)).2).toList).map I.lab := rfl

theorem child_ends1 (i : ℕ) (j : Fin (Q.childI w i).k) :
    portal I.ends (Q.st w i).σ (I.ends (Q.childEmb w i j)).1 =
      some ((Q.st w i).P.equivFin.symm ((Q.childI w i).ends j).1).1 := by
  simp only [CertParams.childI, CertParams.childEmb, childInst, portalIdx, Equiv.symm_apply_apply]
  exact (Finset.mem_filter.1 ((projSet I (Q.st w i).σ (Q.st w i).P
    (Q.projX w i)).equivFin.symm j).2).2.1.choose_spec.2

theorem child_ends2 (i : ℕ) (j : Fin (Q.childI w i).k) :
    portal I.ends (Q.st w i).σ (I.ends (Q.childEmb w i j)).2 =
      some ((Q.st w i).P.equivFin.symm ((Q.childI w i).ends j).2).1 := by
  simp only [CertParams.childI, CertParams.childEmb, childInst, portalIdx, Equiv.symm_apply_apply]
  exact (Finset.mem_filter.1 ((projSet I (Q.st w i).σ (Q.st w i).P
    (Q.projX w i)).equivFin.symm j).2).2.2.choose_spec.2

end

end MSTUB.ErrAux

open MSTUB MSTUB.ErrAux in
theorem CGSol.S_MSTUB_certprog_errors.solution {m : ℕ} (A : ℝ) (B g : ℕ → ℝ) (d r : ℕ)
    (I : MSTUB.CertInst m) (Q : MSTUB.CertParams I)
    (ht : 0 < Q.t) (hr : 2 * Q.t < r) (hk : 0 < I.k) (hd : 1 ≤ d)
    (hρ : ∀ e, Q.ρ e < Q.t ^ 2)
    (hrec : ∀ e, (I.record e).length ≤ 2 * (d - 1))
    (hbatch : ∀ (σ : Fin I.p → Option (Fin I.k)) (Bt : Finset (Fin I.k)) (w : Fin m → ℝ),
      Function.Injective w →
      let D := (Q.batch σ Bt).eval w |>.1
      let P' := (Q.batch σ Bt).eval w |>.2.1
      let σ' := (Q.batch σ Bt).eval w |>.2.2.1
      let fail := (Q.batch σ Bt).eval w |>.2.2.2
      let wk : Fin I.k → ℝ := w ∘ I.lab
      D ⊆ Bt ∧ (∀ e ∈ D, I.Adm w e) ∧ P'.card * r ≤ 2 * I.p ∧
      fail ⊆ Bt ∧ (∀ e ∈ fail, ¬ I.Adm w e) ∧
      (∀ v s, σ' v = some s → σ v = some s ∨
        (s ∈ D ∧ ((I.ends s).1 = v ∨ (I.ends s).2 = v) ∧ MSTUB.other I.ends v s ∈ P')) ∧
      (∀ v s, σ v = some s → ∃ s', σ' v = some s' ∧ wk s' ≤ wk s) ∧
      (∀ Fnew : Finset (Fin I.k),
        (∀ (x : ℝ) u v, MSTUB.Conn I.ends (D.filter (fun f => wk f ≤ x)) u v →
          MSTUB.Conn I.ends (Fnew.filter (fun f => wk f ≤ x)) u v) →
        ∀ e ∈ Bt, e ∉ fail →
          MSTUB.Supported I.ends wk Fnew e ∨
          ∃ su sv, σ' (I.ends e).1 = some su ∧ σ' (I.ends e).2 = some sv ∧
            wk su ≤ wk e ∧ wk sv ≤ wk e))
    (hrescan : ∀ (S : Finset (Fin I.k)) (w : Fin m → ℝ), Function.Injective w →
      (∀ e ∈ S, ¬ I.Adm w e) → ∀ e ∈ S, (Q.rescan S).eval w e = I.badPos w e)
    (hchild : ∀ I' : MSTUB.CertInst m, I'.p < I.p → (∀ e, (I'.record e).length ≤ 2 * d) →
      MSTUB.CertSpecP A B g (d + 1) I' (Q.child I'))
    (w : Fin m → ℝ) (hw : Function.Injective w) :
    let wk : Fin I.k → ℝ := w ∘ I.lab
    let wrong : ℕ := ∑ i ∈ Finset.range (Q.t ^ 2), ((Q.rnd i).filter (fun e =>
      Q.estOut w i e ≠ MSTUB.pref I.ends wk (Q.st w i).σ (Q.st w i).F e)).card
    let bad : ℕ := (Finset.univ.filter (fun e => MSTUB.BadRound Q.t
      (fun i => MSTUB.pref I.ends wk (Q.st w i).σ (Q.st w i).F e) (Q.ρ e))).card
    (MSTUB.unsupported I.ends wk (Q.st w (Q.t ^ 2)).F \ (Q.st w (Q.t ^ 2)).R).card ≤
        (∑ i ∈ Finset.range (Q.t ^ 2),
          (MSTUB.unsupported (Q.childI w i).ends (w ∘ (Q.childI w i).lab) (Q.childOut w i).1 \
            (Q.childOut w i).2.1).card) + wrong + bad ∧
      ∑ i ∈ Finset.range (Q.t ^ 2), (Q.R2 w i).card ≤ wrong + bad := by
  intro wk wrong bad
  have hinv := MSTUB.certprog_invariants A B g d r I Q ht hr hk hd hrec
    (fun σ Bt w hw => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hbatch σ Bt w hw
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩) hrescan hchild w hw
  obtain ⟨hI1, hI2⟩ := hinv
  set T := Q.t ^ 2 with hT
  have hmin : ∀ i, i ≤ T → min i T = i := fun i hi => Nat.min_eq_left hi
  have hmax : ∀ i, T ≤ i → min i T = T := fun i hi => Nat.min_eq_right hi
  let Fs : ℕ → Finset (Fin I.k) := fun i => (Q.st w (min i T)).F
  let σs : ℕ → Fin I.p → Option (Fin I.k) := fun i => (Q.st w (min i T)).σ
  have hFs : ∀ i, i ≤ T → Fs i = (Q.st w i).F := fun i hi => by simp only [Fs, hmin i hi]
  have hσs : ∀ i, i ≤ T → σs i = (Q.st w i).σ := fun i hi => by simp only [σs, hmin i hi]
  have hmono : ∀ i (x : ℝ) u v, Conn I.ends ((Fs i).filter (fun f => wk f ≤ x)) u v →
      Conn I.ends ((Fs (i + 1)).filter (fun f => wk f ≤ x)) u v := by
    intro i x u v h
    by_cases hi : i < T
    · rw [hFs i hi.le] at h; rw [hFs (i + 1) hi]
      exact (hI2 i hi).2.2.1 x u v h
    · have h1 : Fs i = Fs (i + 1) := by simp only [Fs, hmax i (by omega), hmax (i + 1) (by omega)]
      rw [← h1]; exact h
  have hblock : ∀ i, (i + 1) % Q.t ≠ 0 → σs (i + 1) = σs i := by
    intro i hi
    by_cases hiT : i < T
    · rw [hσs i hiT.le, hσs (i + 1) hiT]; exact (hI2 i hiT).2.2.2.2 hi
    · simp only [σs, hmax i (by omega), hmax (i + 1) (by omega)]
  have hspoke : ∀ i v s, σs i v = some s →
      Conn I.ends ((Fs i).filter (fun f => wk f ≤ wk s)) v (other I.ends v s) := by
    intro i v s hs
    exact ((hI1 (min i T) (min_le_right _ _)).2.2.2.2.1 v s hs).2
  have hpersist : ∀ i v s, σs i v = some s → ∃ s', σs (i + 1) v = some s' ∧ wk s' ≤ wk s := by
    intro i v s hs
    by_cases hiT : i < T
    · rw [hσs i hiT.le] at hs; rw [hσs (i + 1) hiT]
      exact (hI2 i hiT).2.2.2.1 v s hs
    · refine ⟨s, ?_, le_rfl⟩
      have h1 : σs (i + 1) = σs i := by simp only [σs, hmax i (by omega), hmax (i + 1) (by omega)]
      rw [h1]; exact hs
  have hgrs := fun e => MSTUB.good_round_supported I.ends wk Q.t σs Fs hmono hblock hspoke
    hpersist e (Q.ρ e) (hρ e)
  have hagree : ∀ e i, i < T → pref I.ends wk (σs i) (Fs i) e =
      pref I.ends wk (Q.st w i).σ (Q.st w i).F e := fun e i hi => by
    rw [hFs i hi.le, hσs i hi.le]
  have hbad : ∀ e, BadRound Q.t (fun i => pref I.ends wk (σs i) (Fs i) e) (Q.ρ e) ↔
      BadRound Q.t (fun i => pref I.ends wk (Q.st w i).σ (Q.st w i).F e) (Q.ρ e) :=
    fun e => badRound_congr Q.t _ _ (fun i hi => hagree e i hi) _ (hρ e)
  let Wset : Finset (Fin I.k) := Finset.univ.filter (fun e =>
    Q.estOut w (Q.ρ e) e ≠ pref I.ends wk (Q.st w (Q.ρ e)).σ (Q.st w (Q.ρ e)).F e)
  let Bset : Finset (Fin I.k) := Finset.univ.filter (fun e => BadRound Q.t
      (fun i => pref I.ends wk (Q.st w i).σ (Q.st w i).F e) (Q.ρ e))
  let Ubig : Finset (Fin I.k) := (Finset.range T).biUnion (fun i =>
    (unsupported (Q.childI w i).ends (w ∘ (Q.childI w i).lab) (Q.childOut w i).1 \
      (Q.childOut w i).2.1).map (Q.childEmb w i))
  have hWc : Wset.card ≤ wrong := by
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro e he
    simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [Finset.mem_biUnion]
    exact ⟨Q.ρ e, Finset.mem_range.2 (hρ e), Finset.mem_filter.2 ⟨by simp [CertParams.rnd], he⟩⟩
  have hBc : Bset.card = bad := rfl
  have hUc : Ubig.card ≤ ∑ i ∈ Finset.range T,
      (unsupported (Q.childI w i).ends (w ∘ (Q.childI w i).lab) (Q.childOut w i).1 \
        (Q.childOut w i).2.1).card :=
    le_trans Finset.card_biUnion_le (le_of_eq (Finset.sum_congr rfl fun i _ => Finset.card_map _))
  have hRT : ∀ i, i ≤ T → (Q.st w i).R ⊆ (Q.st w T).R := fun i hi => by
    have h := R_mono Q w i (T - i)
    rwa [show i + (T - i) = T by omega] at h
  -- part 1: every unsupported, non-rejected edge is a child error, wrong, or bad
  have key1 : ∀ e, e ∈ unsupported I.ends wk (Q.st w T).F \ (Q.st w T).R →
      e ∈ Ubig ∪ Wset ∪ Bset := by
    intro e he
    obtain ⟨heU, heR⟩ := Finset.mem_sdiff.1 he
    simp only [unsupported, Finset.mem_filter, Finset.mem_univ, true_and] at heU
    by_contra hcon
    simp only [Finset.mem_union, not_or] at hcon
    obtain ⟨⟨hU, hW⟩, hB⟩ := hcon
    apply heU
    have hj : Q.ρ e < T := hρ e
    have hest : Q.estOut w (Q.ρ e) e = pref I.ends wk (Q.st w (Q.ρ e)).σ (Q.st w (Q.ρ e)).F e := by
      by_contra h; exact hW (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have hnb : ¬ BadRound Q.t (fun i => pref I.ends wk (σs i) (Fs i) e) (Q.ρ e) := by
      rw [hbad e]; intro h; exact hB (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    obtain ⟨hp1, -⟩ := hgrs e
    have hfin := hp1 ?_ ?_ hnb
    · rw [hFs T le_rfl] at hfin; exact hfin
    · -- find
      intro ha
      have ha' : Q.estOut w (Q.ρ e) e = true := by rw [hest, ← hagree e _ hj]; exact ha
      set j := Q.ρ e with hjdef
      have hq : j / Q.t < Q.t := Nat.div_lt_of_lt_mul (by rw [← pow_two]; exact hj)
      have hjlt : j < j / Q.t * Q.t + Q.t := Nat.lt_div_mul_add ht
      have hqt : (j / Q.t + 1) * Q.t = j / Q.t * Q.t + Q.t := by ring
      have hqT : (j / Q.t + 1) * Q.t ≤ T := by
        rw [hT, pow_two]; exact Nat.mul_le_mul_right _ hq
      set b := (j / Q.t + 1) * Q.t - 1 with hb
      have hb1 : b + 1 = (j / Q.t + 1) * Q.t := by omega
      have hpX : e ∉ projSet I (Q.st w j).σ (Q.st w j).P (Q.projX w j) := by
        intro h
        simp only [projSet, CertParams.projX, Finset.mem_filter] at h
        rw [ha'] at h; exact Bool.noConfusion h.1.2
      have hBt : e ∈ (Q.mid w b).Bt := by
        have := Bt_acc Q w j e (by simp [CertParams.rnd, hjdef]) hpX (b - j) (by omega)
        rwa [show j + (b - j) = b by omega] at this
      have hbm : (b + 1) % Q.t = 0 := by rw [hb1]; simp
      obtain ⟨-, -, -, -, -, -, -, hsupp⟩ := hbatch (Q.mid w b).σ (Q.mid w b).Bt w hw
      have hst : Q.st w (b + 1) = (blockEnd I Q.batch Q.rescan (Q.mid w b)).eval w := by
        rw [Q.st_succ w b, if_pos hbm]
      by_cases hf : e ∈ (Q.batchOut w b).2.2.2
      · exfalso; apply heR
        exact hRT (b + 1) (by omega) (fail_sub Q w b hbm hf)
      · have hdom : ∀ (x : ℝ) u v,
            Conn I.ends (((Q.batch (Q.mid w b).σ (Q.mid w b).Bt).eval w).1.filter
              (fun f => wk f ≤ x)) u v →
            Conn I.ends ((Q.st w (b + 1)).F.filter (fun f => wk f ≤ x)) u v := by
          intro x u v h
          rw [hst, blockEnd_F]
          exact mergeMSF_dom I _ w hw x u v
            (conn_filter_mono I.ends _ Finset.subset_union_right le_rfl h)
        have hres := hsupp (Q.st w (b + 1)).F hdom e hBt hf
        rw [← hb1, hFs (b + 1) (by omega), hσs (b + 1) (by omega)]
        rw [hst, blockEnd_σ]
        rw [hst] at hres
        exact hres
    · -- project
      intro ha su sv hsu hsv
      rw [hσs _ hj.le] at hsu hsv
      rw [hFs _ hj]
      have ha' : Q.estOut w (Q.ρ e) e = false := by rw [hest, ← hagree e _ hj]; exact ha
      set j := Q.ρ e with hjdef
      have hX : e ∈ Q.projX w j :=
        Finset.mem_filter.2 ⟨by simp [CertParams.rnd, hjdef], ha'⟩
      have hPu := ((hI1 j hj.le).2.2.2.2.1 _ su hsu).1
      have hPv := ((hI1 j hj.le).2.2.2.2.1 _ sv hsv).1
      have hproj : e ∈ projSet I (Q.st w j).σ (Q.st w j).P (Q.projX w j) :=
        Finset.mem_filter.2 ⟨hX, ⟨_, hPu, by simp [portal, hsu]⟩, ⟨_, hPv, by simp [portal, hsv]⟩⟩
      obtain ⟨j', hje⟩ := childEmb_surj Q w j e hproj
      have hmerge : e ∈ Q.mergeSet w j → Conn I.ends ((Q.st w (j + 1)).F.filter
          (fun f => wk f ≤ max (wk e) (max (wk su) (wk sv)))) (I.ends e).1 (I.ends e).2 :=
        fun hm => merge_conn Q w hw j _ _ _
          (conn_edge I.ends wk hm (le_max_left _ _))
      have hC := hchild (Q.childI w j) (hI2 j hj).1 (hI2 j hj).2.1 w hw
      obtain ⟨-, hCadm, -, -, -, -⟩ := hC
      by_cases hR' : j' ∈ (Q.childOut w j).2.1
      · by_cases hR2 : j' ∈ Q.R2 w j
        · apply hmerge; rw [← hje]
          exact Finset.mem_union_right _ (Finset.mem_map_of_mem _ hR2)
        · exfalso; apply heR
          have h1 := up_sub Q w j (Finset.mem_map_of_mem _ (Finset.mem_sdiff.2 ⟨hR', hR2⟩))
          rw [hje] at h1
          exact hRT (j + 1) hj h1
      · by_cases hF' : j' ∈ (Q.childOut w j).1
        · apply hmerge; rw [← hje]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_map_of_mem _ hF'))
        · by_cases hUs : j' ∈ unsupported (Q.childI w j).ends (w ∘ (Q.childI w j).lab)
              (Q.childOut w j).1
          · exfalso; apply hU
            refine Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, ?_⟩
            rw [← hje]
            exact Finset.mem_map_of_mem _ (Finset.mem_sdiff.2 ⟨hUs, hR'⟩)
          · have hsup : Supported (Q.childI w j).ends (w ∘ (Q.childI w j).lab)
                (Q.childOut w j).1 j' := by
              by_contra h; exact hUs (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
            have hx' := child_ends1 Q w j j'
            have hy' := child_ends2 Q w j j'
            rw [hje] at hx' hy'
            simp only [portal, hsu, hsv, Option.map_some, Option.some.injEq] at hx' hy'
            have hl := MSTUB.lift_support I.ends wk (Q.mergeSet w j) (Q.st w j).σ ?_
              (hI1 j hj.le).2.2.2.1 (Q.childI w j).ends
              (fun x => ((Q.st w j).P.equivFin.symm x).1) (Q.childEmb w j) (Q.childOut w j).1
              ?_ ?_ e su sv hsu hsv ((Q.childI w j).ends j').1 ((Q.childI w j).ends j').2
              hx'.symm hy'.symm (wk e) (by rw [← hje]; exact hsup)
            · exact merge_conn Q w hw j _ _ _ hl
            · intro v s hs
              have hc := ((hI1 j hj.le).2.2.2.2.1 v s hs).2
              have hc' := conn_filter_mono I.ends wk
                (show (Q.st w j).F ⊆ Q.mergeSet w j from
                  Finset.subset_union_left.trans Finset.subset_union_left) le_rfl hc
              by_cases h' : (I.ends s).1 = v
              · unfold other at hc'; rw [if_pos h'] at hc'; rw [h']; exact hc'
              · rcases (hI1 j hj.le).2.2.2.1 v s hs with h | h
                · exact absurd h h'
                · unfold other at hc'; rw [if_neg h'] at hc'; rw [h]
                  exact conn_symm _ _ hc'
            · intro i hi
              have h1 := child_ends1 Q w j i
              have h2 := child_ends2 Q w j i
              unfold portal at h1 h2
              obtain ⟨a, ha1, ha2⟩ := Option.map_eq_some_iff.1 h1
              obtain ⟨b, hb1, hb2⟩ := Option.map_eq_some_iff.1 h2
              have hadm : (Q.childI w j).Adm w i := hCadm i hi
              unfold CertInst.Adm at hadm
              refine ⟨a, b, ha1, hb1, ha2.symm, hb2.symm, ?_, ?_⟩
              · exact hadm (I.lab a) (by rw [child_record, ha1]; simp)
              · exact hadm (I.lab b) (by rw [child_record, hb1]; simp)
            · intro i hi
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_map_of_mem _ hi))
  -- part 2: every edge of R'' is wrong or bad
  have key2 : ∀ i ∈ Finset.range T, ∀ j' ∈ Q.R2 w i, Q.childEmb w i j' ∈ Wset ∪ Bset := by
    intro i hi j' hj'
    have hiT : i < T := Finset.mem_range.1 hi
    have hρe : Q.ρ (Q.childEmb w i j') = i := childEmb_rnd Q w i j'
    set e := Q.childEmb w i j' with hedef
    by_cases hW : e ∈ Wset
    · exact Finset.mem_union_left _ hW
    apply Finset.mem_union_right
    have hest : Q.estOut w i e = pref I.ends wk (Q.st w i).σ (Q.st w i).F e := by
      by_contra h; apply hW; refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩; rw [hρe]; exact h
    have hpS := childEmb_mem Q w i j'
    have hX : Q.estOut w i e = false := by
      simp only [projSet, CertParams.projX, Finset.mem_filter] at hpS
      exact hpS.1.2
    have h1 := child_ends1 Q w i j'
    have h2 := child_ends2 Q w i j'
    unfold portal at h1 h2
    obtain ⟨su, hsu, -⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨sv, hsv, -⟩ := Option.map_eq_some_iff.1 h2
    have hC := hchild (Q.childI w i) (hI2 i hiT).1 (hI2 i hiT).2.1 w hw
    obtain ⟨-, -, hCR, -, -, -⟩ := hC
    obtain ⟨hR'mem, hlen⟩ := Finset.mem_filter.1 hj'
    obtain ⟨hnadm, hpos⟩ := hCR j' hR'mem
    have hpos' : (Q.childOut w i).2.2 j' = (Q.childI w i).badPos w j' := hpos
    have hlt : wk e < max (wk su) (wk sv) := by
      have hge : (I.record e).length ≤ ((Q.childI w i).record j').findIdx
          (fun s => decide (w ((Q.childI w i).lab j') < w s)) := by
        rw [hpos'] at hlen; exact hlen
      have hex : ∃ x ∈ (Q.childI w i).record j',
          decide (w ((Q.childI w i).lab j') < w x) = true := by
        unfold CertInst.Adm at hnadm
        push Not at hnadm
        obtain ⟨x, hx, hxl⟩ := hnadm
        exact ⟨x, hx, by simpa using hxl⟩
      rw [child_record] at hge hex
      obtain ⟨x, hx, hpx⟩ := findIdx_append_ge _ _ _ hge hex
      rw [hsu, hsv] at hx
      simp only [Option.toList_some, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [decide_eq_true_eq] at hpx
      rcases hx with rfl | rfl
      · exact lt_max_of_lt_left hpx
      · exact lt_max_of_lt_right hpx
    obtain ⟨-, hp2⟩ := hgrs e
    have hB := hp2 ?_ su sv ?_ ?_ hlt ?_
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hbad e).1 hB⟩
    · show pref I.ends wk (σs (Q.ρ e)) (Fs (Q.ρ e)) e = false
      rw [hagree e _ (hρe ▸ hiT), hρe, ← hest]; exact hX
    · show σs (Q.ρ e) (I.ends e).1 = some su
      rw [hρe, hσs i hiT.le]; exact hsu
    · show σs (Q.ρ e) (I.ends e).2 = some sv
      rw [hρe, hσs i hiT.le]; exact hsv
    · show Conn I.ends ((Fs (Q.ρ e + 1)).filter (fun f => wk f ≤ max (wk su) (wk sv)))
        (I.ends e).1 (I.ends e).2
      rw [hρe, hFs (i + 1) hiT]
      exact merge_conn Q w hw i _ _ _ (conn_edge I.ends wk
        (Finset.mem_union_right _ (Finset.mem_map_of_mem _ hj')) hlt.le)
  constructor
  · calc (unsupported I.ends wk (Q.st w T).F \ (Q.st w T).R).card
        ≤ (Ubig ∪ Wset ∪ Bset).card := Finset.card_le_card (fun e he => key1 e he)
      _ ≤ Ubig.card + Wset.card + Bset.card := by
        have h1 := Finset.card_union_le (Ubig ∪ Wset) Bset
        have h2 := Finset.card_union_le Ubig Wset
        omega
      _ ≤ _ := by omega
  · have hdisj : ((Finset.range T : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun i => (Q.R2 w i).map (Q.childEmb w i)) := by
      intro i _ i' _ hii'
      rw [Function.onFun, Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨a, -, ha⟩ := Finset.mem_map.1 h1
      obtain ⟨b, -, hb⟩ := Finset.mem_map.1 h2
      have h3 := childEmb_rnd Q w i a
      have h4 := childEmb_rnd Q w i' b
      rw [ha] at h3; rw [hb] at h4
      exact hii' (h3.symm.trans h4)
    calc ∑ i ∈ Finset.range T, (Q.R2 w i).card
        = ((Finset.range T).biUnion (fun i => (Q.R2 w i).map (Q.childEmb w i))).card := by
          rw [Finset.card_biUnion hdisj]; simp
      _ ≤ (Wset ∪ Bset).card := Finset.card_le_card (fun e he => by
          obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.1 he
          obtain ⟨j', hj', rfl⟩ := Finset.mem_map.1 he
          exact key2 i hi j' hj')
      _ ≤ Wset.card + Bset.card := Finset.card_union_le _ _
      _ ≤ wrong + bad := by omega
