import Definitions.Def_MSTUB_Boruvka

open Classical

namespace MSTUB.PMaxAux

variable {n m : ℕ} {ends : Fin m → Fin n × Fin n}

theorem adj_symm {S : Finset (Fin m)} {u v : Fin n} :
    MSTUB.Adj ends S u v → MSTUB.Adj ends S v u := by
  rintro ⟨e, he, h | h⟩
  · exact ⟨e, he, Or.inr h⟩
  · exact ⟨e, he, Or.inl h⟩

theorem conn_symm {S : Finset (Fin m)} {u v : Fin n}
    (h : MSTUB.Conn ends S u v) : MSTUB.Conn ends S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (adj_symm hab) ih

theorem conn_trans {S : Finset (Fin m)} {u v x : Fin n}
    (h : MSTUB.Conn ends S u v) (h' : MSTUB.Conn ends S v x) : MSTUB.Conn ends S u x :=
  Relation.ReflTransGen.trans h h'

theorem conn_mono {S S' : Finset (Fin m)} (hS : S ⊆ S')
    {u v : Fin n} (h : MSTUB.Conn ends S u v) : MSTUB.Conn ends S' u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨e, he, h⟩ := hab
    exact ih.tail ⟨e, hS he, h⟩

theorem conn_edge {S : Finset (Fin m)} {e : Fin m} (he : e ∈ S) :
    MSTUB.Conn ends S (ends e).1 (ends e).2 :=
  Relation.ReflTransGen.single ⟨e, he, Or.inl rfl⟩

theorem conn_empty {u v : Fin n} (h : MSTUB.Conn ends ∅ u v) : u = v := by
  induction h with
  | refl => rfl
  | tail _ hab _ =>
    obtain ⟨e, he, _⟩ := hab
    simp at he

theorem conn_insert {H : Finset (Fin m)} {f : Fin m}
    {x y : Fin n} (hxy : MSTUB.Conn ends (insert f H) x y) :
    MSTUB.Conn ends H x y ∨
      (MSTUB.Conn ends H x (ends f).1 ∧ MSTUB.Conn ends H (ends f).2 y) ∨
      (MSTUB.Conn ends H x (ends f).2 ∧ MSTUB.Conn ends H (ends f).1 y) := by
  induction hxy with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    obtain ⟨g, hg, hgbc⟩ := hbc
    rcases Finset.mem_insert.mp hg with rfl | hgH
    · rcases hgbc with h1 | h1
      · rw [h1] at ih ⊢
        simp only at ih ⊢
        rcases ih with h | ⟨h, h'⟩ | ⟨h, h'⟩
        · exact Or.inr (Or.inl ⟨h, Relation.ReflTransGen.refl⟩)
        · exact Or.inl (conn_trans h (conn_symm h'))
        · exact Or.inl h
      · rw [h1] at ih ⊢
        simp only at ih ⊢
        rcases ih with h | ⟨h, h'⟩ | ⟨h, h'⟩
        · exact Or.inr (Or.inr ⟨h, Relation.ReflTransGen.refl⟩)
        · exact Or.inl h
        · exact Or.inl (conn_trans h (conn_symm h'))
    · have hstep : MSTUB.Conn ends H b c := Relation.ReflTransGen.single ⟨g, hgH, hgbc⟩
      rcases ih with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl (conn_trans h hstep)
      · exact Or.inr (Or.inl ⟨h, conn_trans h' hstep⟩)
      · exact Or.inr (Or.inr ⟨h, conn_trans h' hstep⟩)

theorem forest_subset {S T : Finset (Fin m)}
    (hS : MSTUB.IsForest ends S) (hT : T ⊆ S) : MSTUB.IsForest ends T := by
  intro e he
  obtain ⟨h1, h2⟩ := hS e (hT he)
  exact ⟨h1, fun h => h2 (conn_mono (Finset.erase_subset_erase e hT) h)⟩

/-- `u`, `v` sit on the two sides of the edge `g` in `R`. -/
def Sides (ends : Fin m → Fin n × Fin n) (R : Finset (Fin m)) (g : Fin m) (u v : Fin n) : Prop :=
  (MSTUB.Conn ends R u (ends g).1 ∧ MSTUB.Conn ends R (ends g).2 v) ∨
    (MSTUB.Conn ends R u (ends g).2 ∧ MSTUB.Conn ends R (ends g).1 v)

theorem conn_insert' {H : Finset (Fin m)} {f : Fin m} {x y : Fin n}
    (hxy : MSTUB.Conn ends (insert f H) x y) : MSTUB.Conn ends H x y ∨ Sides ends H f x y :=
  (conn_insert hxy).imp_right id

theorem sides_join {R : Finset (Fin m)} {f f' : Fin m} {u v : Fin n}
    (h : Sides ends R f u v) (h' : Sides ends R f' u v) :
    MSTUB.Conn ends (insert f' R) (ends f).1 (ends f).2 := by
  have hm : R ⊆ insert f' R := Finset.subset_insert _ _
  have he : MSTUB.Conn ends (insert f' R) (ends f').1 (ends f').2 :=
    conn_edge (Finset.mem_insert_self _ _)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · exact conn_trans (conn_mono hm (conn_symm h1)) (conn_trans (conn_mono hm h1')
      (conn_trans he (conn_trans (conn_mono hm h2') (conn_mono hm (conn_symm h2)))))
  · exact conn_trans (conn_mono hm (conn_symm h1)) (conn_trans (conn_mono hm h1')
      (conn_trans (conn_symm he) (conn_trans (conn_mono hm h2') (conn_mono hm (conn_symm h2)))))
  · exact conn_trans (conn_mono hm h2) (conn_trans (conn_mono hm (conn_symm h2'))
      (conn_trans (conn_symm he) (conn_trans (conn_mono hm (conn_symm h1')) (conn_mono hm h1))))
  · exact conn_trans (conn_mono hm h2) (conn_trans (conn_mono hm (conn_symm h2'))
      (conn_trans he (conn_trans (conn_mono hm (conn_symm h1')) (conn_mono hm h1))))

theorem lightest_mem (w : Fin m → ℝ) {A : Finset (Fin m)} {e : Fin m}
    (h : MSTUB.lightest w A = some e) : e ∈ A := by
  unfold MSTUB.lightest at h
  split_ifs at h with hA
  · cases h
    exact (Classical.choose_spec (A.exists_min_image w hA)).1

theorem lightest_min (w : Fin m → ℝ) {A : Finset (Fin m)} {e : Fin m}
    (h : MSTUB.lightest w A = some e) : ∀ f ∈ A, w e ≤ w f := by
  unfold MSTUB.lightest at h
  split_ifs at h with hA
  · cases h
    exact (Classical.choose_spec (A.exists_min_image w hA)).2

theorem lightest_some (w : Fin m → ℝ) (A : Finset (Fin m)) (hA : A.Nonempty) :
    ∃ e, MSTUB.lightest w A = some e := by
  unfold MSTUB.lightest
  rw [dif_pos hA]
  exact ⟨_, rfl⟩

theorem leaving_sub (F S : Finset (Fin m)) (u : Fin n) :
    MSTUB.leaving ends F S u ⊆ F := Finset.filter_subset _ _

theorem leaving_mono {F F' S : Finset (Fin m)} (h : F' ⊆ F) (u : Fin n) :
    MSTUB.leaving ends F' S u ⊆ MSTUB.leaving ends F S u := by
  intro e he
  simp only [MSTUB.leaving, Finset.mem_filter] at he ⊢
  exact ⟨h he.1, he.2⟩

theorem leaving_congr (F S : Finset (Fin m)) (u v : Fin n)
    (h : MSTUB.Conn ends S u v) : MSTUB.leaving ends F S u = MSTUB.leaving ends F S v := by
  unfold MSTUB.leaving
  apply Finset.filter_congr
  intro e _
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, Or.inl (conn_trans (conn_symm h) h2)⟩
    · exact ⟨h1, Or.inr (conn_trans (conn_symm h) h2)⟩
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, Or.inl (conn_trans h h2)⟩
    · exact ⟨h1, Or.inr (conn_trans h h2)⟩

theorem not_mem_of_leaving {F S : Finset (Fin m)} {u : Fin n} {f : Fin m}
    (hf : f ∈ MSTUB.leaving ends F S u) : f ∉ S := by
  intro hfS
  simp only [MSTUB.leaving, Finset.mem_filter] at hf
  exact hf.2.1 (conn_edge hfS)

theorem bseq_succ (w : Fin m → ℝ) (F : Finset (Fin m)) (h : ℕ) :
    MSTUB.bseq ends w F (h + 1) = MSTUB.bseq ends w F h ∪ Finset.univ.filter
      (fun e => ∃ u : Fin n,
        MSTUB.lightest w (MSTUB.leaving ends F (MSTUB.bseq ends w F h) u) = some e) := rfl

theorem bseq_sub (w : Fin m → ℝ) (F : Finset (Fin m)) (h : ℕ) :
    MSTUB.bseq ends w F h ⊆ F := by
  induction h with
  | zero => intro e he; simp [MSTUB.bseq] at he
  | succ h ih =>
    rw [bseq_succ]
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact ih he
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨u, hu⟩ := he
      exact leaving_sub F _ u (lightest_mem w hu)

theorem crossing (F S : Finset (Fin m)) {u c : Fin n}
    (h : MSTUB.Conn ends F u c) :
    MSTUB.Conn ends S u c ∨ (MSTUB.leaving ends F S u).Nonempty := by
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | tail _ hab ih =>
    rcases ih with hub | hne
    · obtain ⟨e, he, hends⟩ := hab
      by_cases hc : MSTUB.Conn ends S (ends e).1 (ends e).2
      · left
        rcases hends with h1 | h1
        · rw [h1] at hc; exact conn_trans hub hc
        · rw [h1] at hc; exact conn_trans hub (conn_symm hc)
      · right
        refine ⟨e, ?_⟩
        simp only [MSTUB.leaving, Finset.mem_filter]
        refine ⟨he, hc, ?_⟩
        rcases hends with h1 | h1
        · left; rw [h1]; exact hub
        · right; rw [h1]; exact hub
    · exact Or.inr hne

/-- Cut lemma: if `u, v` are connected in the forest `F` but not in `S ⊆ F`, some edge of
the `F`-path from `u` to `v` leaves the `S`-component of `u`. -/
theorem cut_aux (S : Finset (Fin m)) (N : ℕ) : ∀ F : Finset (Fin m), F.card ≤ N →
    MSTUB.IsForest ends F → S ⊆ F → ∀ u v : Fin n, MSTUB.Conn ends F u v →
    ¬ MSTUB.Conn ends S u v →
    ∃ f ∈ MSTUB.leaving ends F S u, ¬ MSTUB.Conn ends (F.erase f) u v := by
  induction N with
  | zero =>
    intro F hc _ _ u v huv hn
    rcases crossing F S huv with h | ⟨f, hf⟩
    · exact absurd h hn
    · have := leaving_sub F S u hf
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hc)] at this
      simp at this
  | succ N ih =>
    intro F hc hF hSF u v huv hn
    rcases crossing F S huv with h | ⟨f, hf⟩
    · exact absurd h hn
    by_cases hcf : MSTUB.Conn ends (F.erase f) u v
    swap
    · exact ⟨f, hf, hcf⟩
    have hfF : f ∈ F := leaving_sub F S u hf
    have hfS : f ∉ S := not_mem_of_leaving hf
    have hSF' : S ⊆ F.erase f := fun x hx => Finset.mem_erase.mpr
      ⟨fun hxf => hfS (hxf ▸ hx), hSF hx⟩
    have hc' : (F.erase f).card ≤ N := by
      rw [Finset.card_erase_of_mem hfF]; omega
    obtain ⟨f', hf'L, hf'n⟩ := ih (F.erase f) hc' (forest_subset hF (Finset.erase_subset _ _))
      hSF' u v hcf hn
    refine ⟨f', leaving_mono (Finset.erase_subset _ _) u hf'L, ?_⟩
    have hf'F' : f' ∈ F.erase f := leaving_sub _ S u hf'L
    have hff' : f' ≠ f := (Finset.mem_erase.mp hf'F').1
    intro hcon
    set R := (F.erase f).erase f' with hR
    have hEq : F.erase f' = insert f R := by
      rw [hR, Finset.erase_right_comm, Finset.insert_erase (Finset.mem_erase.mpr ⟨hff'.symm, hfF⟩)]
    have hEq' : F.erase f = insert f' R := by
      rw [hR, Finset.insert_erase hf'F']
    rw [hEq] at hcon
    rw [hEq'] at hcf
    rcases conn_insert' hcon with h1 | h1
    · exact hf'n h1
    rcases conn_insert' hcf with h2 | h2
    · exact hf'n h2
    have := sides_join h1 h2
    rw [← hEq'] at this
    exact (hF f hfF).2 this

theorem cut {F S : Finset (Fin m)} (hF : MSTUB.IsForest ends F) (hSF : S ⊆ F) {u v : Fin n}
    (huv : MSTUB.Conn ends F u v) (hn : ¬ MSTUB.Conn ends S u v) :
    ∃ f ∈ MSTUB.leaving ends F S u, ¬ MSTUB.Conn ends (F.erase f) u v :=
  cut_aux S F.card F le_rfl hF hSF u v huv hn

/-- A second path edge: if the edge `e` of the forest `F` lies on the `y`–`y'` path, `p` is
the end of `e` on `y`'s side and `y` is not in the `S`-component of `p`, then another edge of
the `y`–`y'` path leaves that component. -/
theorem second_edge {F S : Finset (Fin m)} (hF : MSTUB.IsForest ends F) {e : Fin m}
    (heF : e ∈ F) (hSe : S ⊆ F.erase e) {p q y y' : Fin n}
    (hpq : (ends e).1 = p ∧ (ends e).2 = q ∨ (ends e).1 = q ∧ (ends e).2 = p)
    (hpy : MSTUB.Conn ends (F.erase e) p y) (hnS : ¬ MSTUB.Conn ends S p y)
    (hyy : ¬ MSTUB.Conn ends (F.erase e) y y') :
    ∃ f ∈ MSTUB.leaving ends F S p, f ≠ e ∧ ¬ MSTUB.Conn ends (F.erase f) y y' := by
  obtain ⟨f, hfL, hfn⟩ := cut (forest_subset hF (Finset.erase_subset e F)) hSe hpy hnS
  have hfF' : f ∈ F.erase e := leaving_sub _ S p hfL
  have hfe : f ≠ e := (Finset.mem_erase.mp hfF').1
  refine ⟨f, leaving_mono (Finset.erase_subset _ _) p hfL, hfe, ?_⟩
  intro hcon
  set R := (F.erase e).erase f with hR
  have hEq : F.erase f = insert e R := by
    rw [hR, Finset.erase_right_comm, Finset.insert_erase (Finset.mem_erase.mpr ⟨hfe.symm, heF⟩)]
  rw [hEq] at hcon
  have hRF : R ⊆ F.erase e := Finset.erase_subset _ _
  have hpq' : ¬ MSTUB.Conn ends (F.erase e) p q := by
    intro h
    apply (hF e heF).2
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact h
    · rw [h1, h2]; exact conn_symm h
  -- `y` is `R`-connected to an end of `e`
  have hyend : MSTUB.Conn ends R y (ends e).1 ∨ MSTUB.Conn ends R y (ends e).2 := by
    rcases conn_insert' hcon with h | h | h
    · exact absurd (conn_mono hRF h) hyy
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hyp_or_q : MSTUB.Conn ends R y p ∨ MSTUB.Conn ends R y q := by
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hyend
    · exact hyend
    · exact hyend.symm
  rcases hyp_or_q with h | h
  · exact hfn (conn_symm h)
  · exact hpq' (conn_trans hpy (conn_mono hRF h))

end MSTUB.PMaxAux

open MSTUB.PMaxAux in
theorem CGSol.S_MSTUB_bseq_pathmax.solution {n m : ℕ} (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ)
    (F : Finset (Fin m)) (hF : MSTUB.IsForest ends F) (hw : Function.Injective w)
    (u v : Fin n) (k : ℕ) (hk : MSTUB.Conn ends (MSTUB.bseq ends w F k) u v)
    (hlt : ∀ j < k, ¬ MSTUB.Conn ends (MSTUB.bseq ends w F j) u v) (e0 e : Fin m) :
    (MSTUB.OnPath ends F u v e ∧ ∀ f, MSTUB.OnPath ends F u v f → w f ≤ w e) ↔
      ((∃ j < k, e = (MSTUB.bsel ends w F j u).getD e0 ∨ e = (MSTUB.bsel ends w F j v).getD e0) ∧
        ∀ j < k, w ((MSTUB.bsel ends w F j u).getD e0) ≤ w e ∧
          w ((MSTUB.bsel ends w F j v).getD e0) ≤ w e) := by
  have hFk : MSTUB.Conn ends F u v := conn_mono (bseq_sub w F k) hk
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have huv : u = v := conn_empty (ends := ends) hk
    subst huv
    constructor
    · rintro ⟨⟨_, _, h⟩, _⟩
      exact absurd Relation.ReflTransGen.refl h
    · rintro ⟨⟨j, hj, _⟩, _⟩
      omega
  -- every label is bounded by an edge of the path
  have hlab : ∀ j < k, ∀ x x' : Fin n, (x = u ∧ x' = v ∨ x = v ∧ x' = u) →
      ∃ a f, MSTUB.bsel ends w F j x = some a ∧ MSTUB.OnPath ends F u v f ∧ w a ≤ w f := by
    intro j hj x x' hxx
    have hS : ¬ MSTUB.Conn ends (MSTUB.bseq ends w F j) x x' := by
      rcases hxx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hlt j hj
      · exact fun h => hlt j hj (conn_symm h)
    have hFx : MSTUB.Conn ends F x x' := by
      rcases hxx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hFk
      · exact conn_symm hFk
    obtain ⟨f, hfL, hfn⟩ := cut hF (bseq_sub w F j) hFx hS
    obtain ⟨a, ha⟩ := lightest_some w _ ⟨f, hfL⟩
    refine ⟨a, f, ha, ⟨leaving_sub _ _ _ hfL, hFk, ?_⟩, lightest_min w ha f hfL⟩
    rcases hxx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hfn
    · exact fun h => hfn (conn_symm h)
  -- the path maximum
  set P := F.filter (fun f => MSTUB.OnPath ends F u v f) with hP
  have hPne : P.Nonempty := by
    obtain ⟨_, f, _, hf, _⟩ := hlab 0 hkpos u v (Or.inl ⟨rfl, rfl⟩)
    exact ⟨f, Finset.mem_filter.mpr ⟨hf.1, hf⟩⟩
  obtain ⟨M, hMP, hMmax⟩ := P.exists_max_image w hPne
  have hMon : MSTUB.OnPath ends F u v M := (Finset.mem_filter.mp hMP).2
  have hmax : ∀ f, MSTUB.OnPath ends F u v f → w f ≤ w M :=
    fun f hf => hMmax f (Finset.mem_filter.mpr ⟨hf.1, hf⟩)
  -- upper bounds on labels
  have hUB : ∀ j < k, w ((MSTUB.bsel ends w F j u).getD e0) ≤ w M ∧
      w ((MSTUB.bsel ends w F j v).getD e0) ≤ w M := by
    intro j hj
    obtain ⟨a, f, ha, hf, haf⟩ := hlab j hj u v (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨b, g, hb, hg, hbg⟩ := hlab j hj v u (Or.inr ⟨rfl, rfl⟩)
    rw [ha, hb]
    exact ⟨le_trans haf (hmax f hf), le_trans hbg (hmax g hg)⟩
  -- the maximum is a label
  have hMlab : ∃ j < k, MSTUB.bsel ends w F j u = some M ∨ MSTUB.bsel ends w F j v = some M := by
    have hMk : M ∈ MSTUB.bseq ends w F k := by
      by_contra hn
      apply hMon.2.2
      refine conn_mono ?_ hk
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun h => hn (h ▸ hx), bseq_sub w F k hx⟩
    have hex : ∃ j, M ∈ MSTUB.bseq ends w F j := ⟨k, hMk⟩
    set j0 := Nat.find hex with hj0
    have hj0mem : M ∈ MSTUB.bseq ends w F j0 := Nat.find_spec hex
    have hj0k : j0 ≤ k := Nat.find_min' hex hMk
    have hj0pos : j0 ≠ 0 := by
      intro h
      rw [h] at hj0mem
      simp [MSTUB.bseq] at hj0mem
    obtain ⟨j, hjj⟩ : ∃ j, j0 = j + 1 := ⟨j0 - 1, by omega⟩
    have hjk : j < k := by omega
    have hnotj : M ∉ MSTUB.bseq ends w F j := Nat.find_min hex (by omega)
    rw [hjj, bseq_succ] at hj0mem
    rcases Finset.mem_union.mp hj0mem with h | h
    · exact absurd h hnotj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    obtain ⟨z, hz⟩ := h
    set S := MSTUB.bseq ends w F j with hSdef
    have hML := lightest_mem w hz
    have hMmin := lightest_min w hz
    have hSe : S ⊆ F.erase M := fun x hx => Finset.mem_erase.mpr
      ⟨fun h => hnotj (h ▸ hx), bseq_sub w F j hx⟩
    -- the end `p` of `M` in `z`'s component and the other end `q`
    obtain ⟨p, q, hpq, hzp⟩ : ∃ p q : Fin n,
        ((ends M).1 = p ∧ (ends M).2 = q ∨ (ends M).1 = q ∧ (ends M).2 = p) ∧
        MSTUB.Conn ends S z p := by
      simp only [MSTUB.leaving, Finset.mem_filter] at hML
      rcases hML.2.2 with h | h
      · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, h⟩
      · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, h⟩
    -- `z`'s component contains `u` or `v`
    have hzuv : MSTUB.Conn ends S z u ∨ MSTUB.Conn ends S z v := by
      by_contra hcon
      rw [not_or] at hcon
      obtain ⟨hzu, hzv⟩ := hcon
      have hMF : M ∈ F := hMon.1
      have hsides : Sides ends (F.erase M) M u v := by
        have hins : insert M (F.erase M) = F := Finset.insert_erase hMF
        have h := hFk
        rw [← hins] at h
        rcases conn_insert' h with h | h
        · exact absurd h hMon.2.2
        · exact h
      -- find `y ∈ {u, v}` on `p`'s side
      obtain ⟨y, y', hyy, hpy⟩ : ∃ y y' : Fin n, (y = u ∧ y' = v ∨ y = v ∧ y' = u) ∧
          MSTUB.Conn ends (F.erase M) p y := by
        rcases hsides with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hpq with ⟨hp, hq⟩ | ⟨hq, hp⟩
        · exact ⟨u, v, Or.inl ⟨rfl, rfl⟩, by rw [← hp]; exact conn_symm h1⟩
        · exact ⟨v, u, Or.inr ⟨rfl, rfl⟩, by rw [← hp]; exact h2⟩
        · exact ⟨v, u, Or.inr ⟨rfl, rfl⟩, by rw [← hp]; exact h2⟩
        · exact ⟨u, v, Or.inl ⟨rfl, rfl⟩, by rw [← hp]; exact conn_symm h1⟩
      have hnS : ¬ MSTUB.Conn ends S p y := by
        intro h
        rcases hyy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hzu (conn_trans hzp h)
        · exact hzv (conn_trans hzp h)
      have hyy' : ¬ MSTUB.Conn ends (F.erase M) y y' := by
        rcases hyy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hMon.2.2
        · exact fun h => hMon.2.2 (conn_symm h)
      obtain ⟨f, hfL, hfM, hfn⟩ := second_edge hF hMF hSe hpq hpy hnS hyy'
      have hfon : MSTUB.OnPath ends F u v f := by
        refine ⟨leaving_sub _ _ _ hfL, hFk, ?_⟩
        rcases hyy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hfn
        · exact fun h => hfn (conn_symm h)
      rw [← leaving_congr F S z p hzp] at hfL
      have h1 := hMmin f hfL
      have h2 := hmax f hfon
      exact hfM (hw (le_antisymm h2 h1))
    refine ⟨j, hjk, ?_⟩
    rcases hzuv with h | h
    · left
      show MSTUB.lightest w (MSTUB.leaving ends F S u) = some M
      rw [← leaving_congr F S z u h]; exact hz
    · right
      show MSTUB.lightest w (MSTUB.leaving ends F S v) = some M
      rw [← leaving_congr F S z v h]; exact hz
  -- assemble
  constructor
  · rintro ⟨he, hemax⟩
    have hWe : w e = w M := le_antisymm (hmax e he) (hemax M hMon)
    have heM : e = M := hw hWe
    subst heM
    refine ⟨?_, hUB⟩
    obtain ⟨j, hj, h | h⟩ := hMlab
    · exact ⟨j, hj, Or.inl (by rw [h]; rfl)⟩
    · exact ⟨j, hj, Or.inr (by rw [h]; rfl)⟩
  · rintro ⟨⟨j, hj, hej⟩, hall⟩
    have h1 : w e ≤ w M := by
      rcases hej with h | h <;> rw [h]
      · exact (hUB j hj).1
      · exact (hUB j hj).2
    have h2 : w M ≤ w e := by
      obtain ⟨j', hj', h | h⟩ := hMlab
      · have := (hall j' hj').1
        rw [h] at this; exact this
      · have := (hall j' hj').2
        rw [h] at this; exact this
    have heM : e = M := hw (le_antisymm h1 h2)
    subst heM
    exact ⟨hMon, hmax⟩
