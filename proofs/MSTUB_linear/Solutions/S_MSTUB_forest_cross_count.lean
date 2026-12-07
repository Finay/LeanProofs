import Definitions.Def_MSTUB_Defs

open Classical

namespace MSTUB.FccAux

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

variable (ends) in
/-- A representative of the `S`-component of `u`. -/
noncomputable def rep (S : Finset (Fin m)) (u : Fin n) : Fin n :=
  @Classical.epsilon (Fin n) ⟨u⟩ (fun x => MSTUB.Conn ends S u x)

theorem rep_conn (S : Finset (Fin m)) (u : Fin n) : MSTUB.Conn ends S u (rep ends S u) :=
  @Classical.epsilon_spec (Fin n) (fun x => MSTUB.Conn ends S u x) ⟨u, Relation.ReflTransGen.refl⟩

theorem rep_eq_iff (S : Finset (Fin m)) (u v : Fin n) :
    rep ends S u = rep ends S v ↔ MSTUB.Conn ends S u v := by
  constructor
  · intro h
    have h1 := rep_conn (ends := ends) S u
    have h2 := rep_conn (ends := ends) S v
    rw [h] at h1
    exact conn_trans h1 (conn_symm h2)
  · intro h
    have hp : (fun x => MSTUB.Conn ends S u x) = (fun x => MSTUB.Conn ends S v x) := by
      funext x
      exact propext ⟨fun hx => conn_trans (conn_symm h) hx, fun hx => conn_trans h hx⟩
    unfold rep
    rw [hp]

theorem rep_idem (S : Finset (Fin m)) (u : Fin n) : rep ends S (rep ends S u) = rep ends S u :=
  (rep_eq_iff S _ _).mpr (conn_symm (rep_conn S u))

variable (ends) in
/-- Number of components of `R`. -/
noncomputable def cnt (R : Finset (Fin m)) : ℕ := (Finset.univ.image (rep ends R)).card

/-- Adding an edge between two components merges exactly two classes. -/
theorem cnt_insert (R : Finset (Fin m)) (e : Fin m)
    (hab : ¬ MSTUB.Conn ends R (ends e).1 (ends e).2) :
    cnt ends (insert e R) + 1 = cnt ends R := by
  set a := (ends e).1
  set b := (ends e).2
  set I := Finset.univ.image (rep ends R) with hI
  set J := I.erase (rep ends R b) with hJ
  set r' := rep ends (insert e R) with hr'
  have hsub : R ⊆ insert e R := Finset.subset_insert _ _
  have hcomp : ∀ u, r' (rep ends R u) = r' u := fun u =>
    (rep_eq_iff _ _ _).mpr (conn_symm (conn_mono hsub (rep_conn R u)))
  have hab' : r' a = r' b := (rep_eq_iff _ _ _).mpr (conn_edge (Finset.mem_insert_self _ _))
  have hra : rep ends R a ≠ rep ends R b := fun h => hab ((rep_eq_iff _ _ _).mp h)
  have hbI : rep ends R b ∈ I := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have himg : Finset.univ.image r' = J.image r' := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hJ, hI, Finset.mem_erase]
    constructor
    · rintro ⟨u, rfl⟩
      by_cases hu : rep ends R u = rep ends R b
      · refine ⟨rep ends R a, ⟨hra, a, rfl⟩, ?_⟩
        rw [hcomp, hab', ← hcomp b, ← hu, hcomp]
      · exact ⟨rep ends R u, ⟨hu, u, rfl⟩, hcomp u⟩
    · rintro ⟨x, ⟨_, u, rfl⟩, rfl⟩
      exact ⟨u, (hcomp u).symm⟩
  have hinj : Set.InjOn r' J := by
    intro x hx y hy hxy
    obtain ⟨hxb, hxI⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hx)
    obtain ⟨hyb, hyI⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hy)
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hxI
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hyI
    have hc := (rep_eq_iff _ _ _).mp hxy
    rcases conn_insert hc with h | ⟨_, h⟩ | ⟨h, _⟩
    · rw [← rep_idem R u, ← rep_idem R v]
      exact (rep_eq_iff _ _ _).mpr h
    · exfalso; apply hyb
      rw [← rep_idem R v]
      exact (rep_eq_iff _ _ _).mpr (conn_symm h)
    · exfalso; apply hxb
      rw [← rep_idem R u]
      exact (rep_eq_iff _ _ _).mpr h
  unfold cnt
  rw [himg, Finset.card_image_of_injOn hinj, hJ, Finset.card_erase_of_mem hbI]
  have : 0 < I.card := Finset.card_pos.mpr ⟨_, hbI⟩
  rw [← hI]
  omega

/-- Adding the edges of `T ⊆ F \ S` one by one. -/
theorem cnt_union (F S : Finset (Fin m)) (hF : MSTUB.IsForest ends F) (hS : S ⊆ F)
    (T : Finset (Fin m)) (hT : T ⊆ F \ S) :
    cnt ends (S ∪ T) + T.card = cnt ends S := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert e T heT ih =>
    have hT' : T ⊆ F \ S := (Finset.subset_insert _ _).trans hT
    have heFS := hT (Finset.mem_insert_self e T)
    rw [Finset.mem_sdiff] at heFS
    have hsubF : S ∪ T ⊆ F.erase e := by
      intro x hx
      rw [Finset.mem_erase]
      rcases Finset.mem_union.mp hx with hx | hx
      · exact ⟨fun h => heFS.2 (h ▸ hx), hS hx⟩
      · exact ⟨fun h => heT (h ▸ hx), (Finset.mem_sdiff.mp (hT' hx)).1⟩
    have hne : ¬ MSTUB.Conn ends (S ∪ T) (ends e).1 (ends e).2 := fun h =>
      (hF e heFS.1).2 (conn_mono hsubF h)
    have h1 := cnt_insert (S ∪ T) e hne
    have h2 := ih hT'
    rw [Finset.union_insert, Finset.card_insert_of_notMem heT]
    omega

/-- If `f2` identifies no more than `f1` does on `s`, `f1` has at most as many values. -/
theorem card_image_le_of {α β γ : Type} [DecidableEq β] [DecidableEq γ] (s : Finset α)
    (f1 : α → β) (f2 : α → γ) (h : ∀ u ∈ s, ∀ v ∈ s, f2 u = f2 v → f1 u = f1 v) :
    (s.image f1).card ≤ (s.image f2).card := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨u0, hu0⟩
  · simp
  let φ : γ → β := fun y => if hy : ∃ u ∈ s, f2 u = y then f1 hy.choose else f1 u0
  have hφ : s.image f1 = (s.image f2).image φ := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨f2 u, ⟨u, hu, rfl⟩, ?_⟩
      have hy : ∃ v ∈ s, f2 v = f2 u := ⟨u, hu, rfl⟩
      simp only [φ, dif_pos hy]
      exact h _ hy.choose_spec.1 u hu hy.choose_spec.2
    · rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩
      have hy : ∃ v ∈ s, f2 v = f2 u := ⟨u, hu, rfl⟩
      refine ⟨u, hu, ?_⟩
      simp only [φ, dif_pos hy]
      exact (h _ hy.choose_spec.1 u hu hy.choose_spec.2).symm
  rw [hφ]
  exact Finset.card_image_le

end MSTUB.FccAux

open MSTUB.FccAux in
theorem CGSol.S_MSTUB_forest_cross_count.solution {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (F S : Finset (Fin m)) (g : Fin n → ℕ) (hF : MSTUB.IsForest ends F) (hS : S ⊆ F)
    (hg : ∀ u v : Fin n, g u = g v ↔ MSTUB.Conn ends S u v) :
    (F.filter (fun e => ¬ MSTUB.Conn ends S (ends e).1 (ends e).2)).card ≤
      ((Finset.univ.filter (fun u : Fin n => ∃ v : Fin n,
        ¬ MSTUB.Conn ends S u v ∧ MSTUB.Conn ends F u v)).image g).card := by
  set act := Finset.univ.filter (fun u : Fin n => ∃ v : Fin n,
        ¬ MSTUB.Conn ends S u v ∧ MSTUB.Conn ends F u v) with hact
  set ina := Finset.univ.filter (fun u : Fin n => ¬ ∃ v : Fin n,
        ¬ MSTUB.Conn ends S u v ∧ MSTUB.Conn ends F u v) with hina
  -- cross edges are the edges of `F \ S`
  have hcross : F.filter (fun e => ¬ MSTUB.Conn ends S (ends e).1 (ends e).2) ⊆ F \ S := by
    intro e he
    rw [Finset.mem_filter] at he
    rw [Finset.mem_sdiff]
    exact ⟨he.1, fun h => he.2 (conn_edge h)⟩
  have hFS := cnt_union F S hF hS (F \ S) le_rfl
  rw [Finset.union_sdiff_of_subset hS] at hFS
  -- components of `S`: active plus inactive
  have hsplit : cnt ends S ≤ (act.image (rep ends S)).card + (ina.image (rep ends S)).card := by
    unfold cnt
    have : (Finset.univ : Finset (Fin n)) = act ∪ ina := by
      rw [hact, hina, Finset.filter_union_filter_not_eq]
    rw [this, Finset.image_union]
    exact Finset.card_union_le _ _
  have hact_le : (act.image (rep ends S)).card ≤ (act.image g).card :=
    card_image_le_of act _ _ (fun u _ v _ h => (rep_eq_iff S u v).mpr ((hg u v).mp h))
  have hina_le : (ina.image (rep ends S)).card ≤ cnt ends F := by
    refine le_trans (card_image_le_of ina _ (rep ends F) ?_) ?_
    · intro u hu v _ h
      have huv : MSTUB.Conn ends F u v := (rep_eq_iff F u v).mp h
      simp only [hina, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and,
        not_not] at hu
      exact (rep_eq_iff S u v).mpr (by_contra fun hc => hc (hu v hc huv |>.elim))
    · unfold cnt
      exact Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))
  have := Finset.card_le_card hcross
  omega
