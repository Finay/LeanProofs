import Definitions.Def_MSTUB_Defs
import Definitions.Def_MSTUB_Contract
import Definitions.Def_MSTUB_OTreeMonad

open Classical

namespace MSTUB.PhaseAux

variable {n m : ℕ} (ends : Fin m → Fin n × Fin n)

theorem adj_symm {S : Finset (Fin m)} {u v : Fin n} (h : MSTUB.Adj ends S u v) :
    MSTUB.Adj ends S v u := by
  obtain ⟨e, he, h1 | h1⟩ := h
  · exact ⟨e, he, Or.inr h1⟩
  · exact ⟨e, he, Or.inl h1⟩

theorem conn_symm {S : Finset (Fin m)} {u v : Fin n} (h : MSTUB.Conn ends S u v) :
    MSTUB.Conn ends S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih => exact Relation.ReflTransGen.head (adj_symm ends hxy) ih

theorem conn_mono {A B : Finset (Fin m)} (hAB : A ⊆ B) {u v : Fin n}
    (h : MSTUB.Conn ends A u v) : MSTUB.Conn ends B u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih =>
    obtain ⟨e, he, h⟩ := hxy
    exact ih.tail ⟨e, hAB he, h⟩

theorem conn_edge {S : Finset (Fin m)} {e : Fin m} (he : e ∈ S) :
    MSTUB.Conn ends S (ends e).1 (ends e).2 :=
  Relation.ReflTransGen.single ⟨e, he, Or.inl rfl⟩

/-- If every `A`-edge has its endpoints `B`-connected, `A`-connectivity implies `B`-connectivity. -/
theorem conn_of_edges {A B : Finset (Fin m)} (hAB : ∀ g ∈ A, MSTUB.Conn ends B (ends g).1 (ends g).2)
    {u v : Fin n} (h : MSTUB.Conn ends A u v) : MSTUB.Conn ends B u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih =>
    obtain ⟨g, hg, h1 | h1⟩ := hxy
    · have := hAB g hg
      rw [h1] at this
      exact ih.trans this
    · have := hAB g hg
      rw [h1] at this
      exact ih.trans (conn_symm ends this)

/-- Connectivity after inserting one edge `f`. -/
theorem conn_insert {B : Finset (Fin m)} {f : Fin m} {u v : Fin n}
    (h : MSTUB.Conn ends (insert f B) u v) :
    MSTUB.Conn ends B u v ∨
      ((MSTUB.Conn ends B u (ends f).1 ∨ MSTUB.Conn ends B u (ends f).2) ∧
        (MSTUB.Conn ends B (ends f).1 v ∨ MSTUB.Conn ends B (ends f).2 v)) := by
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail x y _ hxy ih =>
    obtain ⟨g, hg, hxy'⟩ := hxy
    rcases Finset.mem_insert.1 hg with hf | hB
    · rw [hf] at hxy'
      have key : (x = (ends f).1 ∧ y = (ends f).2) ∨ (x = (ends f).2 ∧ y = (ends f).1) := by
        rcases hxy' with h1 | h1
        · left; simp [h1]
        · right; simp [h1]
      have hy : MSTUB.Conn ends B (ends f).1 y ∨ MSTUB.Conn ends B (ends f).2 y := by
        rcases key with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr Relation.ReflTransGen.refl
        · exact Or.inl Relation.ReflTransGen.refl
      right
      refine ⟨?_, hy⟩
      rcases ih with hx | ⟨hu, _⟩
      · rcases key with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl hx
        · exact Or.inr hx
      · exact hu
    · have hadj : MSTUB.Adj ends B x y := ⟨g, hB, hxy'⟩
      rcases ih with hx | ⟨hu, hx⟩
      · exact Or.inl (hx.tail hadj)
      · exact Or.inr ⟨hu, hx.imp (fun h => h.tail hadj) (fun h => h.tail hadj)⟩

/-- A connection from a `P`-vertex to a non-`P`-vertex uses an edge crossing the cut. -/
theorem conn_cross {A : Finset (Fin m)} {P : Fin n → Prop} {u v : Fin n}
    (h : MSTUB.Conn ends A u v) (hu : P u) (hv : ¬ P v) :
    ∃ g ∈ A, (P (ends g).1 ∧ ¬ P (ends g).2) ∨ (P (ends g).2 ∧ ¬ P (ends g).1) := by
  induction h with
  | refl => exact absurd hu hv
  | @tail x y _ hxy ih =>
    by_cases hx : P x
    · obtain ⟨g, hg, h1 | h1⟩ := hxy
      · exact ⟨g, hg, Or.inl (by rw [h1]; exact ⟨hx, hv⟩)⟩
      · exact ⟨g, hg, Or.inr (by rw [h1]; exact ⟨hx, hv⟩)⟩
    · exact ih hx

/-- Exchange: replacing a forest edge `f` by an edge `e` that reconnects the endpoints of `f`
gives again a spanning forest. -/
theorem exchange {S : Finset (Fin m)} (hS : MSTUB.IsSpanningForest ends S) {f e : Fin m}
    (hf : f ∈ S) (hc : MSTUB.Conn ends (insert e (S.erase f)) (ends f).1 (ends f).2) :
    MSTUB.IsSpanningForest ends (insert e (S.erase f)) ∧ e ∉ S.erase f := by
  have hfor := hS.1
  -- the endpoints of `e` are not connected in `S - f`
  have he' : ¬ MSTUB.Conn ends (S.erase f) (ends e).1 (ends e).2 := by
    intro hee
    apply (hfor f hf).2
    rcases conn_insert ends hc with h0 | ⟨h1 | h1, h2 | h2⟩
    · exact h0
    · exact h1.trans h2
    · exact (h1.trans hee).trans h2
    · exact (h1.trans (conn_symm ends hee)).trans h2
    · exact h1.trans h2
  have hnot : e ∉ S.erase f := fun hm => he' (conn_edge ends hm)
  refine ⟨⟨?_, ?_⟩, hnot⟩
  · intro h hh
    rcases Finset.mem_insert.1 hh with rfl | hh'
    · refine ⟨fun heq => he' (by rw [heq]; exact Relation.ReflTransGen.refl), ?_⟩
      rw [Finset.erase_insert hnot]
      exact he'
    · have hhS : h ∈ S := Finset.mem_of_mem_erase hh'
      have hhe : h ≠ e := fun heq => hnot (heq ▸ hh')
      refine ⟨(hfor h hhS).1, ?_⟩
      intro hcon
      rw [Finset.erase_insert_of_ne (Ne.symm hhe)] at hcon
      have hsub1 : (S.erase f).erase h ⊆ S.erase h := fun x hx =>
        Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hx).1,
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)⟩
      have hsub2 : (S.erase f).erase h ⊆ S.erase f := Finset.erase_subset h _
      have hhf : MSTUB.Conn ends (S.erase f) (ends h).1 (ends h).2 := conn_edge ends hh'
      rcases conn_insert ends hcon with h0 | ⟨h1 | h1, h2 | h2⟩
      · exact (hfor h hhS).2 (conn_mono ends hsub1 h0)
      · exact (hfor h hhS).2 (conn_mono ends hsub1 (h1.trans h2))
      · apply he'
        exact ((conn_symm ends (conn_mono ends hsub2 h1)).trans hhf).trans
          (conn_symm ends (conn_mono ends hsub2 h2))
      · apply he'
        exact ((conn_mono ends hsub2 h2).trans (conn_symm ends hhf)).trans
          (conn_mono ends hsub2 h1)
      · exact (hfor h hhS).2 (conn_mono ends hsub1 (h1.trans h2))
  · intro g
    refine conn_of_edges ends (A := S) ?_ (hS.2 g)
    intro g' hg'
    by_cases hgf : g' = f
    · rw [hgf]; exact hc
    · exact conn_edge ends (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hgf, hg'⟩))

theorem mem_msf_not_conn {w : Fin m → ℝ} {S : Finset (Fin m)} (hS : MSTUB.IsMSF ends w S)
    {e : Fin m} (he : e ∈ S) :
    ¬ MSTUB.Conn ends (Finset.univ.filter (fun f => w f < w e)) (ends e).1 (ends e).2 := by
  intro hL
  let P : Fin n → Prop := fun x => MSTUB.Conn ends (S.erase e) (ends e).1 x
  obtain ⟨g, hg, hcr⟩ := conn_cross ends (P := P) hL Relation.ReflTransGen.refl (hS.1.1 e he).2
  have hwg : w g < w e := (Finset.mem_filter.1 hg).2
  have hgS : MSTUB.Conn ends S (ends g).1 (ends g).2 := hS.1.2 g
  have hSe : insert e (S.erase e) = S := Finset.insert_erase he
  have key : ∀ a b : Fin n, P a → ¬ P b →
      MSTUB.Conn ends (insert g (S.erase e)) a b → MSTUB.Conn ends S a b →
      MSTUB.Conn ends (insert g (S.erase e)) (ends e).1 (ends e).2 := by
    intro a b ha hb hab hSab
    have hSb : MSTUB.Conn ends S (ends e).1 b :=
      (conn_mono ends (Finset.erase_subset e S) ha).trans hSab
    rw [← hSe] at hSb
    have hb2 : MSTUB.Conn ends (S.erase e) (ends e).2 b := by
      rcases conn_insert ends hSb with h0 | ⟨_, h2 | h2⟩
      · exact absurd h0 hb
      · exact absurd h2 hb
      · exact h2
    have hsub : S.erase e ⊆ insert g (S.erase e) := Finset.subset_insert g _
    exact ((conn_mono ends hsub ha).trans hab).trans (conn_symm ends (conn_mono ends hsub hb2))
  have hgg : MSTUB.Conn ends (insert g (S.erase e)) (ends g).1 (ends g).2 :=
    conn_edge ends (Finset.mem_insert_self g _)
  have hc : MSTUB.Conn ends (insert g (S.erase e)) (ends e).1 (ends e).2 := by
    rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact key _ _ h1 h2 hgg hgS
    · exact key _ _ h1 h2 (conn_symm ends hgg) (conn_symm ends hgS)
  obtain ⟨hsf, hgn⟩ := exchange ends hS.1 he hc
  have hle := hS.2 _ hsf
  rw [Finset.sum_insert hgn] at hle
  have := Finset.add_sum_erase S w he
  linarith

theorem not_mem_msf_conn {w : Fin m → ℝ} (hw : Function.Injective w) {S : Finset (Fin m)}
    (hS : MSTUB.IsMSF ends w S) {e : Fin m} (he : e ∉ S) :
    MSTUB.Conn ends (Finset.univ.filter (fun f => w f < w e)) (ends e).1 (ends e).2 := by
  by_contra hL
  have hconn := hS.1.2 e
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image
    (S.powerset.filter (fun A => MSTUB.Conn ends A (ends e).1 (ends e).2)) Finset.card
    ⟨S, by rw [Finset.mem_filter, Finset.mem_powerset]; exact ⟨subset_refl _, hconn⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  have hex : ∃ f ∈ A, ¬ w f < w e := by
    by_contra hall
    push Not at hall
    exact hL (conn_mono ends (fun f hf => by simp [hall f hf]) hA.2)
  obtain ⟨f, hfA, hfw⟩ := hex
  have hfS : f ∈ S := hA.1 hfA
  have hfe : f ≠ e := fun h => he (h ▸ hfS)
  have hwf : w e < w f := lt_of_le_of_ne (not_lt.1 hfw) (fun h => hfe (hw h).symm)
  have hnot : ¬ MSTUB.Conn ends (A.erase f) (ends e).1 (ends e).2 := by
    intro hc
    have h1 := hmin (A.erase f) (by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨(Finset.erase_subset f A).trans hA.1, hc⟩)
    have h2 := Finset.card_erase_lt_of_mem hfA
    omega
  have hdec := conn_insert ends (B := A.erase f) (f := f) (u := (ends e).1) (v := (ends e).2)
    (by rw [Finset.insert_erase hfA]; exact hA.2)
  have hsub : A.erase f ⊆ insert e (S.erase f) := fun x hx =>
    Finset.mem_insert_of_mem (Finset.erase_subset_erase f hA.1 hx)
  have hee : MSTUB.Conn ends (insert e (S.erase f)) (ends e).1 (ends e).2 :=
    conn_edge ends (Finset.mem_insert_self e _)
  have hc : MSTUB.Conn ends (insert e (S.erase f)) (ends f).1 (ends f).2 := by
    rcases hdec with h0 | ⟨h1 | h1, h2 | h2⟩
    · exact absurd h0 hnot
    · exact absurd (h1.trans h2) hnot
    · exact ((conn_symm ends (conn_mono ends hsub h1)).trans hee).trans
        (conn_symm ends (conn_mono ends hsub h2))
    · exact ((conn_mono ends hsub h2).trans (conn_symm ends hee)).trans (conn_mono ends hsub h1)
    · exact absurd (h1.trans h2) hnot
  obtain ⟨hsf, hen⟩ := exchange ends hS.1 hfS hc
  have hle := hS.2 _ hsf
  rw [Finset.sum_insert hen] at hle
  have := Finset.add_sum_erase S w hfS
  linarith

/-! ### Components, leaving edges and the cut property -/

/-- The `S`-component of `v`. -/
noncomputable def cls (S : Finset (Fin m)) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (MSTUB.Conn ends S v)

/-- Endpoints of the cross edges of `S`. -/
noncomputable def act (S : Finset (Fin m)) : Finset (Fin n) :=
  (MSTUB.crossEdges ends S).biUnion (fun e => {(ends e).1, (ends e).2})

theorem activeCount_eq (S : Finset (Fin m)) :
    MSTUB.activeCount ends S = ((act ends S).image (cls ends S)).card := rfl

/-- Edges with exactly one endpoint in `X`. -/
noncomputable def leave (X : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun e => ((ends e).1 ∈ X ∧ (ends e).2 ∉ X) ∨ ((ends e).2 ∈ X ∧ (ends e).1 ∉ X))

theorem mem_cls {S : Finset (Fin m)} {v x : Fin n} : x ∈ cls ends S v ↔ MSTUB.Conn ends S v x := by
  simp [cls]

theorem cls_eq {S : Finset (Fin m)} {u v : Fin n} (h : MSTUB.Conn ends S u v) :
    cls ends S u = cls ends S v := by
  ext x
  simp only [mem_cls]
  exact ⟨fun hx => (conn_symm ends h).trans hx, fun hx => h.trans hx⟩

/-- Cut property: the lightest edge leaving a vertex set lies in every MSF (distinct weights). -/
theorem cut_mem {w : Fin m → ℝ} (hw : Function.Injective w) {M : Finset (Fin m)}
    (hM : MSTUB.IsMSF ends w M) {X : Finset (Fin n)} {f : Fin m} (hf : f ∈ leave ends X)
    (hmin : ∀ g ∈ leave ends X, w f ≤ w g) : f ∈ M := by
  by_contra hfM
  have hc := not_mem_msf_conn ends hw hM hfM
  have key : ∀ u v, MSTUB.Conn ends (Finset.univ.filter (fun g => w g < w f)) u v →
      u ∈ X → v ∉ X → False := by
    intro u v h hu hv
    obtain ⟨g, hg, hcr⟩ := conn_cross ends (P := fun x => x ∈ X) h hu hv
    have hgl : g ∈ leave ends X := by
      simp only [leave, Finset.mem_filter, Finset.mem_univ, true_and]; exact hcr
    have h1 := hmin g hgl
    have h2 := (Finset.mem_filter.1 hg).2
    linarith
  simp only [leave, Finset.mem_filter, Finset.mem_univ, true_and] at hf
  rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key _ _ hc h1 h2
  · exact key _ _ (conn_symm ends hc) h1 h2

/-! ### Minimum by a linear scan -/

def minFrom (cur : Fin m) : List (Fin m) → MSTUB.DTree m (Fin m)
  | [] => .leaf cur
  | a :: l => .cmp a cur (minFrom a l) (minFrom cur l)

theorem minFrom_spec (w : Fin m → ℝ) : ∀ (l : List (Fin m)) (cur : Fin m),
    (minFrom cur l).eval w ∈ cur :: l ∧ (∀ x ∈ cur :: l, w ((minFrom cur l).eval w) ≤ w x) ∧
      (minFrom cur l).cost w = l.length := by
  intro l
  induction l with
  | nil => intro cur; simp [minFrom, MSTUB.DTree.eval, MSTUB.DTree.cost]
  | cons a l ih =>
    intro cur
    simp only [minFrom, MSTUB.DTree.eval, MSTUB.DTree.cost]
    by_cases hlt : w a < w cur
    · rw [if_pos hlt, if_pos hlt]
      obtain ⟨h1, h2, h3⟩ := ih a
      refine ⟨List.mem_cons_of_mem _ h1, ?_, by simp [h3]⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (h2 a List.mem_cons_self).trans hlt.le
      · exact h2 x hx
    · rw [if_neg hlt, if_neg hlt]
      obtain ⟨h1, h2, h3⟩ := ih cur
      refine ⟨?_, ?_, by simp [h3]⟩
      · rcases List.mem_cons.1 h1 with h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h2 x List.mem_cons_self
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (h2 cur List.mem_cons_self).trans (not_lt.1 hlt)
      · exact h2 x (List.mem_cons_of_mem _ hx)

/-- The lightest element of a list, as a singleton (`∅` for the empty list). -/
def minOf : List (Fin m) → MSTUB.DTree m (Finset (Fin m))
  | [] => .leaf ∅
  | a :: l => (minFrom a l).bind (fun x => .leaf {x})

theorem minOf_spec (w : Fin m → ℝ) (l : List (Fin m)) :
    (∀ f ∈ (minOf l).eval w, f ∈ l ∧ ∀ g ∈ l, w f ≤ w g) ∧
      (l ≠ [] → ((minOf l).eval w).Nonempty) ∧ (minOf l).cost w ≤ l.length := by
  cases l with
  | nil => simp [minOf, MSTUB.DTree.eval, MSTUB.DTree.cost]
  | cons a l =>
    obtain ⟨h1, h2, h3⟩ := minFrom_spec w l a
    simp only [minOf, MSTUB.DTree.eval_bind, MSTUB.DTree.eval_leaf, MSTUB.DTree.cost_bind,
      MSTUB.DTree.cost_leaf]
    refine ⟨?_, fun _ => Finset.singleton_nonempty _, by simp [h3]⟩
    intro f hf
    rw [Finset.mem_singleton] at hf
    subst hf
    exact ⟨h1, h2⟩

/-! ### One Borůvka phase -/

noncomputable def phaseT : List (Finset (Fin n)) → MSTUB.DTree m (Finset (Fin m))
  | [] => .leaf ∅
  | X :: Xs => (minOf (leave ends X).toList).bind
      (fun r => (phaseT Xs).bind (fun s => .leaf (r ∪ s)))

theorem phaseT_spec (w : Fin m → ℝ) : ∀ Xs : List (Finset (Fin n)),
    (∀ f ∈ (phaseT ends Xs).eval w, ∃ X ∈ Xs, f ∈ leave ends X ∧ ∀ g ∈ leave ends X, w f ≤ w g) ∧
    (∀ X ∈ Xs, (leave ends X).Nonempty → ∃ f ∈ (phaseT ends Xs).eval w, f ∈ leave ends X) ∧
    (phaseT ends Xs).cost w ≤ (Xs.map (fun X => (leave ends X).card)).sum := by
  intro Xs
  induction Xs with
  | nil => simp [phaseT, MSTUB.DTree.eval, MSTUB.DTree.cost]
  | cons X Xs ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    obtain ⟨m1, m2, m3⟩ := minOf_spec w (leave ends X).toList
    simp only [phaseT, MSTUB.DTree.eval_bind, MSTUB.DTree.eval_leaf, MSTUB.DTree.cost_bind,
      MSTUB.DTree.cost_leaf, List.map_cons, List.sum_cons]
    refine ⟨?_, ?_, ?_⟩
    · intro f hf
      rcases Finset.mem_union.1 hf with hf | hf
      · obtain ⟨hfl, hmin⟩ := m1 f hf
        refine ⟨X, List.mem_cons_self, Finset.mem_toList.1 hfl, fun g hg => hmin g ?_⟩
        exact Finset.mem_toList.2 hg
      · obtain ⟨Y, hY, h⟩ := i1 f hf
        exact ⟨Y, List.mem_cons_of_mem _ hY, h⟩
    · intro Y hY hne
      rcases List.mem_cons.1 hY with rfl | hY
      · have hl : (leave ends Y).toList ≠ [] := by
          intro h; rw [Finset.toList_eq_nil] at h; rw [h] at hne; simp at hne
        obtain ⟨f, hf⟩ := m2 hl
        exact ⟨f, Finset.mem_union_left _ hf, Finset.mem_toList.1 (m1 f hf).1⟩
      · obtain ⟨f, hf, hfl⟩ := i2 Y hY hne
        exact ⟨f, Finset.mem_union_right _ hf, hfl⟩
    · rw [Finset.length_toList] at m3
      omega

/-- The components of `S` (as a list). -/
noncomputable def comps (S : Finset (Fin m)) : List (Finset (Fin n)) :=
  (Finset.univ.image (cls ends S)).toList

/-- Every edge leaves at most two components. -/
theorem sum_leave_le (S : Finset (Fin m)) :
    ((comps ends S).map (fun X => (leave ends X).card)).sum ≤ 2 * m := by
  rw [comps, Finset.sum_map_toList]
  have h : ∀ X ∈ Finset.univ.image (cls ends S), (leave ends X).card =
      ∑ e : Fin m, if e ∈ leave ends X then 1 else 0 := by
    intro X _; rw [Finset.sum_boole]; simp
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  have hb : ∀ e : Fin m, (∑ X ∈ Finset.univ.image (cls ends S),
      if e ∈ leave ends X then 1 else 0) ≤ 2 := by
    intro e
    rw [← Finset.card_filter]
    calc ((Finset.univ.image (cls ends S)).filter (fun X => e ∈ leave ends X)).card
        ≤ ({cls ends S (ends e).1, cls ends S (ends e).2} : Finset (Finset (Fin n))).card := by
          apply Finset.card_le_card
          intro X hX
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hX
          obtain ⟨⟨v, rfl⟩, hl⟩ := hX
          simp only [leave, Finset.mem_filter, Finset.mem_univ, true_and, mem_cls] at hl
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hl with ⟨h1, _⟩ | ⟨h1, _⟩
          · left; exact cls_eq ends h1
          · right; exact cls_eq ends h1
      _ ≤ 2 := Finset.card_le_two
  calc (∑ e : Fin m, ∑ X ∈ Finset.univ.image (cls ends S), if e ∈ leave ends X then 1 else 0)
      ≤ ∑ _e : Fin m, 2 := Finset.sum_le_sum (fun e _ => hb e)
    _ = 2 * m := by simp [mul_comm]

/-- After a phase every active vertex is joined to an active vertex of another component. -/
theorem phase_merge (w : Fin m → ℝ) (S : Finset (Fin m)) :
    ∀ v ∈ act ends S, ∃ y ∈ act ends S, ¬ MSTUB.Conn ends S v y ∧
      MSTUB.Conn ends (S ∪ (phaseT ends (comps ends S)).eval w) v y := by
  intro v hv
  obtain ⟨_, i2, _⟩ := phaseT_spec ends w (comps ends S)
  simp only [act, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hv
  obtain ⟨e, he, hve⟩ := hv
  have hne : ¬ MSTUB.Conn ends S (ends e).1 (ends e).2 := by
    simpa [MSTUB.crossEdges] using he
  have hel : e ∈ leave ends (cls ends S v) := by
    simp only [leave, Finset.mem_filter, Finset.mem_univ, true_and, mem_cls]
    rcases hve with rfl | rfl
    · left; exact ⟨Relation.ReflTransGen.refl, hne⟩
    · right; exact ⟨Relation.ReflTransGen.refl, fun h => hne (conn_symm ends h)⟩
  have hX : cls ends S v ∈ comps ends S := by
    rw [comps, Finset.mem_toList]; exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
  obtain ⟨f, hfsel, hfl⟩ := i2 _ hX ⟨e, hel⟩
  have hfS : f ∈ S ∪ (phaseT ends (comps ends S)).eval w := Finset.mem_union_right _ hfsel
  simp only [leave, Finset.mem_filter, Finset.mem_univ, true_and, mem_cls] at hfl
  have hsub : S ⊆ S ∪ (phaseT ends (comps ends S)).eval w := Finset.subset_union_left
  -- `x` is the endpoint of `f` in the component of `v`, `y` the other one
  have main : ∀ x y : Fin n, MSTUB.Conn ends S v x → ¬ MSTUB.Conn ends S v y →
      MSTUB.Adj ends (S ∪ (phaseT ends (comps ends S)).eval w) x y →
      (x = (ends f).1 ∧ y = (ends f).2 ∨ x = (ends f).2 ∧ y = (ends f).1) →
      ∃ y ∈ act ends S, ¬ MSTUB.Conn ends S v y ∧
        MSTUB.Conn ends (S ∪ (phaseT ends (comps ends S)).eval w) v y := by
    intro x y hx hy hadj hxy
    refine ⟨y, ?_, hy, (conn_mono ends hsub hx).tail hadj⟩
    have hfc : f ∈ MSTUB.crossEdges ends S := by
      simp only [MSTUB.crossEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact fun h => hy (hx.trans h)
      · exact fun h => hy (hx.trans (conn_symm ends h))
    simp only [act, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨f, hfc, ?_⟩
    rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · right; rfl
    · left; rfl
  rcases hfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact main _ _ h1 h2 ⟨f, hfS, Or.inl rfl⟩ (Or.inl ⟨rfl, rfl⟩)
  · exact main _ _ h1 h2 ⟨f, hfS, Or.inr rfl⟩ (Or.inr ⟨rfl, rfl⟩)

/-- Halving: if every active vertex gets joined (in `S'`) to an active vertex of another
`S`-component, the number of active components at least halves. -/
theorem halve {S S' : Finset (Fin m)} (hSS : S ⊆ S')
    (h : ∀ v ∈ act ends S, ∃ y ∈ act ends S, ¬ MSTUB.Conn ends S v y ∧ MSTUB.Conn ends S' v y) :
    MSTUB.activeCount ends S' * 2 ≤ MSTUB.activeCount ends S := by
  rw [activeCount_eq, activeCount_eq]
  set P := (act ends S).image (cls ends S)
  set P' := (act ends S').image (cls ends S')
  -- the `S'`-closure of a vertex set
  let g : Finset (Fin n) → Finset (Fin n) := fun X =>
    Finset.univ.filter (fun u => ∃ x ∈ X, MSTUB.Conn ends S' x u)
  have hg : ∀ v, g (cls ends S v) = cls ends S' v := by
    intro v; ext u
    simp only [g, Finset.mem_filter, Finset.mem_univ, true_and, mem_cls]
    constructor
    · rintro ⟨x, hx, hxu⟩; exact (conn_mono ends hSS hx).trans hxu
    · intro hvu; exact ⟨v, Relation.ReflTransGen.refl, hvu⟩
  have hact : act ends S' ⊆ act ends S := by
    intro v hv
    simp only [act, Finset.mem_biUnion, MSTUB.crossEdges, Finset.mem_filter, Finset.mem_univ,
      true_and] at hv ⊢
    obtain ⟨e, he, hv⟩ := hv
    exact ⟨e, fun hc => he (conn_mono ends hSS hc), hv⟩
  have hmaps : ((P.filter (fun X => g X ∈ P') : Finset (Finset (Fin n))) : Set (Finset (Fin n))).MapsTo g P' := by
    intro X hX
    exact (Finset.mem_filter.1 hX).2
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  have hfib : ∀ Y ∈ P', 2 ≤ ((P.filter (fun X => g X ∈ P')).filter (fun X => g X = Y)).card := by
    intro Y hY
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hY
    obtain ⟨y, hy, hny, hc⟩ := h v (hact hv)
    have hyv : cls ends S' y = cls ends S' v := (cls_eq ends hc).symm
    have hne : cls ends S v ≠ cls ends S y := by
      intro heq
      have : y ∈ cls ends S v := by rw [heq, mem_cls]; exact Relation.ReflTransGen.refl
      exact hny ((mem_cls ends).1 this)
    calc 2 = ({cls ends S v, cls ends S y} : Finset (Finset (Fin n))).card :=
          (Finset.card_pair hne).symm
      _ ≤ _ := by
          apply Finset.card_le_card
          intro X hX
          simp only [Finset.mem_insert, Finset.mem_singleton] at hX
          simp only [Finset.mem_filter]
          rcases hX with rfl | rfl
          · exact ⟨⟨Finset.mem_image_of_mem _ (hact hv), by rw [hg]; exact hY⟩, hg v⟩
          · refine ⟨⟨Finset.mem_image_of_mem _ hy, ?_⟩, ?_⟩
            · rw [hg, hyv]; exact hY
            · rw [hg, hyv]
  calc P'.card * 2 = ∑ _Y ∈ P', 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ Y ∈ P', ((P.filter (fun X => g X ∈ P')).filter (fun X => g X = Y)).card :=
        Finset.sum_le_sum hfib
    _ = (P.filter (fun X => g X ∈ P')).card := hcard.symm
    _ ≤ P.card := Finset.card_filter_le _ _

/-! ### `k` phases -/

noncomputable def phases : ℕ → Finset (Fin m) → MSTUB.DTree m (Finset (Fin m))
  | 0, S => .leaf S
  | j + 1, S => (phaseT ends (comps ends S)).bind (fun sel => phases j (S ∪ sel))

theorem phases_spec {w : Fin m → ℝ} (hw : Function.Injective w) : ∀ (j : ℕ) (S : Finset (Fin m)),
    (∀ M, MSTUB.IsMSF ends w M → S ⊆ M → (phases ends j S).eval w ⊆ M) ∧
    MSTUB.activeCount ends ((phases ends j S).eval w) * 2 ^ j ≤ MSTUB.activeCount ends S ∧
    (phases ends j S).cost w ≤ j * (2 * m) := by
  intro j
  induction j with
  | zero => intro S; simp [phases, MSTUB.DTree.eval, MSTUB.DTree.cost]
  | succ j ih =>
    intro S
    obtain ⟨p1, _, p3⟩ := phaseT_spec ends w (comps ends S)
    obtain ⟨i1, i2, i3⟩ := ih (S ∪ (phaseT ends (comps ends S)).eval w)
    simp only [phases, MSTUB.DTree.eval_bind, MSTUB.DTree.cost_bind]
    refine ⟨?_, ?_, ?_⟩
    · intro M hM hSM
      apply i1 M hM
      intro f hf
      rcases Finset.mem_union.1 hf with hf | hf
      · exact hSM hf
      · obtain ⟨X, _, hfX, hmin⟩ := p1 f hf
        exact cut_mem ends hw hM hfX hmin
    · have hh := halve ends (S := S) (S' := S ∪ (phaseT ends (comps ends S)).eval w)
        Finset.subset_union_left (phase_merge ends w S)
      rw [pow_succ]
      calc MSTUB.activeCount ends ((phases ends j (S ∪ (phaseT ends (comps ends S)).eval w)).eval w)
            * (2 ^ j * 2)
          = (MSTUB.activeCount ends ((phases ends j (S ∪ (phaseT ends (comps ends S)).eval w)).eval w)
            * 2 ^ j) * 2 := by ring
        _ ≤ MSTUB.activeCount ends (S ∪ (phaseT ends (comps ends S)).eval w) * 2 :=
            Nat.mul_le_mul_right _ i2
        _ ≤ _ := hh
    · have := sum_leave_le ends S
      nlinarith

theorem active_empty : MSTUB.activeCount ends (∅ : Finset (Fin m)) ≤ 2 * m := by
  rw [activeCount_eq]
  calc ((act ends ∅).image (cls ends ∅)).card ≤ (act ends ∅).card := Finset.card_image_le
    _ ≤ ∑ e ∈ MSTUB.crossEdges ends ∅, ({(ends e).1, (ends e).2} : Finset (Fin n)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ MSTUB.crossEdges ends ∅, 2 := Finset.sum_le_sum (fun _ _ => Finset.card_le_two)
    _ ≤ ∑ _e : Fin m, 2 := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = 2 * m := by simp [mul_comm]

end MSTUB.PhaseAux

open MSTUB.PhaseAux in
theorem CGSol.S_MSTUB_boruvka_phases.solution : ∃ C : ℕ, ∀ (k n m : ℕ) (ends : Fin m → Fin n × Fin n),
    ∃ T : MSTUB.DTree m (Finset (Fin m)), ∀ w : Fin m → ℝ, Function.Injective w →
      T.cost w ≤ C * (k + 1) * m ∧ (∀ M, MSTUB.IsMSF ends w M → T.eval w ⊆ M) ∧
      MSTUB.activeCount ends (T.eval w) * 2 ^ k ≤ 2 * m := by
  refine ⟨2, fun k n m ends => ⟨phases ends k ∅, fun w hw => ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := phases_spec ends hw k ∅
  refine ⟨?_, fun M hM => h1 M hM (Finset.empty_subset _), h2.trans (active_empty ends)⟩
  calc (phases ends k ∅).cost w ≤ k * (2 * m) := h3
    _ ≤ 2 * (k + 1) * m := by nlinarith
