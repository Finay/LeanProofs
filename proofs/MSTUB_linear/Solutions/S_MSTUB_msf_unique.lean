import Definitions.Def_MSTUB_Defs

namespace MSTUB.UniqAux

open Classical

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

end MSTUB.UniqAux

theorem CGSol.S_MSTUB_msf_unique.solution {n m : ℕ} (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ)
    (hw : Function.Injective w) (S S' : Finset (Fin m))
    (hS : MSTUB.IsMSF ends w S) (hS' : MSTUB.IsMSF ends w S') : S = S' := by
  ext e
  constructor
  · intro he
    by_contra he'
    exact MSTUB.UniqAux.mem_msf_not_conn ends hS he (MSTUB.UniqAux.not_mem_msf_conn ends hw hS' he')
  · intro he
    by_contra he'
    exact MSTUB.UniqAux.mem_msf_not_conn ends hS' he (MSTUB.UniqAux.not_mem_msf_conn ends hw hS he')
