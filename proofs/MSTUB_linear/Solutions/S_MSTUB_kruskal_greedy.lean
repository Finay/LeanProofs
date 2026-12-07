import Definitions.Def_MSTUB_Defs
import Mathlib.Data.List.Perm.Basic

open Classical

namespace MSTUB.KrAux

variable {n m : ℕ}

theorem adj_symm {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} {u v : Fin n}
    (h : MSTUB.Adj ends S u v) : MSTUB.Adj ends S v u := by
  obtain ⟨e, he, h1 | h1⟩ := h
  · exact ⟨e, he, Or.inr h1⟩
  · exact ⟨e, he, Or.inl h1⟩

theorem conn_symm {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} {u v : Fin n}
    (h : MSTUB.Conn ends S u v) : MSTUB.Conn ends S v u := by
  unfold MSTUB.Conn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.head (adj_symm hst) ih

theorem conn_mono {ends : Fin m → Fin n × Fin n} {S T : Finset (Fin m)} (hST : S ⊆ T)
    {u v : Fin n} (h : MSTUB.Conn ends S u v) : MSTUB.Conn ends T u v := by
  unfold MSTUB.Conn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨e, he, h1⟩ := hst
    exact Relation.ReflTransGen.tail ih ⟨e, hST he, h1⟩

theorem conn_edge {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} {g : Fin m}
    (hg : g ∈ S) : MSTUB.Conn ends S (ends g).1 (ends g).2 :=
  Relation.ReflTransGen.single ⟨g, hg, Or.inl rfl⟩

theorem conn_trans {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} {u v x : Fin n}
    (h1 : MSTUB.Conn ends S u v) (h2 : MSTUB.Conn ends S v x) : MSTUB.Conn ends S u x :=
  Relation.ReflTransGen.trans h1 h2

/-- Connectivity after inserting one edge `g` into `R`. -/
theorem conn_insert {ends : Fin m → Fin n × Fin n} {R : Finset (Fin m)} {g : Fin m}
    {x y : Fin n} (h : MSTUB.Conn ends (insert g R) x y) :
    MSTUB.Conn ends R x y ∨
      (MSTUB.Conn ends R x (ends g).1 ∧ MSTUB.Conn ends R (ends g).2 y) ∨
      (MSTUB.Conn ends R x (ends g).2 ∧ MSTUB.Conn ends R (ends g).1 y) := by
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail z y _ hzy ih =>
    obtain ⟨e, he, hez⟩ := hzy
    rcases Finset.mem_insert.1 he with rfl | heR
    · rcases hez with h1 | h1
      · have hp : (ends e).1 = z := by rw [h1]
        have hq : (ends e).2 = y := by rw [h1]
        rw [hp, hq]
        rw [hp] at ih; rw [hq] at ih
        rcases ih with h | ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact Or.inr (Or.inl ⟨h, Relation.ReflTransGen.refl⟩)
        · exact Or.inl (conn_trans h2 (conn_symm h3))
        · exact Or.inl h2
      · have hp : (ends e).1 = y := by rw [h1]
        have hq : (ends e).2 = z := by rw [h1]
        rw [hp, hq]
        rw [hp] at ih; rw [hq] at ih
        rcases ih with h | ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact Or.inr (Or.inr ⟨h, Relation.ReflTransGen.refl⟩)
        · exact Or.inl h2
        · exact Or.inl (conn_trans h2 (conn_symm h3))
    · have hst : MSTUB.Conn ends R z y := Relation.ReflTransGen.single ⟨e, heR, hez⟩
      rcases ih with h | ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact Or.inl (conn_trans h hst)
      · exact Or.inr (Or.inl ⟨h2, conn_trans h3 hst⟩)
      · exact Or.inr (Or.inr ⟨h2, conn_trans h3 hst⟩)

/-- If every edge of `A` has its endpoints connected in `B`, then `A`-connectivity
implies `B`-connectivity. -/
theorem conn_lift {ends : Fin m → Fin n × Fin n} {A B : Finset (Fin m)}
    (hAB : ∀ f ∈ A, MSTUB.Conn ends B (ends f).1 (ends f).2) {u v : Fin n}
    (h : MSTUB.Conn ends A u v) : MSTUB.Conn ends B u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨f, hf, h1 | h1⟩ := hst
    · have := hAB f hf
      rw [h1] at this
      exact conn_trans ih this
    · have := hAB f hf
      rw [h1] at this
      exact conn_trans ih (conn_symm this)

theorem supported_mono {ends : Fin m → Fin n × Fin n} {w : Fin m → ℝ} {F G : Finset (Fin m)}
    (hFG : F ⊆ G) {e : Fin m} (h : MSTUB.Supported ends w F e) : MSTUB.Supported ends w G e :=
  conn_mono (Finset.filter_subset_filter _ hFG) h

/-- One step of Kruskal's scan: keep `e` iff its endpoints are not yet connected. -/
noncomputable def kstep (ends : Fin m → Fin n × Fin n) (K : Finset (Fin m)) (e : Fin m) :
    Finset (Fin m) :=
  if MSTUB.Conn ends K (ends e).1 (ends e).2 then K else insert e K

theorem kstep_sub (ends : Fin m → Fin n × Fin n) (K : Finset (Fin m)) (e : Fin m) :
    K ⊆ kstep ends K e := by
  unfold kstep
  split_ifs
  · exact Finset.Subset.refl K
  · exact Finset.subset_insert e K

theorem kstep_mem {ends : Fin m → Fin n × Fin n} {K : Finset (Fin m)} {e f : Fin m}
    (h : f ∈ kstep ends K e) : f ∈ K ∨ f = e := by
  unfold kstep at h
  split_ifs at h
  · exact Or.inl h
  · rcases Finset.mem_insert.1 h with h | h
    · exact Or.inr h
    · exact Or.inl h

theorem kstep_forest {ends : Fin m → Fin n × Fin n} {K : Finset (Fin m)} (e : Fin m)
    (hK : MSTUB.IsForest ends K) : MSTUB.IsForest ends (kstep ends K e) := by
  unfold kstep
  split_ifs with hc
  · exact hK
  · have heK : e ∉ K := fun h => hc (conn_edge h)
    intro g hg
    rcases Finset.mem_insert.1 hg with rfl | hgK
    · refine ⟨fun h => hc (by rw [h]; exact Relation.ReflTransGen.refl), ?_⟩
      rw [Finset.erase_insert heK]
      exact hc
    · refine ⟨(hK g hgK).1, ?_⟩
      have hge : g ≠ e := fun h => heK (h ▸ hgK)
      rw [Finset.erase_insert_of_ne (Ne.symm hge)]
      intro hcc
      have hsub : K.erase g ⊆ K := Finset.erase_subset g K
      have hgc : MSTUB.Conn ends K (ends g).1 (ends g).2 := conn_edge hgK
      rcases conn_insert hcc with h | ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact (hK g hgK).2 h
      · exact hc (conn_trans (conn_symm (conn_mono hsub h2))
          (conn_trans hgc (conn_symm (conn_mono hsub h3))))
      · exact hc (conn_trans (conn_mono hsub h3)
          (conn_trans (conn_symm hgc) (conn_mono hsub h2)))

theorem kstep_supp {ends : Fin m → Fin n × Fin n} {w : Fin m → ℝ} {K : Finset (Fin m)}
    {e : Fin m} (hK : ∀ f ∈ K, w f < w e) : MSTUB.Supported ends w (kstep ends K e) e := by
  unfold MSTUB.Supported kstep
  split_ifs with hc
  · refine conn_mono (fun f hf => ?_) hc
    exact Finset.mem_filter.2 ⟨hf, le_of_lt (hK f hf)⟩
  · exact conn_edge (Finset.mem_filter.2 ⟨Finset.mem_insert_self e K, le_refl _⟩)

theorem go_spec (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ) :
    ∀ (L : List (Fin m)) (K : Finset (Fin m)), L.Pairwise (fun a b => w a < w b) →
      (∀ f ∈ K, ∀ x ∈ L, w f < w x) → MSTUB.IsForest ends K →
      MSTUB.IsForest ends (L.foldl (kstep ends) K) ∧ K ⊆ L.foldl (kstep ends) K ∧
        ∀ e ∈ L, MSTUB.Supported ends w (L.foldl (kstep ends) K) e := by
  intro L
  induction L with
  | nil =>
    intro K _ _ hF
    exact ⟨hF, Finset.Subset.refl K, fun e he => absurd he List.not_mem_nil⟩
  | cons e L ih =>
    intro K hpw hK hF
    rw [List.pairwise_cons] at hpw
    have hK' : ∀ f ∈ kstep ends K e, ∀ x ∈ L, w f < w x := by
      intro f hf x hx
      rcases kstep_mem hf with h | rfl
      · exact hK f h x (List.mem_cons_of_mem e hx)
      · exact hpw.1 x hx
    obtain ⟨h1, h2, h3⟩ := ih (kstep ends K e) hpw.2 hK' (kstep_forest e hF)
    rw [List.foldl_cons]
    refine ⟨h1, (kstep_sub ends K e).trans h2, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hxL
    · exact supported_mono h2
        (kstep_supp (fun f hf => hK f hf x (List.mem_cons_self)))
    · exact h3 x hxL

end MSTUB.KrAux

open MSTUB.KrAux in
theorem CGSol.S_MSTUB_kruskal_greedy.solution : ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n),
    ∃ kr : List (Fin m) → Finset (Fin m), ∀ (w : Fin m → ℝ) (L : List (Fin m)),
      L.Pairwise (fun a b => w a < w b) →
      (∀ e, e ∈ L ∨ MSTUB.Supported ends w L.toFinset e) →
      MSTUB.IsForest ends (kr L) ∧ ∀ e, MSTUB.Supported ends w (kr L) e := by
  intro n m ends
  refine ⟨fun L => L.foldl (kstep ends) ∅, ?_⟩
  intro w L hpw hcov
  obtain ⟨hF, -, hS⟩ := go_spec ends w L ∅ hpw (fun f hf => absurd hf (Finset.notMem_empty f))
    (fun g hg => absurd hg (Finset.notMem_empty g))
  refine ⟨hF, fun e => ?_⟩
  rcases hcov e with he | he
  · exact hS e he
  · unfold MSTUB.Supported at he ⊢
    refine conn_lift (fun f hf => ?_) he
    obtain ⟨hfL, hfw⟩ := Finset.mem_filter.1 hf
    have := hS f (List.mem_toFinset.1 hfL)
    unfold MSTUB.Supported at this
    exact conn_mono (fun g hg => by
      obtain ⟨hg1, hg2⟩ := Finset.mem_filter.1 hg
      exact Finset.mem_filter.2 ⟨hg1, le_trans hg2 hfw⟩) this
