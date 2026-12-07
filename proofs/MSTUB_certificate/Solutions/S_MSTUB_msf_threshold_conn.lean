import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Definitions.Def_MSTUB_Defs

open Classical

namespace MSTUB.ThrAux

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
    · -- the step uses `g` itself
      rcases hez with h1 | h1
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

/-- A chain from a point in `P` to a point outside `P` has a crossing step. -/
theorem exists_cross {α : Type} {r : α → α → Prop} {P : α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) (ha : P a) (hb : ¬ P b) :
    ∃ x y, P x ∧ ¬ P y ∧ r x y := by
  induction h with
  | refl => exact absurd ha hb
  | @tail c d _ hcd ih =>
    by_cases hc : P c
    · exact ⟨c, d, hc, hb, hcd⟩
    · exact ih hc

/-- Exchange: remove `e` from a spanning forest and add an edge `f` reconnecting the two sides. -/
theorem exchange {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} {e f : Fin m}
    (hS : MSTUB.IsSpanningForest ends S) (he : e ∈ S) (hf : f ∉ S)
    (hsep : ¬ MSTUB.Conn ends (S.erase e) (ends f).1 (ends f).2) :
    MSTUB.IsSpanningForest ends (insert f (S.erase e)) := by
  set R := S.erase e with hR
  have hSR : S = insert e R := (Finset.insert_erase he).symm
  have hRS : R ⊆ S := Finset.erase_subset e S
  have hfR : f ∉ R := fun h => hf (hRS h)
  have hxy := hS.2 f
  rw [hSR] at hxy
  -- the endpoints of `e` are connected in the new set
  have hab : MSTUB.Conn ends (insert f R) (ends e).1 (ends e).2 := by
    have hsub : R ⊆ insert f R := Finset.subset_insert f R
    have hfe : MSTUB.Conn ends (insert f R) (ends f).1 (ends f).2 :=
      conn_edge (Finset.mem_insert_self f R)
    rcases conn_insert hxy with h | ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact absurd h hsep
    · exact conn_trans (conn_mono hsub (conn_symm h2))
        (conn_trans hfe (conn_mono hsub (conn_symm h3)))
    · exact conn_trans (conn_mono hsub h3)
        (conn_trans (conn_symm hfe) (conn_mono hsub h2))
  refine ⟨?_, ?_⟩
  · intro g hg
    rcases Finset.mem_insert.1 hg with rfl | hgR
    · refine ⟨fun h => hsep (by rw [h]; exact Relation.ReflTransGen.refl), ?_⟩
      rw [Finset.erase_insert hfR]
      exact hsep
    · have hgS := hRS hgR
      refine ⟨(hS.1 g hgS).1, ?_⟩
      have hgf : g ≠ f := fun h => hfR (h ▸ hgR)
      rw [Finset.erase_insert_of_ne (Ne.symm hgf)]
      intro hc
      have hsub : R.erase g ⊆ R := Finset.erase_subset g R
      have hgc : MSTUB.Conn ends R (ends g).1 (ends g).2 := conn_edge hgR
      rcases conn_insert hc with h | ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact (hS.1 g hgS).2 (conn_mono (Finset.erase_subset_erase g hRS) h)
      · -- f.1 ~ g.1 ~ g.2 ~ f.2 in R
        exact hsep (conn_trans (conn_symm (conn_mono hsub h2))
          (conn_trans hgc (conn_symm (conn_mono hsub h3))))
      · exact hsep (conn_trans (conn_mono hsub h3)
          (conn_trans (conn_symm hgc) (conn_mono hsub h2)))
  · intro g
    have hstep : ∀ s t, MSTUB.Adj ends S s t → MSTUB.Conn ends (insert f R) s t := by
      intro s t hst
      obtain ⟨k, hk, hkst⟩ := hst
      by_cases hke : k = e
      · subst hke
        rcases hkst with h1 | h1
        · rw [h1] at hab; exact hab
        · rw [h1] at hab; exact conn_symm hab
      · exact Relation.ReflTransGen.single
          ⟨k, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hke, hk⟩), hkst⟩
    have hall : ∀ s t, MSTUB.Conn ends S s t → MSTUB.Conn ends (insert f R) s t := by
      intro s t hst
      induction hst with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih => exact conn_trans ih (hstep _ _ hst)
    exact hall _ _ (hS.2 g)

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

/-- In a forest `F`, an edge `f` separating `a, b` inside a subset `X ⊆ F` (which
connects them) also separates them in `F`. -/
theorem sep_transfer {ends : Fin m → Fin n × Fin n} {F X : Finset (Fin m)} {f : Fin m}
    {a b : Fin n} (hF : MSTUB.IsForest ends F) (hXF : X ⊆ F) (hfX : f ∈ X)
    (hX : MSTUB.Conn ends X a b) (hXf : ¬ MSTUB.Conn ends (X.erase f) a b) :
    ¬ MSTUB.Conn ends (F.erase f) a b := by
  intro hc
  have hsub : X.erase f ⊆ F.erase f := Finset.erase_subset_erase f hXF
  rw [← Finset.insert_erase hfX] at hX
  rcases conn_insert hX with h | ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact hXf h
  · exact (hF f (hXF hfX)).2 (conn_trans (conn_symm (conn_mono hsub h2))
      (conn_trans hc (conn_symm (conn_mono hsub h3))))
  · exact (hF f (hXF hfX)).2 (conn_trans (conn_mono hsub h3)
      (conn_trans (conn_symm hc) (conn_mono hsub h2)))

/-- If `a, b` are connected in `X ⊆ F` but not using the light edges of `X`, some heavy
edge of `F` separates them in `F`. -/
theorem exists_heavy_sep {ends : Fin m → Fin n × Fin n} {F : Finset (Fin m)} {a b : Fin n}
    (hF : MSTUB.IsForest ends F) (light : Fin m → Prop) :
    ∀ X : Finset (Fin m), X ⊆ F → MSTUB.Conn ends X a b →
      ¬ MSTUB.Conn ends (X.filter light) a b →
      ∃ f ∈ F, ¬ light f ∧ ¬ MSTUB.Conn ends (F.erase f) a b := by
  intro X
  induction X using Finset.strongInduction with
  | H X ih =>
    intro hXF hX hXl
    have hg : ∃ g ∈ X, ¬ light g := by
      by_contra hno
      push_neg at hno
      rw [Finset.filter_true_of_mem hno] at hXl
      exact hXl hX
    obtain ⟨g, hgX, hgl⟩ := hg
    by_cases hc : MSTUB.Conn ends (X.erase g) a b
    · refine ih (X.erase g) (Finset.erase_ssubset hgX)
        ((Finset.erase_subset g X).trans hXF) hc (fun h => hXl ?_)
      exact conn_mono (Finset.filter_subset_filter _ (Finset.erase_subset g X)) h
    · exact ⟨g, hXF hgX, hgl, sep_transfer hF hXF hgX hX hc⟩

/-- Every edge is supported by a minimum spanning forest. -/
theorem msf_supports {ends : Fin m → Fin n × Fin n} {w : Fin m → ℝ} {F : Finset (Fin m)}
    (hF : MSTUB.IsMSF ends w F) (e : Fin m) : MSTUB.Supported ends w F e := by
  unfold MSTUB.Supported
  by_cases heF : e ∈ F
  · exact conn_edge (Finset.mem_filter.2 ⟨heF, le_refl _⟩)
  by_contra hns
  obtain ⟨f, hfF, hfl, hsep⟩ := exists_heavy_sep hF.1.1 (fun f => w f ≤ w e) F
    (Finset.Subset.refl F) (hF.1.2 e) hns
  have hnew := exchange hF.1 hfF heF hsep
  have hle := hF.2 _ hnew
  have hfR : e ∉ F.erase f := fun h => heF (Finset.mem_of_mem_erase h)
  rw [Finset.sum_insert hfR] at hle
  have hsum := Finset.sum_erase_add F w hfF
  push_neg at hfl
  linarith

end MSTUB.ThrAux

open MSTUB.ThrAux in
theorem CGSol.S_MSTUB_msf_threshold_conn.solution {n m : ℕ} (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ)
    (hw : Function.Injective w) (F : Finset (Fin m)) (hF : MSTUB.IsMSF ends w F)
    (k : ℝ) (u v : Fin n)
    (huv : MSTUB.Conn ends (Finset.univ.filter (fun e => w e ≤ k)) u v) :
    MSTUB.Conn ends (F.filter (fun e => w e ≤ k)) u v := by
  refine conn_lift (fun e he => ?_) huv
  have hek : w e ≤ k := (Finset.mem_filter.1 he).2
  have := msf_supports hF e
  unfold MSTUB.Supported at this
  exact conn_mono (fun g hg => by
    obtain ⟨hg1, hg2⟩ := Finset.mem_filter.1 hg
    exact Finset.mem_filter.2 ⟨hg1, le_trans hg2 hek⟩) this
