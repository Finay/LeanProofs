import Definitions.Def_MSTUB_Defs
import Mathlib.Data.List.Perm.Basic

namespace CGMsfSupp

open Classical

variable {n m : ℕ}

theorem adj_symm {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} {x y : Fin n}
    (h : MSTUB.Adj ends S x y) : MSTUB.Adj ends S y x := by
  obtain ⟨e, he, h1 | h1⟩ := h
  · exact ⟨e, he, Or.inr h1⟩
  · exact ⟨e, he, Or.inl h1⟩

theorem conn_symm {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} {x y : Fin n}
    (h : MSTUB.Conn ends S x y) : MSTUB.Conn ends S y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (adj_symm hbc) ih

theorem conn_trans {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} {x y z : Fin n}
    (h : MSTUB.Conn ends S x y) (h' : MSTUB.Conn ends S y z) : MSTUB.Conn ends S x z :=
  Relation.ReflTransGen.trans h h'

theorem conn_of_mem {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} {e : Fin m}
    (he : e ∈ S) : MSTUB.Conn ends S (ends e).1 (ends e).2 :=
  Relation.ReflTransGen.single ⟨e, he, Or.inl rfl⟩

/-- Connectivity transfers when every edge of `S` has its endpoints connected in `T`. -/
theorem conn_of_edges {ends : Fin m → Fin n × Fin n} {S T : Finset (Fin m)}
    (hST : ∀ h ∈ S, MSTUB.Conn ends T (ends h).1 (ends h).2) {x y : Fin n}
    (hxy : MSTUB.Conn ends S x y) : MSTUB.Conn ends T x y := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨h, hh, h1 | h1⟩ := hab
    · have := hST h hh
      rw [h1] at this
      exact conn_trans ih this
    · have := hST h hh
      rw [h1] at this
      exact conn_trans ih (conn_symm this)

theorem conn_mono {ends : Fin m → Fin n × Fin n} {S T : Finset (Fin m)} (hST : S ⊆ T)
    {x y : Fin n} (hxy : MSTUB.Conn ends S x y) : MSTUB.Conn ends T x y :=
  conn_of_edges (fun _ hh => conn_of_mem (hST hh)) hxy

/-- A path from a `P`-vertex to a non-`P`-vertex crosses the boundary of `P`. -/
theorem crossing {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} (P : Fin n → Prop)
    {x y : Fin n} (hxy : MSTUB.Conn ends S x y) (hx : P x) (hy : ¬ P y) :
    ∃ f ∈ S, (P (ends f).1 ∧ ¬ P (ends f).2) ∨ (P (ends f).2 ∧ ¬ P (ends f).1) := by
  induction hxy with
  | refl => exact absurd hx hy
  | @tail b c _ hbc ih =>
    by_cases hb : P b
    · obtain ⟨f, hf, h1 | h1⟩ := hbc
      · exact ⟨f, hf, Or.inl (by rw [h1]; exact ⟨hb, hy⟩)⟩
      · exact ⟨f, hf, Or.inr (by rw [h1]; exact ⟨hb, hy⟩)⟩
    · exact ih hb

/-- Paths in `H ∪ {f}` either avoid `f` or pass through it. -/
theorem conn_insert {ends : Fin m → Fin n × Fin n} {H : Finset (Fin m)} {f : Fin m}
    {x y : Fin n} (hxy : MSTUB.Conn ends (insert f H) x y) :
    MSTUB.Conn ends H x y ∨
      (MSTUB.Conn ends H x (ends f).1 ∧ MSTUB.Conn ends H (ends f).2 y) ∨
      (MSTUB.Conn ends H x (ends f).2 ∧ MSTUB.Conn ends H (ends f).1 y) := by
  induction hxy with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    obtain ⟨g, hg, hgbc⟩ := hbc
    rcases Finset.mem_insert.mp hg with rfl | hgH
    · -- the step uses `f`
      rcases hgbc with h1 | h1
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

theorem forest_subset {ends : Fin m → Fin n × Fin n} {S T : Finset (Fin m)}
    (hS : MSTUB.IsForest ends S) (hT : T ⊆ S) : MSTUB.IsForest ends T := by
  intro e he
  obtain ⟨h1, h2⟩ := hS e (hT he)
  exact ⟨h1, fun h => h2 (conn_mono (Finset.erase_subset_erase e hT) h)⟩

/-- Adding an edge between two components of a forest gives a forest. -/
theorem forest_insert {ends : Fin m → Fin n × Fin n} {H : Finset (Fin m)} {f : Fin m}
    (hH : MSTUB.IsForest ends H) (hf : ¬ MSTUB.Conn ends H (ends f).1 (ends f).2) :
    MSTUB.IsForest ends (insert f H) := by
  have hfH : f ∉ H := fun h => hf (conn_of_mem h)
  intro g hg
  by_cases hgf : g = f
  · subst hgf
    refine ⟨fun h => hf (by rw [h]; exact Relation.ReflTransGen.refl), ?_⟩
    rw [Finset.erase_insert hfH]
    exact hf
  · have hgH : g ∈ H := (Finset.mem_insert.mp hg).resolve_left hgf
    obtain ⟨hl, hb⟩ := hH g hgH
    refine ⟨hl, fun hc => ?_⟩
    rw [Finset.erase_insert_of_ne (Ne.symm hgf)] at hc
    have hsub : H.erase g ⊆ H := Finset.erase_subset g H
    have hgc : MSTUB.Conn ends H (ends g).1 (ends g).2 := conn_of_mem hgH
    rcases conn_insert hc with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact hb h
    · exact hf (conn_trans (conn_trans (conn_symm (conn_mono hsub h)) hgc)
        (conn_symm (conn_mono hsub h')))
    · exact hf (conn_trans (conn_trans (conn_mono hsub h') (conn_symm hgc))
        (conn_mono hsub h))

/-- Removing an edge `e` from `S`: everything connected to an endpoint of `e` stays connected
to one of the two endpoints. -/
theorem split {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} {e : Fin m} (he : e ∈ S)
    {x : Fin n} (hx : MSTUB.Conn ends S (ends e).1 x) :
    MSTUB.Conn ends (S.erase e) (ends e).1 x ∨ MSTUB.Conn ends (S.erase e) (ends e).2 x := by
  induction hx with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    obtain ⟨h, hh, hhbc⟩ := hbc
    by_cases hhe : h = e
    · subst hhe
      rcases hhbc with h1 | h1
      · rw [h1]; exact Or.inr Relation.ReflTransGen.refl
      · rw [h1]; exact Or.inl Relation.ReflTransGen.refl
    · have hstep : MSTUB.Conn ends (S.erase e) b c :=
        Relation.ReflTransGen.single ⟨h, Finset.mem_erase.mpr ⟨hhe, hh⟩, hhbc⟩
      rcases ih with h' | h'
      · exact Or.inl (conn_trans h' hstep)
      · exact Or.inr (conn_trans h' hstep)

theorem main (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ) (F : Finset (Fin m))
    (hF : MSTUB.IsForest ends F) (hsup : ∀ e, MSTUB.Supported ends w F e) :
    ∀ k : ℕ, ∀ S' : Finset (Fin m), (S' \ F).card = k → MSTUB.IsSpanningForest ends S' →
      ∑ e ∈ F, w e ≤ ∑ e ∈ S', w e := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S' hk hS'
  by_cases hex : ∃ e ∈ S', e ∉ F
  · obtain ⟨e, he, heF⟩ := hex
    set H := S'.erase e with hHdef
    let P : Fin n → Prop := fun z => MSTUB.Conn ends H (ends e).1 z
    have hPu : P (ends e).1 := Relation.ReflTransGen.refl
    have hPv : ¬ P (ends e).2 := (hS'.1 e he).2
    have hse : MSTUB.Conn ends (F.filter (fun f => w f ≤ w e)) (ends e).1 (ends e).2 := hsup e
    obtain ⟨f, hf, hcross⟩ := crossing P hse hPu hPv
    obtain ⟨hfF, hwf⟩ := Finset.mem_filter.mp hf
    -- name the endpoints of `f`: `a` on `u`'s side, `b` on the other side
    obtain ⟨a, b, hPa, hPb, hab⟩ : ∃ a b : Fin n, P a ∧ ¬ P b ∧
        ((a = (ends f).1 ∧ b = (ends f).2) ∨ (a = (ends f).2 ∧ b = (ends f).1)) := by
      rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨_, _, h1, h2, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, _, h1, h2, Or.inr ⟨rfl, rfl⟩⟩
    have hnc : ¬ MSTUB.Conn ends H (ends f).1 (ends f).2 := by
      intro hc
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hPb (conn_trans hPa hc)
      · exact hPb (conn_trans hPa (conn_symm hc))
    have hfH : f ∉ H := fun h => hnc (conn_of_mem h)
    set S'' := insert f H with hS''def
    have hconnf : ∀ T : Finset (Fin m), f ∈ T → MSTUB.Conn ends T a b := by
      intro T hT
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact conn_of_mem hT
      · exact conn_symm (conn_of_mem hT)
    have hHS' : H ⊆ S' := Finset.erase_subset e S'
    have hHS'' : H ⊆ S'' := Finset.subset_insert f H
    -- `S''` is a spanning forest
    have hfor : MSTUB.IsForest ends S'' := forest_insert (forest_subset hS'.1 hHS') hnc
    have hab' : MSTUB.Conn ends S' a b := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hS'.2 f
      · exact conn_symm (hS'.2 f)
    have hub : MSTUB.Conn ends S' (ends e).1 b := conn_trans (conn_mono hHS' hPa) hab'
    have hvb : MSTUB.Conn ends H (ends e).2 b := (split he hub).resolve_left hPb
    have huv : MSTUB.Conn ends S'' (ends e).1 (ends e).2 :=
      conn_trans (conn_trans (conn_mono hHS'' hPa) (hconnf S'' (Finset.mem_insert_self f H)))
        (conn_symm (conn_mono hHS'' hvb))
    have hspan : MSTUB.IsSpanningForest ends S'' := by
      refine ⟨hfor, fun g => conn_of_edges ?_ (hS'.2 g)⟩
      intro h hh
      by_cases hhe : h = e
      · subst hhe; exact huv
      · exact conn_of_mem (hHS'' (Finset.mem_erase.mpr ⟨hhe, hh⟩))
    -- fewer edges outside `F`
    have hlt : (S'' \ F).card < k := by
      rw [← hk]
      have hsub : S'' \ F ⊆ (S' \ F).erase e := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
        rcases Finset.mem_insert.mp hx1 with rfl | hxH
        · exact absurd hfF hx2
        · obtain ⟨hxe, hxS⟩ := Finset.mem_erase.mp hxH
          exact Finset.mem_erase.mpr ⟨hxe, Finset.mem_sdiff.mpr ⟨hxS, hx2⟩⟩
      exact lt_of_le_of_lt (Finset.card_le_card hsub)
        (Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨he, heF⟩))
    have hrec := ih _ hlt S'' rfl hspan
    have h1 : ∑ x ∈ S'', w x = w f + ∑ x ∈ H, w x := Finset.sum_insert hfH
    have h2 : w e + ∑ x ∈ H, w x = ∑ x ∈ S', w x := Finset.add_sum_erase S' w he
    linarith
  · simp only [not_exists, not_and, not_not] at hex
    have hFS : F ⊆ S' := by
      intro g hg
      by_contra hg'
      have hsub : S' ⊆ F.erase g := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => hg' (h ▸ hx), hex x hx⟩
      exact (hF g hg).2 (conn_mono hsub (hS'.2 g))
    have : F = S' := Finset.Subset.antisymm hFS hex
    rw [this]

end CGMsfSupp

theorem CGSol.S_MSTUB_msf_of_supported.solution {n m : ℕ} (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ)
    (F : Finset (Fin m)) (hF : MSTUB.IsForest ends F)
    (hsup : ∀ e, MSTUB.Supported ends w F e) : MSTUB.IsMSF ends w F :=
  ⟨⟨hF, fun e => CGMsfSupp.conn_mono (Finset.filter_subset _ _) (hsup e)⟩,
    fun S' hS' => CGMsfSupp.main ends w F hF hsup _ S' rfl hS'⟩
