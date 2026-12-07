import Definitions.Def_MSTUB_Boruvka
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Classical

namespace MSTUB.BLevAux

variable {n m : ℕ}

theorem adj_symm (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) {u v : Fin n} :
    MSTUB.Adj ends S u v → MSTUB.Adj ends S v u := by
  rintro ⟨e, he, h | h⟩
  · exact ⟨e, he, Or.inr h⟩
  · exact ⟨e, he, Or.inl h⟩

theorem conn_symm (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) {u v : Fin n}
    (h : MSTUB.Conn ends S u v) : MSTUB.Conn ends S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (adj_symm ends S hab) ih

theorem conn_trans (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) {u v x : Fin n}
    (h : MSTUB.Conn ends S u v) (h' : MSTUB.Conn ends S v x) : MSTUB.Conn ends S u x :=
  Relation.ReflTransGen.trans h h'

theorem conn_mono (ends : Fin m → Fin n × Fin n) {S S' : Finset (Fin m)} (hS : S ⊆ S')
    {u v : Fin n} (h : MSTUB.Conn ends S u v) : MSTUB.Conn ends S' u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨e, he, h⟩ := hab
    exact ih.tail ⟨e, hS he, h⟩

/-- An edge of `S` connects its endpoints. -/
theorem conn_edge (ends : Fin m → Fin n × Fin n) {S : Finset (Fin m)} {e : Fin m} (he : e ∈ S) :
    MSTUB.Conn ends S (ends e).1 (ends e).2 :=
  Relation.ReflTransGen.single ⟨e, he, Or.inl rfl⟩

theorem lightest_mem (w : Fin m → ℝ) (A : Finset (Fin m)) {e : Fin m}
    (h : MSTUB.lightest w A = some e) : e ∈ A := by
  unfold MSTUB.lightest at h
  split_ifs at h with hA
  · cases h
    exact (Classical.choose_spec (A.exists_min_image w hA)).1

theorem lightest_some (w : Fin m → ℝ) (A : Finset (Fin m)) (hA : A.Nonempty) :
    ∃ e, MSTUB.lightest w A = some e := by
  unfold MSTUB.lightest
  rw [dif_pos hA]
  exact ⟨_, rfl⟩

theorem leaving_sub (ends : Fin m → Fin n × Fin n) (F S : Finset (Fin m)) (u : Fin n) :
    MSTUB.leaving ends F S u ⊆ F := Finset.filter_subset _ _

theorem bseq_succ (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ) (F : Finset (Fin m)) (h : ℕ) :
    MSTUB.bseq ends w F (h + 1) = MSTUB.bseq ends w F h ∪ Finset.univ.filter
      (fun e => ∃ u : Fin n,
        MSTUB.lightest w (MSTUB.leaving ends F (MSTUB.bseq ends w F h) u) = some e) := rfl

theorem bseq_mono (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ) (F : Finset (Fin m)) (h : ℕ) :
    MSTUB.bseq ends w F h ⊆ MSTUB.bseq ends w F (h + 1) := by
  rw [bseq_succ]; exact Finset.subset_union_left

theorem bseq_sub (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ) (F : Finset (Fin m)) (h : ℕ) :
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
      exact leaving_sub ends F _ u (lightest_mem w _ hu)

/-- Crossing: if `u` reaches `c` in `F` but not in `S`, some `F`-edge leaves `u`'s
`S`-component. -/
theorem crossing (ends : Fin m → Fin n × Fin n) (F S : Finset (Fin m)) {u c : Fin n}
    (h : MSTUB.Conn ends F u c) :
    MSTUB.Conn ends S u c ∨ (MSTUB.leaving ends F S u).Nonempty := by
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | tail _ hab ih =>
    rename_i b c'
    rcases ih with hub | hne
    · obtain ⟨e, he, hends⟩ := hab
      by_cases hc : MSTUB.Conn ends S (ends e).1 (ends e).2
      · left
        rcases hends with h1 | h1
        · rw [h1] at hc; exact conn_trans ends S hub hc
        · rw [h1] at hc; exact conn_trans ends S hub (conn_symm ends S hc)
      · right
        refine ⟨e, ?_⟩
        simp only [MSTUB.leaving, Finset.mem_filter]
        refine ⟨he, hc, ?_⟩
        rcases hends with h1 | h1
        · left; rw [h1]; exact hub
        · right; rw [h1]; exact hub
    · exact Or.inr hne

/-- The class of `u` after `h` phases. -/
noncomputable def cls (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) (u : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter (fun x => MSTUB.Conn ends S u x)

def Act (ends : Fin m → Fin n × Fin n) (F S : Finset (Fin m)) (u : Fin n) : Prop :=
  ∃ v : Fin n, ¬ MSTUB.Conn ends S u v ∧ MSTUB.Conn ends F u v

theorem size (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ) (F : Finset (Fin m)) (h : ℕ) :
    ∀ u : Fin n, Act ends F (MSTUB.bseq ends w F h) u →
      2 ^ h ≤ (cls ends (MSTUB.bseq ends w F h) u).card := by
  induction h with
  | zero =>
    intro u _
    simp only [pow_zero]
    exact Finset.card_pos.mpr ⟨u, by simp [cls]; exact Relation.ReflTransGen.refl⟩
  | succ h ih =>
    intro u ⟨v, hnv, hFv⟩
    set S := MSTUB.bseq ends w F h with hSdef
    set S' := MSTUB.bseq ends w F (h + 1) with hS'def
    have hSS' : S ⊆ S' := bseq_mono ends w F h
    have hnv0 : ¬ MSTUB.Conn ends S u v := fun hc => hnv (conn_mono ends hSS' hc)
    have hne : (MSTUB.leaving ends F S u).Nonempty := by
      rcases crossing ends F S hFv with hc | hne
      · exact absurd hc hnv0
      · exact hne
    obtain ⟨e, he⟩ := lightest_some w _ hne
    have heL := lightest_mem w _ he
    have heS' : e ∈ S' := by
      rw [hS'def, bseq_succ]
      apply Finset.mem_union_right
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨u, he⟩
    simp only [MSTUB.leaving, Finset.mem_filter] at heL
    obtain ⟨heF, hnab, hua⟩ := heL
    -- `a` is the end on `u`'s side, `b` the other one
    obtain ⟨a, b, hab, hnab', hua', hFab⟩ : ∃ a b : Fin n, MSTUB.Conn ends S' a b ∧
        ¬ MSTUB.Conn ends S a b ∧ MSTUB.Conn ends S u a ∧ MSTUB.Conn ends F a b := by
      rcases hua with h1 | h1
      · exact ⟨_, _, conn_edge ends heS', hnab, h1, conn_edge ends heF⟩
      · exact ⟨_, _, conn_symm ends S' (conn_edge ends heS'),
          fun hc => hnab (conn_symm ends S hc), h1, conn_symm ends F (conn_edge ends heF)⟩
    have hsubF : S ⊆ F := bseq_sub ends w F h
    have hub : ¬ MSTUB.Conn ends S u b := fun hc =>
      hnab' (conn_trans ends S (conn_symm ends S hua') hc)
    have hActU : Act ends F S u := ⟨v, hnv0, hFv⟩
    have hActB : Act ends F S b := ⟨u, fun hc => hub (conn_symm ends S hc),
      conn_symm ends F (conn_trans ends F (conn_mono ends hsubF hua') hFab)⟩
    have h1 := ih u hActU
    have h2 := ih b hActB
    have hdisj : Disjoint (cls ends S u) (cls ends S b) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
      exact hub (conn_trans ends S hx (conn_symm ends S hx'))
    have hsub : cls ends S u ∪ cls ends S b ⊆ cls ends S' u := by
      intro x hx
      simp only [cls, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hub' : MSTUB.Conn ends S' u b :=
        conn_trans ends S' (conn_mono ends hSS' hua') hab
      rcases hx with hx | hx
      · exact conn_mono ends hSS' hx
      · exact conn_trans ends S' hub' (conn_mono ends hSS' hx)
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at this
    rw [pow_succ]
    omega

end MSTUB.BLevAux

open MSTUB.BLevAux in
theorem CGSol.S_MSTUB_bseq_levels.solution {n m : ℕ} (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ)
    (F : Finset (Fin m)) :
    (∀ h : ℕ, MSTUB.bseq ends w F h ⊆ F) ∧
    (∀ (h : ℕ) (g : Fin n → ℕ),
      (∀ u v : Fin n, g u = g v ↔ MSTUB.Conn ends (MSTUB.bseq ends w F h) u v) →
      ((Finset.univ.filter (fun u : Fin n => ∃ v : Fin n,
          ¬ MSTUB.Conn ends (MSTUB.bseq ends w F h) u v ∧ MSTUB.Conn ends F u v)).image g).card
        * 2 ^ h ≤ n) ∧
    (∀ u v : Fin n, MSTUB.Conn ends F u v → MSTUB.Conn ends (MSTUB.bseq ends w F n) u v) := by
  refine ⟨bseq_sub ends w F, ?_, ?_⟩
  · intro h g hg
    set A := Finset.univ.filter (fun u : Fin n => ∃ v : Fin n,
          ¬ MSTUB.Conn ends (MSTUB.bseq ends w F h) u v ∧ MSTUB.Conn ends F u v)
    have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := Finset.univ.image g) (f := g) (fun x _ => Finset.mem_image_of_mem g (Finset.mem_univ x))
    rw [Finset.card_univ, Fintype.card_fin] at hfib
    have hle : ∑ y ∈ A.image g, (Finset.univ.filter (fun a : Fin n => g a = y)).card ≤ n := by
      refine le_trans (Finset.sum_le_sum_of_subset
        (Finset.image_subset_image (Finset.subset_univ _))) ?_
      exact hfib.symm.le
    have hge : (A.image g).card • 2 ^ h ≤
        ∑ y ∈ A.image g, (Finset.univ.filter (fun a : Fin n => g a = y)).card := by
      apply Finset.card_nsmul_le_sum
      intro y hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hcls : Finset.univ.filter (fun a : Fin n => g a = g u) =
          cls ends (MSTUB.bseq ends w F h) u := by
        ext x
        simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hg]
        exact ⟨conn_symm ends _, conn_symm ends _⟩
      rw [hcls]
      exact size ends w F h u hu
    rw [smul_eq_mul] at hge
    omega
  · intro u v huv
    by_contra hc
    have := size ends w F n u ⟨v, hc, huv⟩
    have h2 : (cls ends (MSTUB.bseq ends w F n) u).card ≤ n := by
      calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by simp
    have h3 := Nat.lt_two_pow_self (n := n)
    omega
