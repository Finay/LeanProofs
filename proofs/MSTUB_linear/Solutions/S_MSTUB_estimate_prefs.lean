import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Definitions.Def_MSTUB_Rounds
import Definitions.Def_MSTUB_Cert
import Definitions.Def_MSTUB_Boruvka
import Definitions.Def_MSTUB_OTreeMonad
import Theorems.Thm_MSTUB_pref_patterns
import Theorems.Thm_MSTUB_distinguishing_set
import Theorems.Thm_MSTUB_komlos
import Theorems.Thm_MSTUB_log_choose_le

open Classical

namespace MSTUB.EPAux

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

/-- On a forest, `F_{≤ x}` connects two `F`-connected vertices iff every edge of their
`F`-path weighs at most `x`. -/
theorem conn_filter_iff {F : Finset (Fin m)} (hF : MSTUB.IsForest ends F)
    (w : Fin m → ℝ) (x : ℝ) {u v : Fin n} (huv : MSTUB.Conn ends F u v) :
    MSTUB.Conn ends (F.filter (fun f => w f ≤ x)) u v ↔
      ∀ f, MSTUB.OnPath ends F u v f → w f ≤ x := by
  constructor
  · intro h f ⟨_, _, hn⟩
    by_contra hlt
    refine hn (conn_mono (fun g hg => ?_) h)
    rw [Finset.mem_filter] at hg
    exact Finset.mem_erase.mpr ⟨fun hgf => hlt (by rw [← hgf]; exact hg.2), hg.1⟩
  · intro h
    by_contra hn
    obtain ⟨f, hfL, hfn⟩ := cut hF (Finset.filter_subset _ _) huv hn
    have hfF : f ∈ F := leaving_sub _ _ u hfL
    exact not_mem_of_leaving hfL (Finset.mem_filter.mpr ⟨hfF, h f ⟨hfF, huv, hfn⟩⟩)

/-- The query of one preferred action, given the path-maximum answer `ro` for its ends. -/
noncomputable def qtree {k p : ℕ} (ends : Fin k → Fin p × Fin p) (σ : Fin p → Option (Fin k))
    (F : Finset (Fin k)) (e : Fin k) (ro : Option (Fin k)) : MSTUB.DTree k Bool :=
  match σ (ends e).1, σ (ends e).2 with
  | some a, some b =>
      if MSTUB.other ends (ends e).1 a = MSTUB.other ends (ends e).2 b then .leaf true
      else if MSTUB.Conn ends F (ends e).1 (ends e).2 then
        match ro with
        | none => .leaf true
        | some e' => .cmp a e' (.cmp b e' (.leaf false) (.leaf true)) (.leaf true)
      else .leaf false
  | _, _ => .leaf true

theorem qtree_spec {k p : ℕ} {ends : Fin k → Fin p × Fin p} {σ : Fin p → Option (Fin k)}
    {F : Finset (Fin k)} (hF : MSTUB.IsForest ends F) (w : Fin k → ℝ) (e : Fin k)
    (ro : Option (Fin k))
    (hro : (ro = none ↔ ∀ f, ¬ MSTUB.OnPath ends F (ends e).1 (ends e).2 f) ∧
      ∀ e', ro = some e' → MSTUB.OnPath ends F (ends e).1 (ends e).2 e' ∧
        ∀ f, MSTUB.OnPath ends F (ends e).1 (ends e).2 f → w f ≤ w e') :
    (qtree ends σ F e ro).eval w = MSTUB.pref ends w σ F e ∧
      (qtree ends σ F e ro).cost w ≤ 2 := by
  unfold qtree MSTUB.pref MSTUB.PrefFind
  rcases ha : σ (ends e).1 with _ | a <;> rcases hb : σ (ends e).2 with _ | b
  · simp [MSTUB.DTree.eval, MSTUB.DTree.cost]
  · simp [MSTUB.DTree.eval, MSTUB.DTree.cost]
  · simp [MSTUB.DTree.eval, MSTUB.DTree.cost]
  simp only []
  by_cases ho : MSTUB.other ends (ends e).1 a = MSTUB.other ends (ends e).2 b
  · simp [ho, MSTUB.DTree.eval, MSTUB.DTree.cost]
  by_cases hc : MSTUB.Conn ends F (ends e).1 (ends e).2
  swap
  · have : ¬ MSTUB.Conn ends (F.filter (fun f => w f ≤ max (w a) (w b))) (ends e).1 (ends e).2 :=
      fun h => hc (conn_mono (Finset.filter_subset _ _) h)
    have hP : (MSTUB.other ends (ends e).1 a = MSTUB.other ends (ends e).2 b ∨
        MSTUB.Conn ends (F.filter (fun f => w f ≤ max (w a) (w b))) (ends e).1 (ends e).2)
        ↔ False := ⟨fun h => h.elim ho this, False.elim⟩
    simp only [hP]
    simp [ho, hc, MSTUB.DTree.eval, MSTUB.DTree.cost]
  rcases hr : ro with _ | e'
  · have hall := hro.1.mp hr
    have := (conn_filter_iff hF w (max (w a) (w b)) hc).mpr (fun f hf => absurd hf (hall f))
    have hP : (MSTUB.other ends (ends e).1 a = MSTUB.other ends (ends e).2 b ∨
        MSTUB.Conn ends (F.filter (fun f => w f ≤ max (w a) (w b))) (ends e).1 (ends e).2)
        ↔ True := ⟨fun _ => trivial, fun _ => Or.inr this⟩
    simp only [hP]
    simp [ho, hc, MSTUB.DTree.eval, MSTUB.DTree.cost]
  · obtain ⟨hon, hmax⟩ := hro.2 e' hr
    have key : MSTUB.Conn ends (F.filter (fun f => w f ≤ max (w a) (w b))) (ends e).1 (ends e).2
        ↔ w e' ≤ max (w a) (w b) := by
      rw [conn_filter_iff hF w _ hc]
      exact ⟨fun h => h e' hon, fun h f hf => (hmax f hf).trans h⟩
    have hP : (MSTUB.other ends (ends e).1 a = MSTUB.other ends (ends e).2 b ∨
        MSTUB.Conn ends (F.filter (fun f => w f ≤ max (w a) (w b))) (ends e).1 (ends e).2)
        ↔ w e' ≤ max (w a) (w b) :=
      ⟨fun h => h.elim (fun h' => absurd h' ho) key.mp, fun h => Or.inr (key.mpr h)⟩
    simp only [hP]
    by_cases h1 : w a < w e'
    · by_cases h2 : w b < w e'
      · have hx : ¬ w e' ≤ max (w a) (w b) := by rw [not_le, max_lt_iff]; exact ⟨h1, h2⟩
        simp only [hx]
        simp [ho, hc, h1, h2, MSTUB.DTree.eval, MSTUB.DTree.cost]
      · have hx : w e' ≤ max (w a) (w b) := le_max_of_le_right (not_lt.mp h2)
        simp only [hx]
        simp [ho, hc, h1, h2, MSTUB.DTree.eval, MSTUB.DTree.cost]
    · have hx : w e' ≤ max (w a) (w b) := le_max_of_le_left (not_lt.mp h1)
      simp only [hx]
      simp [ho, hc, h1, MSTUB.DTree.eval, MSTUB.DTree.cost]

/-- Run the queries `Q j` for `j ∈ l` in order, recording the answers. -/
noncomputable def goL {k q : ℕ} (Q : Fin q → MSTUB.DTree k Bool) :
    List (Fin q) → (Fin q → Bool) → MSTUB.DTree k (Fin q → Bool)
  | [], acc => .leaf acc
  | j :: js, acc => (Q j).bind (fun b => goL Q js (Function.update acc j b))

theorem goL_eval {k q : ℕ} (Q : Fin q → MSTUB.DTree k Bool) (w : Fin k → ℝ) :
    ∀ (l : List (Fin q)) (acc : Fin q → Bool) (j : Fin q),
      (goL Q l acc).eval w j = if j ∈ l then (Q j).eval w else acc j
  | [], acc, j => by simp [goL]
  | j' :: js, acc, j => by
    simp only [goL, MSTUB.DTree.eval_bind, goL_eval Q w js, List.mem_cons]
    by_cases h1 : j ∈ js
    · simp [h1]
    · by_cases h2 : j = j'
      · subst h2; simp [h1]
      · simp [h1, h2]

theorem goL_cost {k q : ℕ} (Q : Fin q → MSTUB.DTree k Bool) (w : Fin k → ℝ) (c : ℕ)
    (hc : ∀ j, (Q j).cost w ≤ c) :
    ∀ (l : List (Fin q)) (acc : Fin q → Bool), (goL Q l acc).cost w ≤ c * l.length
  | [], acc => by simp [goL]
  | j :: js, acc => by
    simp only [goL, MSTUB.DTree.cost_bind, List.length_cons]
    have h1 := hc j
    have h2 := goL_cost Q w c hc js (Function.update acc j ((Q j).eval w))
    rw [Nat.mul_succ]; omega

end MSTUB.EPAux

open MSTUB.EPAux in
theorem CGSol.S_MSTUB_estimate_prefs.solution : ∃ C : ℝ, ∀ (p k t : ℕ), 0 < t → ∀ (ends : Fin k → Fin p × Fin p)
    (σ : Fin p → Option (Fin k)), MSTUB.IsSpokes ends σ →
    ∀ F : Finset (Fin k), MSTUB.IsForest ends F → ∀ A : Finset (Fin k),
    ∃ T : MSTUB.DTree k (Fin k → Bool), ∀ w : Fin k → ℝ, Function.Injective w →
      (A.filter (fun e => T.eval w e ≠ MSTUB.pref ends w σ F e)).card * t ≤ A.card ∧
      (T.cost w : ℝ) ≤ C * (p + t * Real.sqrt (A.card * p) + t) := by
  obtain ⟨C0, hK⟩ := MSTUB.komlos
  refine ⟨8 * ((C0 : ℝ) + 2), ?_⟩
  intro p k t ht ends σ hσ F hF A
  set Fam : Finset (Fin A.card → Bool) := Finset.univ.filter (fun v =>
    ∃ w : Fin k → ℝ, Function.Injective w ∧
      ∀ i, v i = MSTUB.pref ends w σ F (A.equivFin.symm i).1) with hFam
  -- size of the family
  have hcard : Fam.card ≤ (2 * p + A.card).choose A.card := by
    have hpp := MSTUB.pref_patterns ends σ hσ F hF A
    let g : (Fin A.card → Bool) → (A → Bool) := fun v x => v (A.equivFin x)
    have ginj : Function.Injective g := fun v v' h => funext fun i => by
      simpa [g] using congrFun h (A.equivFin.symm i)
    rw [← Finset.card_image_of_injective Fam ginj, ← Set.ncard_coe_finset]
    refine le_trans (Set.ncard_le_ncard ?_) hpp
    intro a ha
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha
    obtain ⟨v, hv, rfl⟩ := ha
    rw [hFam, Finset.mem_filter] at hv
    obtain ⟨_, w', hw', hv'⟩ := hv
    exact ⟨w', hw', fun x => by simp [g, hv']⟩
  have hL : Real.log Fam.card ≤ 4 * Real.sqrt (A.card * p) := by
    have hs0 := Real.sqrt_nonneg ((A.card : ℝ) * p)
    by_cases hF0 : Fam.card = 0
    · simp [hF0]; positivity
    have hle : Real.log Fam.card ≤ Real.log ((2 * p + A.card).choose A.card : ℕ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hcard)
    rcases Nat.eq_zero_or_pos A.card with hM | hM
    · have h1 : (2 * p + A.card).choose A.card = 1 := by rw [hM]; simp
      rw [h1] at hle; simp at hle; linarith
    rcases Nat.eq_zero_or_pos p with hp | hp
    · have h1 : (2 * p + A.card).choose A.card = 1 := by rw [hp]; simp
      rw [h1] at hle; simp at hle; linarith
    have hlc := MSTUB.log_choose_le A.card (2 * p) hM (by omega)
    push_cast at hlc
    have hs1 := Real.sqrt_nonneg ((2 * (p : ℝ)) * A.card)
    have e1 := Real.sq_sqrt (show (0:ℝ) ≤ (2 * (p : ℝ)) * A.card by positivity)
    have e2 := Real.sq_sqrt (show (0:ℝ) ≤ (A.card : ℝ) * p by positivity)
    have h4 : Real.sqrt ((2 * (p : ℝ)) * A.card) ≤ 2 * Real.sqrt (A.card * p) := by
      nlinarith
    linarith
  obtain ⟨S, hScard, hSdist⟩ := MSTUB.distinguishing_set A.card t ht Fam
  let sE : Fin S.card → Fin k := fun j => (A.equivFin.symm (S.equivFin.symm j).1).1
  obtain ⟨T0, hT0⟩ := hK p k S.card ends F hF (fun j => ends (sE j))
  let out : (Fin S.card → Bool) → Fin k → Bool := fun ans =>
    if h : ∃ v ∈ Fam, ∀ j, v (S.equivFin.symm j).1 = ans j then
      fun e => if he : e ∈ A then (Classical.choose h) (A.equivFin ⟨e, he⟩) else true
    else fun _ => true
  refine ⟨T0.bind (fun r => (goL (fun j => qtree ends σ F (sE j) (r j)) (List.finRange S.card)
    (fun _ => true)).bind (fun ans => .leaf (out ans))), ?_⟩
  intro w hw
  obtain ⟨hcost0, hspec⟩ := hT0 w hw
  have hq : ∀ j, (qtree ends σ F (sE j) (T0.eval w j)).eval w = MSTUB.pref ends w σ F (sE j) ∧
      (qtree ends σ F (sE j) (T0.eval w j)).cost w ≤ 2 :=
    fun j => qtree_spec hF w (sE j) (T0.eval w j) (hspec j)
  constructor
  · -- errors
    set ans : Fin S.card → Bool := fun j => MSTUB.pref ends w σ F (sE j) with hans
    have hev : (T0.bind (fun r => (goL (fun j => qtree ends σ F (sE j) (r j))
        (List.finRange S.card) (fun _ => true)).bind (fun ans => .leaf (out ans)))).eval w
        = out ans := by
      simp only [MSTUB.DTree.eval_bind, MSTUB.DTree.eval_leaf]
      congr 1
      funext j
      rw [goL_eval]
      simp [(hq j).1, hans]
    rw [hev]
    set vw : Fin A.card → Bool := fun i => MSTUB.pref ends w σ F (A.equivFin.symm i).1 with hvwd
    have hvw : vw ∈ Fam := by
      rw [hFam, Finset.mem_filter]; exact ⟨Finset.mem_univ _, w, hw, fun i => rfl⟩
    have hex : ∃ v ∈ Fam, ∀ j, v (S.equivFin.symm j).1 = ans j := ⟨vw, hvw, fun j => rfl⟩
    obtain ⟨hv0, hv0a⟩ := Classical.choose_spec hex
    set v0 := Classical.choose hex
    have hagree : ∀ i ∈ S, v0 i = vw i := by
      intro i hi
      have := hv0a (S.equivFin ⟨i, hi⟩)
      simpa [ans, sE, vw] using this
    have hd := hSdist v0 hv0 vw hvw hagree
    refine le_trans (Nat.mul_le_mul_right t ?_) hd
    let emb : Fin A.card ↪ Fin k := ⟨fun i => (A.equivFin.symm i).1, fun i j h =>
      A.equivFin.symm.injective (Subtype.ext h)⟩
    rw [← Finset.card_map emb]
    apply Finset.card_le_card
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨heA, hne⟩ := he
    rw [Finset.mem_map]
    refine ⟨A.equivFin ⟨e, heA⟩, ?_, by
      show (A.equivFin.symm (A.equivFin ⟨e, heA⟩)).1 = e
      simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [out, dif_pos hex, dif_pos heA] at hne
    simpa [vw] using hne
  · -- cost
    have hc : (T0.bind (fun r => (goL (fun j => qtree ends σ F (sE j) (r j))
        (List.finRange S.card) (fun _ => true)).bind (fun ans => .leaf (out ans)))).cost w
        ≤ C0 * (p + S.card) + 2 * S.card := by
      simp only [MSTUB.DTree.cost_bind, MSTUB.DTree.cost_leaf, add_zero]
      have := goL_cost (fun j => qtree ends σ F (sE j) (T0.eval w j)) w 2 (fun j => (hq j).2)
        (List.finRange S.card) (fun _ => true)
      rw [List.length_finRange] at this
      omega
    have hc' : (( (T0.bind (fun r => (goL (fun j => qtree ends σ F (sE j) (r j))
        (List.finRange S.card) (fun _ => true)).bind (fun ans => .leaf (out ans)))).cost w : ℕ) : ℝ)
        ≤ C0 * (p + S.card) + 2 * S.card := by exact_mod_cast hc
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hs0 := Real.sqrt_nonneg ((A.card : ℝ) * p)
    have hSq : (S.card : ℝ) ≤ 8 * t * Real.sqrt (A.card * p) + 3 * t := by
      have : (2 * t : ℝ) * (Real.log Fam.card + 1) ≤ 2 * t * (4 * Real.sqrt (A.card * p) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    have hC0 : (0 : ℝ) ≤ C0 := by positivity
    have h1 : ((C0 : ℝ) + 2) * S.card ≤ (C0 + 2) * (8 * t * Real.sqrt (A.card * p) + 3 * t) :=
      mul_le_mul_of_nonneg_left hSq (by positivity)
    have hp0 : (0 : ℝ) ≤ p := by positivity
    have ht0 : (0 : ℝ) ≤ t := by positivity
    nlinarith [mul_nonneg hC0 hp0, mul_nonneg hC0 ht0, mul_nonneg (mul_nonneg hC0 ht0) hs0,
      mul_nonneg ht0 hs0]
