import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators
import Definitions.Def_MSTUB_Defs
import Definitions.Def_MSTUB_OTreeMonad
import Theorems.Thm_MSTUB_select_linear

open Classical

namespace MSTUB.SelRej

variable {m n : ℕ}

/-- `e` is admissible: no spoke in its record is heavier. -/
def Adm (w : Fin m → ℝ) (rec : Fin m → List (Fin m)) (e : Fin m) : Prop := ∀ s ∈ rec e, w s ≤ w e

/-- Cost of a failed test of `e`. -/
noncomputable def fcost (w : Fin m → ℝ) (rec : Fin m → List (Fin m)) (e : Fin m) : ℕ :=
  (rec e).findIdx (fun s => decide (w e < w s)) + 1

/-- Admissibility test of `e` against the spokes `l`, stopping at the first heavier spoke. -/
def testL (e : Fin m) : List (Fin m) → MSTUB.DTree m Bool
  | [] => .leaf true
  | s :: l => .cmp e s (.leaf false) (testL e l)

theorem testL_spec (w : Fin m → ℝ) (e : Fin m) (l : List (Fin m)) :
    ((testL e l).eval w = true ↔ ∀ s ∈ l, w s ≤ w e) ∧
    ((∀ s ∈ l, w s ≤ w e) → (testL e l).cost w ≤ l.length) ∧
    (¬ (∀ s ∈ l, w s ≤ w e) →
      (testL e l).cost w = l.findIdx (fun s => decide (w e < w s)) + 1) := by
  induction l with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · simp [testL, MSTUB.DTree.eval]
    · intro _; simp [testL, MSTUB.DTree.cost]
    · intro h; exact absurd (fun s hs => absurd hs List.not_mem_nil) h
  | cons s l ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    by_cases hlt : w e < w s
    · have hev : (testL e (s :: l)).eval w = false := by
        simp only [testL, MSTUB.DTree.eval, if_pos hlt]
      have hco : (testL e (s :: l)).cost w = 1 := by
        simp only [testL, MSTUB.DTree.cost, if_pos hlt]
      refine ⟨?_, ?_, ?_⟩
      · rw [hev]
        constructor
        · intro h; exact absurd h (by decide)
        · intro h; exact absurd (h s List.mem_cons_self) (not_le.2 hlt)
      · intro h; exact absurd (h s List.mem_cons_self) (not_le.2 hlt)
      · intro _; rw [hco, List.findIdx_cons]; simp [hlt]
    · have hle : w s ≤ w e := le_of_not_gt hlt
      have hev : (testL e (s :: l)).eval w = (testL e l).eval w := by
        simp only [testL, MSTUB.DTree.eval, if_neg hlt]
      have hco : (testL e (s :: l)).cost w = (testL e l).cost w + 1 := by
        simp only [testL, MSTUB.DTree.cost, if_neg hlt]
      refine ⟨?_, ?_, ?_⟩
      · rw [hev, ih1]
        constructor
        · intro h x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hle
          · exact h x hx
        · intro h x hx; exact h x (List.mem_cons_of_mem s hx)
      · intro h
        have := ih2 (fun x hx => h x (List.mem_cons_of_mem s hx))
        rw [hco, List.length_cons]; omega
      · intro h
        have h' : ¬ ∀ x ∈ l, w x ≤ w e := by
          intro h2; apply h; intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hle
          · exact h2 x hx
        rw [hco, ih3 h', List.findIdx_cons]; simp [hlt]

/-- Test `e`: `true` iff admissible. -/
def test (rec : Fin m → List (Fin m)) (e : Fin m) : MSTUB.DTree m Bool := testL e (rec e)

theorem test_spec (w : Fin m → ℝ) (rec : Fin m → List (Fin m)) (e : Fin m) :
    ((test rec e).eval w = true ↔ Adm w rec e) ∧
    (Adm w rec e → (test rec e).cost w ≤ (rec e).length) ∧
    (¬ Adm w rec e → (test rec e).cost w = fcost w rec e) := testL_spec w e (rec e)

/-- Scan a list of edges, testing those whose group has not passed yet (and not failed
before), until `k` groups have passed. State: (passed groups, failed edges). -/
noncomputable def scan (g : Fin m → Fin n) (rec : Fin m → List (Fin m)) (k : ℕ) :
    List (Fin m) → Finset (Fin n) × Finset (Fin m) → MSTUB.DTree m (Finset (Fin n) × Finset (Fin m))
  | [], st => .leaf st
  | e :: l, st =>
    if k ≤ st.1.card ∨ g e ∈ st.1 ∨ e ∈ st.2 then scan g rec k l st
    else (test rec e).bind (fun b =>
      if b then scan g rec k l (insert (g e) st.1, st.2) else scan g rec k l (st.1, insert e st.2))

theorem scan_spec (g : Fin m → Fin n) (rec : Fin m → List (Fin m)) (k L : ℕ) (w : Fin m → ℝ)
    (l : List (Fin m)) (hL : ∀ e ∈ l, (rec e).length ≤ L) :
    ∀ (P : Finset (Fin n)) (Fl : Finset (Fin m)),
      let out := (scan g rec k l (P, Fl)).eval w
      P ⊆ out.1 ∧ Fl ⊆ out.2 ∧
      (∀ e ∈ out.2, e ∈ Fl ∨ (e ∈ l ∧ ¬ Adm w rec e)) ∧
      (∀ γ ∈ out.1, γ ∈ P ∨ ∃ e ∈ l, g e = γ ∧ Adm w rec e ∧ e ∉ Fl) ∧
      (P.card ≤ k → out.1.card ≤ k) ∧
      (out.1.card < k → ∀ e ∈ l, e ∉ out.2 → g e ∈ out.1) ∧
      (scan g rec k l (P, Fl)).cost w + L * P.card ≤
        L * out.1.card + ∑ e ∈ out.2 \ Fl, fcost w rec e := by
  induction l with
  | nil =>
    intro P Fl
    simp [scan, MSTUB.DTree.eval, MSTUB.DTree.cost]
  | cons e l ih =>
    intro P Fl
    have hL' : ∀ e ∈ l, (rec e).length ≤ L := fun x hx => hL x (List.mem_cons_of_mem e hx)
    have ih := ih hL'
    by_cases hskip : k ≤ P.card ∨ g e ∈ P ∨ e ∈ Fl
    · simp only [scan, if_pos hskip]
      obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih P Fl
      refine ⟨i1, i2, ?_, ?_, i5, ?_, i7⟩
      · intro x hx
        rcases i3 x hx with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨List.mem_cons_of_mem e h1, h2⟩
      · intro γ hγ
        rcases i4 γ hγ with h | ⟨x, hx, h1, h2, h3⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, List.mem_cons_of_mem e hx, h1, h2, h3⟩
      · intro hlt x hx hxo
        rcases List.mem_cons.1 hx with rfl | hx
        · rcases hskip with h | h | h
          · exact absurd (lt_of_lt_of_le hlt (le_trans h (Finset.card_le_card i1))) (lt_irrefl _)
          · exact i1 h
          · exact absurd (i2 h) hxo
        · exact i6 hlt x hx hxo
    · simp only [scan, if_neg hskip]
      push_neg at hskip
      obtain ⟨hPk, hgP, heFl⟩ := hskip
      obtain ⟨t1, t2, t3⟩ := test_spec w rec e
      by_cases hadm : Adm w rec e
      · have hb : (test rec e).eval w = true := t1.2 hadm
        simp only [MSTUB.DTree.eval_bind, MSTUB.DTree.cost_bind, hb, if_true]
        obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih (insert (g e) P) Fl
        have hcard : (insert (g e) P).card = P.card + 1 := Finset.card_insert_of_notMem hgP
        refine ⟨(Finset.subset_insert _ _).trans i1, i2, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases i3 x hx with h | ⟨h1, h2⟩
          · exact Or.inl h
          · exact Or.inr ⟨List.mem_cons_of_mem e h1, h2⟩
        · intro γ hγ
          rcases i4 γ hγ with h | ⟨x, hx, h1, h2, h3⟩
          · rcases Finset.mem_insert.1 h with rfl | h
            · exact Or.inr ⟨e, List.mem_cons_self, rfl, hadm, heFl⟩
            · exact Or.inl h
          · exact Or.inr ⟨x, List.mem_cons_of_mem e hx, h1, h2, h3⟩
        · intro _; apply i5; rw [hcard]; omega
        · intro hlt x hx hxo
          rcases List.mem_cons.1 hx with rfl | hx
          · exact i1 (Finset.mem_insert_self _ _)
          · exact i6 hlt x hx hxo
        · have := t2 hadm
          have hLe := hL e List.mem_cons_self
          rw [hcard] at i7
          nlinarith
      · have hb : (test rec e).eval w = false := by
          cases h : (test rec e).eval w
          · rfl
          · exact absurd (t1.1 h) hadm
        simp only [MSTUB.DTree.eval_bind, MSTUB.DTree.cost_bind, hb]
        simp only [Bool.false_eq_true, if_false]
        obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih P (insert e Fl)
        refine ⟨i1, (Finset.subset_insert _ _).trans i2, ?_, ?_, i5, ?_, ?_⟩
        · intro x hx
          rcases i3 x hx with h | ⟨h1, h2⟩
          · rcases Finset.mem_insert.1 h with rfl | h
            · exact Or.inr ⟨List.mem_cons_self, hadm⟩
            · exact Or.inl h
          · exact Or.inr ⟨List.mem_cons_of_mem e h1, h2⟩
        · intro γ hγ
          rcases i4 γ hγ with h | ⟨x, hx, h1, h2, h3⟩
          · exact Or.inl h
          · exact Or.inr ⟨x, List.mem_cons_of_mem e hx, h1, h2,
              fun h => h3 (Finset.mem_insert_of_mem h)⟩
        · intro hlt x hx hxo
          rcases List.mem_cons.1 hx with rfl | hx
          · exact absurd (i2 (Finset.mem_insert_self _ _)) hxo
          · exact i6 hlt x hx hxo
        · have hc := t3 hadm
          set out := (scan g rec k l (P, insert e Fl)).eval w
          have heo : e ∈ out.2 := i2 (Finset.mem_insert_self _ _)
          have hsplit : out.2 \ Fl = insert e (out.2 \ insert e Fl) := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨h1, h2⟩
              by_cases hx : x = e
              · exact Or.inl hx
              · exact Or.inr ⟨h1, fun h => h.elim hx h2⟩
            · rintro (rfl | ⟨h1, h2⟩)
              · exact ⟨heo, heFl⟩
              · exact ⟨h1, fun h => h2 (Or.inr h)⟩
          have hnot : e ∉ out.2 \ insert e Fl := by simp
          rw [hsplit, Finset.sum_insert hnot, hc]
          omega

/-- The output specification for input `E` and quota `k`. -/
def Spec (g : Fin m → Fin n) (rec : Fin m → List (Fin m)) (w : Fin m → ℝ) (E : Finset (Fin m))
    (k : ℕ) (out : Finset (Fin m) × Finset (Fin m)) : Prop :=
  out.1 ⊆ E ∧ (∀ s ∈ out.1, Adm w rec s) ∧ Set.InjOn g ↑out.1 ∧ out.1.card ≤ k ∧
  out.2 ⊆ E ∧ (∀ e ∈ out.2, ¬ Adm w rec e) ∧
  (∀ e ∈ E, e ∉ out.2 →
    (∃ s ∈ out.1, g s = g e ∧ w s ≤ w e) ∨ (out.1.card = k ∧ ∀ s ∈ out.1, w s ≤ w e))

/-- If at least `k` groups have an admissible edge in `E`, a correct output selects `k` edges. -/
theorem full_card {g : Fin m → Fin n} {rec : Fin m → List (Fin m)} {w : Fin m → ℝ}
    {E : Finset (Fin m)} {k : ℕ} {out : Finset (Fin m) × Finset (Fin m)}
    (h : Spec g rec w E k out) (Γ : Finset (Fin n))
    (hΓ : ∀ γ ∈ Γ, ∃ e ∈ E, g e = γ ∧ Adm w rec e) (hk : k ≤ Γ.card) : out.1.card = k := by
  obtain ⟨-, -, -, h4, -, h6, h7⟩ := h
  by_contra hne
  have hlt : out.1.card < k := lt_of_le_of_ne h4 hne
  have hsub : Γ ⊆ out.1.image g := by
    intro γ hγ
    obtain ⟨e, he, hge, hadm⟩ := hΓ γ hγ
    have heo : e ∉ out.2 := fun h => h6 e h hadm
    rcases h7 e he heo with ⟨s, hs, hgs, -⟩ | ⟨hc, -⟩
    · exact Finset.mem_image.2 ⟨s, hs, hgs.trans hge⟩
    · exact absurd hc hne
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  omega

/-- Run a quota-1 search for each group in the list and collect the results. -/
noncomputable def groupsT (sub : Fin n → MSTUB.DTree m (Finset (Fin m) × Finset (Fin m))) :
    List (Fin n) → MSTUB.DTree m (Finset (Fin m) × Finset (Fin m))
  | [] => .leaf (∅, ∅)
  | γ :: l => (sub γ).bind (fun r1 => (groupsT sub l).bind
      (fun r2 => .leaf (r1.1 ∪ r2.1, r1.2 ∪ r2.2)))

theorem groups_spec (g : Fin m → Fin n) (rec : Fin m → List (Fin m)) (w : Fin m → ℝ) (A L : ℕ)
    (G : Fin n → Finset (Fin m)) (hG : ∀ γ, ∀ e ∈ G γ, g e = γ)
    (sub : Fin n → MSTUB.DTree m (Finset (Fin m) × Finset (Fin m))) (l : List (Fin n))
    (hl : l.Nodup)
    (hsub : ∀ γ ∈ l, Spec g rec w (G γ) 1 ((sub γ).eval w) ∧
      (sub γ).cost w ≤ A * (G γ).card + L * 1 * (Nat.clog 2 (G γ).card + 1) +
        ∑ e ∈ ((sub γ).eval w).2, fcost w rec e) :
    let out := (groupsT sub l).eval w
    (∀ s ∈ out.1, g s ∈ l ∧ s ∈ G (g s)) ∧ (∀ s ∈ out.1, Adm w rec s) ∧
    Set.InjOn g ↑out.1 ∧ out.1.card ≤ l.length ∧
    (∀ e ∈ out.2, g e ∈ l ∧ e ∈ G (g e) ∧ ¬ Adm w rec e) ∧
    (∀ γ ∈ l, ∀ e ∈ G γ, e ∉ out.2 → ∃ s ∈ out.1, g s = γ ∧ w s ≤ w e) ∧
    (groupsT sub l).cost w ≤
      (l.map (fun γ => A * (G γ).card + L * (Nat.clog 2 (G γ).card + 1))).sum +
        ∑ e ∈ out.2, fcost w rec e := by
  induction l with
  | nil => simp [groupsT, MSTUB.DTree.eval, MSTUB.DTree.cost]
  | cons γ l ih =>
    have hl' : l.Nodup := (List.nodup_cons.1 hl).2
    have hγl : γ ∉ l := (List.nodup_cons.1 hl).1
    obtain ⟨j1, j2, j3, j4, j5, j6, j7⟩ :=
      ih hl' (fun δ hδ => hsub δ (List.mem_cons_of_mem γ hδ))
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, ac⟩ := hsub γ List.mem_cons_self
    set r1 := (sub γ).eval w with hr1
    set r2 := (groupsT sub l).eval w with hr2
    have hev : (groupsT sub (γ :: l)).eval w = (r1.1 ∪ r2.1, r1.2 ∪ r2.2) := by
      simp only [groupsT, MSTUB.DTree.eval_bind, MSTUB.DTree.eval_leaf, hr1, hr2]
    have hco : (groupsT sub (γ :: l)).cost w = (sub γ).cost w + (groupsT sub l).cost w := by
      simp only [groupsT, MSTUB.DTree.cost_bind, MSTUB.DTree.cost_leaf, add_zero, hr1]
    have hg1 : ∀ s ∈ r1.1, g s = γ := fun s hs => hG γ s (a1 hs)
    have hdisj : Disjoint r1.2 r2.2 := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      have := hG γ e (a5 he1)
      exact hγl (this ▸ (j5 e he2).1)
    simp only [hev, hco]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s hs
      rcases Finset.mem_union.1 hs with hs | hs
      · rw [hg1 s hs]; exact ⟨List.mem_cons_self, a1 hs⟩
      · exact ⟨List.mem_cons_of_mem γ (j1 s hs).1, (j1 s hs).2⟩
    · intro s hs
      rcases Finset.mem_union.1 hs with hs | hs
      · exact a2 s hs
      · exact j2 s hs
    · intro x hx y hy hxy
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact a3 hx hy hxy
      · exact absurd ((hg1 x hx).symm.trans hxy ▸ (j1 y hy).1) hγl
      · exact absurd ((hg1 y hy).symm.trans hxy.symm ▸ (j1 x hx).1) hγl
      · exact j3 hx hy hxy
    · have := Finset.card_union_le r1.1 r2.1
      simp only [List.length_cons]
      omega
    · intro e he
      rcases Finset.mem_union.1 he with he | he
      · have hge := hG γ e (a5 he)
        rw [hge]; exact ⟨List.mem_cons_self, a5 he, a6 e he⟩
      · exact ⟨List.mem_cons_of_mem γ (j5 e he).1, (j5 e he).2⟩
    · intro δ hδ e he heo
      have heo1 : e ∉ r1.2 := fun h => heo (Finset.mem_union_left _ h)
      have heo2 : e ∉ r2.2 := fun h => heo (Finset.mem_union_right _ h)
      rcases List.mem_cons.1 hδ with rfl | hδ
      · rcases a7 e he heo1 with ⟨s, hs, -, hws⟩ | ⟨hc, hall⟩
        · exact ⟨s, Finset.mem_union_left _ hs, hg1 s hs, hws⟩
        · obtain ⟨s, hs⟩ := Finset.card_pos.1 (by omega : 0 < r1.1.card)
          exact ⟨s, Finset.mem_union_left _ hs, hg1 s hs, hall s hs⟩
      · obtain ⟨s, hs, h1, h2⟩ := j6 δ hδ e he heo2
        exact ⟨s, Finset.mem_union_right _ hs, h1, h2⟩
    · rw [Finset.sum_union hdisj, List.map_cons, List.sum_cons]
      simp only [mul_one] at ac
      omega

/-- The coefficient of `|E|` in the cost bound. -/
def coef (A k : ℕ) : ℕ := if k ≤ 1 then A else 2 * A

theorem coef_mono (A : ℕ) {k k' : ℕ} (h : k' ≤ k) : coef A k' ≤ coef A k := by
  unfold coef; split_ifs <;> omega

theorem le_coef (A k : ℕ) : A ≤ coef A k := by unfold coef; split_ifs <;> omega

theorem clog_half (N : ℕ) (hN : 2 ≤ N) : Nat.clog 2 ((N + 1) / 2) + 1 = Nat.clog 2 N := by
  rw [Nat.clog_of_two_le (by norm_num) hN]
  have : N + 2 - 1 = N + 1 := by omega
  rw [this]

/-- Arithmetic of the halving step: `cs·N + X·h ≤ X·N` for `h = ⌈N/2⌉` and `X ≥ 3cs+1`. -/
theorem half_arith (cs X N : ℕ) (hX : 3 * cs + 1 ≤ X) (hN : 2 ≤ N) :
    cs * N + X * ((N + 1) / 2) ≤ X * N := by
  have e1 : (N + 1) / 2 + N / 2 = N := by omega
  have e2 : N ≤ 3 * (N / 2) := by omega
  have h1 : cs * N ≤ cs * (3 * (N / 2)) := Nat.mul_le_mul_left cs e2
  have h2 : cs * (3 * (N / 2)) ≤ X * (N / 2) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have h3 : X * ((N + 1) / 2) + X * (N / 2) = X * N := by rw [← mul_add, e1]
  omega

/-- Same with `cs·N + X·h ≤ X'·h` when the upper half is charged separately (`X' ≥ X + A`). -/
theorem half_arith2 (cs A N : ℕ) (hN : 2 ≤ N) :
    cs * N + (3 * cs + 1) * ((N + 1) / 2) ≤ 2 * (3 * cs + 1) * ((N + 1) / 2) := by
  have e2 : N ≤ 2 * ((N + 1) / 2) := by omega
  have h1 : cs * N ≤ cs * (2 * ((N + 1) / 2)) := Nat.mul_le_mul_left cs e2
  have h2 : cs * (2 * ((N + 1) / 2)) ≤ (3 * cs + 1) * ((N + 1) / 2) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have h3 : 2 * (3 * cs + 1) * ((N + 1) / 2) =
      (3 * cs + 1) * ((N + 1) / 2) + (3 * cs + 1) * ((N + 1) / 2) := by ring
  omega

theorem main (cs : ℕ)
    (hsel : ∀ (E : Finset (Fin m)) (k : ℕ), k ≤ E.card →
      ∃ T : MSTUB.DTree m (Finset (Fin m)), ∀ w : Fin m → ℝ, Function.Injective w →
        T.cost w ≤ cs * E.card ∧ T.eval w ⊆ E ∧ (T.eval w).card = k ∧
        ∀ i ∈ T.eval w, ∀ j ∈ E, j ∉ T.eval w → w i < w j)
    (g : Fin m → Fin n) (rec : Fin m → List (Fin m)) (L : ℕ) :
    ∀ N (E : Finset (Fin m)), E.card = N → (∀ e ∈ E, (rec e).length ≤ L) → ∀ k,
      ∃ T : MSTUB.DTree m (Finset (Fin m) × Finset (Fin m)), ∀ w : Fin m → ℝ,
        Function.Injective w →
        Spec g rec w E k (T.eval w) ∧
        T.cost w ≤ coef (3 * cs + 1) k * N + L * k * (Nat.clog 2 N + 1) +
          ∑ e ∈ (T.eval w).2, fcost w rec e := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro E hEN hL k
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨.leaf (∅, ∅), fun w _ => ⟨?_, ?_⟩⟩
    · refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
      intro e _ _; right; simp
    · simp [MSTUB.DTree.cost]
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk0
  by_cases hN1 : N ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hN1 with h0 | h1
    · subst h0
      have hE : E = ∅ := Finset.card_eq_zero.1 hEN
      subst hE
      refine ⟨.leaf (∅, ∅), fun w _ => ⟨?_, ?_⟩⟩
      · refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
        intro e he; simp at he
      · simp [MSTUB.DTree.cost]
    · subst h1
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.1 hEN
      refine ⟨(test rec e).bind (fun b => .leaf (if b then ({e}, ∅) else (∅, {e}))),
        fun w _ => ?_⟩
      obtain ⟨t1, t2, t3⟩ := test_spec w rec e
      have hLe := hL e (Finset.mem_singleton_self e)
      by_cases hadm : Adm w rec e
      · have hb : (test rec e).eval w = true := t1.2 hadm
        simp only [MSTUB.DTree.eval_bind, MSTUB.DTree.cost_bind, hb, if_true,
          MSTUB.DTree.eval_leaf, MSTUB.DTree.cost_leaf, add_zero]
        refine ⟨⟨subset_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · intro s hs; rw [Finset.mem_singleton.1 hs]; exact hadm
        · simp
        · simpa using hk1
        · simp
        · simp
        · intro x hx _
          left
          rw [Finset.mem_singleton.1 hx]
          exact ⟨e, Finset.mem_singleton_self e, rfl, le_rfl⟩
        · have := t2 hadm
          simp only [Nat.clog_one_right, zero_add, mul_one, Finset.sum_empty, add_zero]
          have : L ≤ L * k := Nat.le_mul_of_pos_right L hk1
          omega
      · have hb : (test rec e).eval w = false := by
          cases h : (test rec e).eval w
          · rfl
          · exact absurd (t1.1 h) hadm
        simp only [MSTUB.DTree.eval_bind, MSTUB.DTree.cost_bind, hb, Bool.false_eq_true,
          if_false, MSTUB.DTree.eval_leaf, MSTUB.DTree.cost_leaf, add_zero]
        refine ⟨⟨by simp, by simp, by simp, by simp, subset_rfl, ?_, ?_⟩, ?_⟩
        · intro x hx; rw [Finset.mem_singleton.1 hx]; exact hadm
        · intro x hx hxo; exact absurd hx hxo
        · rw [t3 hadm]; simp
  -- main case
  have hN2 : 2 ≤ N := by omega
  have hhlt : (N + 1) / 2 < N := by omega
  obtain ⟨Ts, hTs⟩ := hsel E ((N + 1) / 2) (by omega)
  let sub : Finset (Fin m) → ℕ → MSTUB.DTree m (Finset (Fin m) × Finset (Fin m)) := fun E' k' =>
    if hE' : E'.card < N ∧ (∀ e ∈ E', (rec e).length ≤ L) then
      Classical.choose (IH E'.card hE'.1 E' rfl hE'.2 k') else .leaf (∅, ∅)
  have hsub : ∀ (E' : Finset (Fin m)) (k' : ℕ), E'.card < N → (∀ e ∈ E', (rec e).length ≤ L) →
      ∀ w : Fin m → ℝ, Function.Injective w →
      Spec g rec w E' k' ((sub E' k').eval w) ∧
      (sub E' k').cost w ≤ coef (3 * cs + 1) k' * E'.card + L * k' * (Nat.clog 2 E'.card + 1) +
        ∑ e ∈ ((sub E' k').eval w).2, fcost w rec e := by
    intro E' k' h1 h2 w hw
    have hc : E'.card < N ∧ (∀ e ∈ E', (rec e).length ≤ L) := ⟨h1, h2⟩
    simp only [sub, dif_pos hc]
    exact Classical.choose_spec (IH E'.card hc.1 E' rfl hc.2 k') w hw
  let cont : Finset (Fin m) → MSTUB.DTree m (Finset (Fin m) × Finset (Fin m)) := fun L0 =>
    (scan g rec k L0.toList (∅, ∅)).bind (fun st =>
      if k ≤ st.1.card then
        (sub (L0 \ st.2) k).bind (fun r => .leaf (r.1, r.2 ∪ st.2))
      else
        (groupsT (fun γ => sub ((L0 \ st.2).filter (fun e => g e = γ)) 1) st.1.toList).bind
          (fun r1 => (sub ((E \ L0).filter (fun e => g e ∉ st.1)) (k - st.1.card)).bind
            (fun r2 => .leaf (r1.1 ∪ r2.1, st.2 ∪ r1.2 ∪ r2.2))))
  refine ⟨Ts.bind cont, fun w hw => ?_⟩
  obtain ⟨c1, c2, c3, c4⟩ := hTs w hw
  rw [MSTUB.DTree.eval_bind, MSTUB.DTree.cost_bind]
  set L0 := Ts.eval w with hL0
  have hL0L : ∀ e ∈ L0.toList, (rec e).length ≤ L :=
    fun e he => hL e (c2 (Finset.mem_toList.1 he))
  obtain ⟨-, -, s3, s4, s5, s6, s7⟩ := scan_spec g rec k L w L0.toList hL0L ∅ ∅
  set st := (scan g rec k L0.toList (∅, ∅)).eval w with hst
  have hFl : ∀ e ∈ st.2, e ∈ L0 ∧ ¬ Adm w rec e := by
    intro e he
    rcases s3 e he with h | ⟨h1, h2⟩
    · simp at h
    · exact ⟨Finset.mem_toList.1 h1, h2⟩
  have hPg : ∀ γ ∈ st.1, ∃ e ∈ L0 \ st.2, g e = γ ∧ Adm w rec e := by
    intro γ hγ
    rcases s4 γ hγ with h | ⟨e, he, h1, h2, -⟩
    · simp at h
    · exact ⟨e, Finset.mem_sdiff.2 ⟨Finset.mem_toList.1 he, fun h => (hFl e h).2 h2⟩, h1, h2⟩
  have hPk : st.1.card ≤ k := s5 (by simp)
  have hcov : st.1.card < k → ∀ e ∈ L0, e ∉ st.2 → g e ∈ st.1 :=
    fun h e he heo => s6 h e (Finset.mem_toList.2 he) heo
  have hscost : (scan g rec k L0.toList (∅, ∅)).cost w ≤
      L * st.1.card + ∑ e ∈ st.2, fcost w rec e := by
    have := s7
    simp only [Finset.card_empty, mul_zero, add_zero, Finset.sdiff_empty] at this
    exact this
  have hL0E : L0 ⊆ E := c2
  have hsepw : ∀ i ∈ L0, ∀ j ∈ E, j ∉ L0 → w i < w j := c4
  have hclogN : Nat.clog 2 ((N + 1) / 2) + 1 = Nat.clog 2 N := clog_half N hN2
  have hcoefA : 3 * cs + 1 ≤ coef (3 * cs + 1) k := le_coef _ _
  by_cases hka : k ≤ st.1.card
  · -- case (a): `k` groups passed in the lower half
    have hPkk : st.1.card = k := le_antisymm hPk hka
    have hcardL : (L0 \ st.2).card ≤ (N + 1) / 2 :=
      (Finset.card_le_card Finset.sdiff_subset).trans c3.le
    obtain ⟨⟨r1, r2, r3, r4, r5, r6, r7⟩, rc⟩ := hsub (L0 \ st.2) k (by omega)
      (fun e he => hL e (c2 (Finset.sdiff_subset he))) w hw
    have hevc : (cont L0).eval w = (((sub (L0 \ st.2) k).eval w).1,
        ((sub (L0 \ st.2) k).eval w).2 ∪ st.2) := by
      simp only [cont, MSTUB.DTree.eval_bind, ← hst, if_pos hka, MSTUB.DTree.eval_leaf]
    have hcoc : (cont L0).cost w = (scan g rec k L0.toList (∅, ∅)).cost w +
        (sub (L0 \ st.2) k).cost w := by
      simp only [cont, MSTUB.DTree.cost_bind, MSTUB.DTree.eval_bind, ← hst, if_pos hka,
        MSTUB.DTree.cost_leaf, add_zero]
    rw [hevc, hcoc]
    set r := (sub (L0 \ st.2) k).eval w with hr
    have hspec : Spec g rec w (L0 \ st.2) k r := ⟨r1, r2, r3, r4, r5, r6, r7⟩
    have hfull : r.1.card = k := full_card hspec st.1 hPg hka
    have hdisj : Disjoint r.2 st.2 := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact (Finset.mem_sdiff.1 (r5 he1)).2 he2
    refine ⟨⟨r1.trans (Finset.sdiff_subset.trans c2), r2, r3, r4, ?_, ?_, ?_⟩, ?_⟩
    · exact Finset.union_subset (r5.trans (Finset.sdiff_subset.trans c2))
        (fun e he => c2 (hFl e he).1)
    · intro e he
      rcases Finset.mem_union.1 he with he | he
      · exact r6 e he
      · exact (hFl e he).2
    · intro e he heo
      by_cases heL : e ∈ L0
      · exact r7 e (Finset.mem_sdiff.2 ⟨heL, fun h => heo (Finset.mem_union_right _ h)⟩)
          (fun h => heo (Finset.mem_union_left _ h))
      · exact Or.inr ⟨hfull, fun s hs => (hsepw s (Finset.sdiff_subset (r1 hs)) e he heL).le⟩
    · rw [Finset.sum_union hdisj]
      have hcl : Nat.clog 2 (L0 \ st.2).card ≤ Nat.clog 2 ((N + 1) / 2) :=
        Nat.clog_mono_right 2 hcardL
      have hA1 : coef (3 * cs + 1) k * (L0 \ st.2).card ≤ coef (3 * cs + 1) k * ((N + 1) / 2) :=
        Nat.mul_le_mul_left _ hcardL
      have hA2 : L * k * (Nat.clog 2 (L0 \ st.2).card + 1) ≤ L * k * Nat.clog 2 N := by
        apply Nat.mul_le_mul_left; omega
      have hA3 := half_arith cs (coef (3 * cs + 1) k) N hcoefA hN2
      have hA4 : L * k * (Nat.clog 2 N + 1) = L * k * Nat.clog 2 N + L * k := by ring
      rw [hPkk] at hscost
      rw [hEN] at c1
      omega
  · -- case (b): fewer than `k` groups passed; the lower half was fully scanned
    have hkb : st.1.card < k := lt_of_not_ge hka
    let G : Fin n → Finset (Fin m) := fun γ => (L0 \ st.2).filter (fun e => g e = γ)
    have hG : ∀ γ, ∀ e ∈ G γ, g e = γ := fun γ e he => (Finset.mem_filter.1 he).2
    have hGcard : ∀ γ, (G γ).card ≤ (N + 1) / 2 := fun γ =>
      (Finset.card_le_card ((Finset.filter_subset _ _).trans Finset.sdiff_subset)).trans c3.le
    set H' := (E \ L0).filter (fun e => g e ∉ st.1) with hH'
    have hH'card : H'.card ≤ N / 2 := by
      have h1 : H' ⊆ E \ L0 := Finset.filter_subset _ _
      have h2 := Finset.card_le_card h1
      rw [Finset.card_sdiff_of_subset c2, hEN, c3] at h2
      omega
    have hgr := groups_spec g rec w (3 * cs + 1) L G hG (fun γ => sub (G γ) 1) st.1.toList
      (Finset.nodup_toList _) (fun γ _ => by
        have := hsub (G γ) 1 (lt_of_le_of_lt (hGcard γ) hhlt)
          (fun e he => hL e (c2 (Finset.sdiff_subset (Finset.filter_subset _ _ he)))) w hw
        simpa [coef] using this)
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hgr
    obtain ⟨⟨p1, p2, p3, p4, p5, p6, p7⟩, pc⟩ := hsub H' (k - st.1.card) (by omega)
      (fun e he => hL e (Finset.sdiff_subset (Finset.filter_subset _ _ he))) w hw
    have hevc : (cont L0).eval w =
        (((groupsT (fun γ => sub (G γ) 1) st.1.toList).eval w).1 ∪
            ((sub H' (k - st.1.card)).eval w).1,
          st.2 ∪ ((groupsT (fun γ => sub (G γ) 1) st.1.toList).eval w).2 ∪
            ((sub H' (k - st.1.card)).eval w).2) := by
      simp only [cont, MSTUB.DTree.eval_bind, ← hst, if_neg hka, MSTUB.DTree.eval_leaf, G, hH']
    have hcoc : (cont L0).cost w = (scan g rec k L0.toList (∅, ∅)).cost w +
        ((groupsT (fun γ => sub (G γ) 1) st.1.toList).cost w +
          (sub H' (k - st.1.card)).cost w) := by
      simp only [cont, MSTUB.DTree.cost_bind, MSTUB.DTree.eval_bind, ← hst, if_neg hka,
        MSTUB.DTree.cost_leaf, add_zero, G, hH']
    rw [hevc, hcoc]
    set r1 := (groupsT (fun γ => sub (G γ) 1) st.1.toList).eval w with hr1
    set r2 := (sub H' (k - st.1.card)).eval w with hr2
    -- the groups phase selects exactly one edge per passing group
    have hr1card : r1.1.card = st.1.card := by
      apply le_antisymm
      · simpa using q4
      · have hsub' : st.1 ⊆ r1.1.image g := by
          intro γ hγ
          obtain ⟨x, hx, hgx, hadm⟩ := hPg γ hγ
          have hxG : x ∈ G γ := Finset.mem_filter.2 ⟨hx, hgx⟩
          have hxo : x ∉ r1.2 := fun h => (q5 x h).2.2 hadm
          obtain ⟨s, hs, hgs, -⟩ := q6 γ (Finset.mem_toList.2 hγ) x hxG hxo
          exact Finset.mem_image.2 ⟨s, hs, hgs⟩
        exact (Finset.card_le_card hsub').trans Finset.card_image_le
    have hr1L0 : ∀ s ∈ r1.1, s ∈ L0 := fun s hs =>
      Finset.sdiff_subset (Finset.filter_subset _ _ (q1 s hs).2)
    have hr1g : ∀ s ∈ r1.1, g s ∈ st.1 := fun s hs => Finset.mem_toList.1 (q1 s hs).1
    have hr2g : ∀ s ∈ r2.1, g s ∉ st.1 := fun s hs => (Finset.mem_filter.1 (p1 hs)).2
    have hdisj12 : Disjoint r1.1 r2.1 := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      exact hr2g s h2 (hr1g s h1)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact Finset.union_subset (fun s hs => c2 (hr1L0 s hs))
        (p1.trans ((Finset.filter_subset _ _).trans Finset.sdiff_subset))
    · intro s hs
      rcases Finset.mem_union.1 hs with hs | hs
      · exact q2 s hs
      · exact p2 s hs
    · intro x hx y hy hxy
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact q3 hx hy hxy
      · exact absurd (hxy ▸ hr1g x hx) (hr2g y hy)
      · exact absurd (hxy ▸ hr1g y hy) (by rw [← hxy] at *; exact hr2g x hx)
      · exact p3 hx hy hxy
    · rw [Finset.card_union_of_disjoint hdisj12]
      omega
    · refine Finset.union_subset (Finset.union_subset (fun e he => c2 (hFl e he).1) ?_) ?_
      · intro e he
        exact c2 (Finset.sdiff_subset (Finset.filter_subset _ _ (q5 e he).2.1))
      · exact p5.trans ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
    · intro e he
      rcases Finset.mem_union.1 he with he | he
      · rcases Finset.mem_union.1 he with he | he
        · exact (hFl e he).2
        · exact (q5 e he).2.2
      · exact p6 e he
    · intro e he heo
      have heo0 : e ∉ st.2 := fun h => heo (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have heo1 : e ∉ r1.2 := fun h => heo (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have heo2 : e ∉ r2.2 := fun h => heo (Finset.mem_union_right _ h)
      by_cases heL : e ∈ L0
      · have hge := hcov hkb e heL heo0
        have heG : e ∈ G (g e) := Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨heL, heo0⟩, rfl⟩
        obtain ⟨s, hs, h1, h2⟩ := q6 (g e) (Finset.mem_toList.2 hge) e heG heo1
        exact Or.inl ⟨s, Finset.mem_union_left _ hs, h1, h2⟩
      · by_cases hge : g e ∈ st.1
        · obtain ⟨x, hx, hgx, hadm⟩ := hPg (g e) hge
          have hxG : x ∈ G (g e) := Finset.mem_filter.2 ⟨hx, hgx⟩
          have hxo : x ∉ r1.2 := fun h => (q5 x h).2.2 hadm
          obtain ⟨s, hs, h1, h2⟩ := q6 (g e) (Finset.mem_toList.2 hge) x hxG hxo
          refine Or.inl ⟨s, Finset.mem_union_left _ hs, h1, ?_⟩
          exact h2.trans (hsepw x (Finset.mem_sdiff.1 hx).1 e he heL).le
        · have heH : e ∈ H' := Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨he, heL⟩, hge⟩
          rcases p7 e heH heo2 with ⟨s, hs, h1, h2⟩ | ⟨hc, hall⟩
          · exact Or.inl ⟨s, Finset.mem_union_right _ hs, h1, h2⟩
          · refine Or.inr ⟨?_, ?_⟩
            · rw [Finset.card_union_of_disjoint hdisj12, hc, hr1card]; omega
            · intro s hs
              rcases Finset.mem_union.1 hs with hs | hs
              · exact (hsepw s (hr1L0 s hs) e he heL).le
              · exact hall s hs
    · -- cost
      have hd1 : Disjoint st.2 r1.2 := by
        rw [Finset.disjoint_left]
        intro e h0 h1
        exact (Finset.mem_sdiff.1 (Finset.filter_subset _ _ (q5 e h1).2.1)).2 h0
      have hd2 : Disjoint (st.2 ∪ r1.2) r2.2 := by
        rw [Finset.disjoint_left]
        intro e h0 h2
        have heL : e ∉ L0 := (Finset.mem_sdiff.1 (Finset.filter_subset _ _ (p5 h2))).2
        rcases Finset.mem_union.1 h0 with h0 | h0
        · exact heL (hFl e h0).1
        · exact heL (Finset.sdiff_subset (Finset.filter_subset _ _ (q5 e h0).2.1))
      rw [Finset.sum_union hd2, Finset.sum_union hd1]
      set A := 3 * cs + 1 with hA
      set k' := st.1.card with hk'
      set j := k - k' with hj
      have hkj : k = k' + j := by omega
      set SG := ∑ γ ∈ st.1, (G γ).card with hSG
      have hSGle : SG ≤ (N + 1) / 2 := by
        have hpd : (st.1 : Set (Fin n)).PairwiseDisjoint G := by
          intro γ _ δ _ hne
          simp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro e h1 h2
          exact hne ((hG γ e h1).symm.trans (hG δ e h2))
        rw [hSG, ← Finset.card_biUnion hpd]
        have hb1 : st.1.biUnion G ⊆ L0 \ st.2 :=
          Finset.biUnion_subset.2 (fun γ _ => Finset.filter_subset _ _)
        have hb2 : (L0 \ st.2).card ≤ L0.card := Finset.card_le_card Finset.sdiff_subset
        have hb3 := Finset.card_le_card hb1
        omega
      have hlist : (st.1.toList.map (fun γ => A * (G γ).card +
          L * (Nat.clog 2 (G γ).card + 1))).sum ≤ A * SG + L * k' * Nat.clog 2 N := by
        rw [Finset.sum_map_toList]
        calc ∑ γ ∈ st.1, (A * (G γ).card + L * (Nat.clog 2 (G γ).card + 1))
            ≤ ∑ γ ∈ st.1, (A * (G γ).card + L * Nat.clog 2 N) := by
              apply Finset.sum_le_sum
              intro γ _
              have := Nat.clog_mono_right 2 (hGcard γ)
              exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
          _ = A * SG + L * k' * Nat.clog 2 N := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
              ring
      have E1 : L * k' * Nat.clog 2 N + L * j * Nat.clog 2 N = L * k * Nat.clog 2 N := by
        rw [hkj]; ring
      have E2 : L * k * (Nat.clog 2 N + 1) = L * k * Nat.clog 2 N + L * k := by ring
      have E3 : L * k' ≤ L * k := Nat.mul_le_mul_left _ hPk
      have hsubc : L * j * (Nat.clog 2 H'.card + 1) ≤ L * j * Nat.clog 2 N := by
        apply Nat.mul_le_mul_left
        have := Nat.clog_mono_right 2 (le_trans hH'card (by omega : N / 2 ≤ (N + 1) / 2))
        omega
      have hcj : coef A j * H'.card ≤ coef A k * (N / 2) :=
        Nat.mul_le_mul (coef_mono A (by omega)) hH'card
      have hsplitN : coef A k * N = coef A k * ((N + 1) / 2) + coef A k * (N / 2) := by
        rw [← mul_add]; congr 1; omega
      rw [hEN] at c1
      by_cases hk2 : 2 ≤ k
      · have hck : coef A k = 2 * A := by unfold coef; rw [if_neg (by omega)]
        have h1 : cs * N + A * ((N + 1) / 2) ≤ 2 * A * ((N + 1) / 2) := half_arith2 cs A N hN2
        have h2 : A * SG ≤ A * ((N + 1) / 2) := Nat.mul_le_mul_left _ hSGle
        rw [hck] at hsplitN hcj ⊢
        linarith
      · have hk1' : k = 1 := by omega
        have hk'0 : k' = 0 := by omega
        have hst0 : st.1 = ∅ := Finset.card_eq_zero.1 hk'0
        have hSG0 : SG = 0 := by rw [hSG, hst0, Finset.sum_empty]
        have hj1 : j = 1 := by omega
        have hck : coef A k = A := by unfold coef; rw [if_pos (by omega)]
        have hcj1 : coef A j = A := by unfold coef; rw [if_pos (by omega)]
        have h1 := half_arith cs A N le_rfl hN2
        have h2 : A * H'.card ≤ A * ((N + 1) / 2) :=
          Nat.mul_le_mul_left _ (le_trans hH'card (by omega))
        rw [hck] at hsplitN ⊢
        rw [hcj1] at pc
        rw [hSG0, mul_zero] at hlist
        linarith

end MSTUB.SelRej

open MSTUB.SelRej in
theorem CGSol.S_MSTUB_select_admissible_rej.solution : ∃ C : ℕ, ∀ (m n : ℕ) (E : Finset (Fin m)) (g : Fin m → Fin n)
    (rec : Fin m → List (Fin m)) (L k : ℕ), (∀ e ∈ E, (rec e).length ≤ L) →
    ∃ T : MSTUB.DTree m (Finset (Fin m) × Finset (Fin m)), ∀ w : Fin m → ℝ, Function.Injective w →
      let adm : Fin m → Prop := fun e => ∀ s ∈ rec e, w s ≤ w e
      let sel := (T.eval w).1
      let fail := (T.eval w).2
      sel ⊆ E ∧ (∀ s ∈ sel, adm s) ∧ Set.InjOn g ↑sel ∧ sel.card ≤ k ∧
      fail ⊆ E ∧ (∀ e ∈ fail, ¬ adm e) ∧
      (∀ e ∈ E, e ∉ fail →
        (∃ s ∈ sel, g s = g e ∧ w s ≤ w e) ∨ (sel.card = k ∧ ∀ s ∈ sel, w s ≤ w e)) ∧
      T.cost w ≤ C * E.card + L * C * k * (Nat.log 2 E.card + 1) +
        ∑ e ∈ fail, ((rec e).findIdx (fun s => decide (w e < w s)) + 1) := by
  obtain ⟨cs, hcs⟩ := MSTUB.select_linear
  refine ⟨2 * (3 * cs + 1) + 2, ?_⟩
  intro m n E g rec L k hL
  obtain ⟨T, hT⟩ := main cs (hcs m) g rec L E.card E rfl hL k
  refine ⟨T, fun w hw => ?_⟩
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hc⟩ := hT w hw
  dsimp only
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  set N := E.card
  set C := 2 * (3 * cs + 1) + 2 with hC
  have hcoef : coef (3 * cs + 1) k ≤ C := by unfold coef; split_ifs <;> omega
  have hclog : Nat.clog 2 N ≤ Nat.log 2 N + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by norm_num) N).le
  have hA : coef (3 * cs + 1) k * N ≤ C * N := Nat.mul_le_mul_right _ hcoef
  have hB : L * k * (Nat.clog 2 N + 1) ≤ L * C * k * (Nat.log 2 N + 1) := by
    have : Nat.clog 2 N + 1 ≤ C * (Nat.log 2 N + 1) := by
      have : 2 ≤ C := by omega
      nlinarith
    calc L * k * (Nat.clog 2 N + 1) ≤ L * k * (C * (Nat.log 2 N + 1)) :=
          Nat.mul_le_mul_left _ this
      _ = L * C * k * (Nat.log 2 N + 1) := by ring
  have hsum : ∑ e ∈ (T.eval w).2, fcost w rec e =
      ∑ e ∈ (T.eval w).2, ((rec e).findIdx (fun s => decide (w e < w s)) + 1) := rfl
  omega
