import Definitions.Def_MSTUB_Defs
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange

namespace MSTUB.ParAux

open Classical

variable {n m : ℕ} (ends : Fin m → Fin n × Fin n)

/-- Lightest edge seen so far for each (ordered) endpoint pair. -/
abbrev Best (n m : ℕ) := Fin n × Fin n → Option (Fin m)

noncomputable def step (w : Fin m → ℝ) (b : Best n m) (e : Fin m) : Best n m :=
  if (ends e).1 = (ends e).2 then b else
  match b (ends e) with
  | none => Function.update b (ends e) (some e)
  | some f => if w e < w f then Function.update b (ends e) (some e) else b

noncomputable def res (w : Fin m → ℝ) : Best n m → List (Fin m) → Best n m
  | b, [] => b
  | b, e :: l => res w (step ends w b e) l

noncomputable def proc (out : Best n m → List (Fin m)) :
    Best n m → List (Fin m) → MSTUB.DTree m (List (Fin m))
  | b, [] => .leaf (out b)
  | b, e :: l =>
    if (ends e).1 = (ends e).2 then proc out b l else
    match b (ends e) with
    | none => proc out (Function.update b (ends e) (some e)) l
    | some f => .cmp e f (proc out (Function.update b (ends e) (some e)) l) (proc out b l)

theorem proc_spec (out : Best n m → List (Fin m)) (w : Fin m → ℝ) (l : List (Fin m)) :
    ∀ b : Best n m, (proc ends out b l).eval w = out (res ends w b l) ∧
      (proc ends out b l).cost w ≤ l.length := by
  induction l with
  | nil => intro b; simp [proc, res, MSTUB.DTree.eval, MSTUB.DTree.cost]
  | cons e l ih =>
    intro b
    by_cases hl : (ends e).1 = (ends e).2
    · have := ih b
      simp only [proc, res, step, hl, if_true, List.length_cons]
      exact ⟨this.1, by omega⟩
    · cases hb : b (ends e) with
      | none =>
        have := ih (Function.update b (ends e) (some e))
        simp only [proc, res, step, hl, if_false, hb, List.length_cons]
        exact ⟨this.1, by omega⟩
      | some f =>
        by_cases hw : w e < w f
        · have := ih (Function.update b (ends e) (some e))
          simp only [proc, res, step, hl, if_false, hb, hw, if_true, List.length_cons,
            MSTUB.DTree.eval, MSTUB.DTree.cost]
          exact ⟨this.1, by omega⟩
        · have := ih b
          simp only [proc, res, step, hl, if_false, hb, hw, List.length_cons,
            MSTUB.DTree.eval, MSTUB.DTree.cost]
          exact ⟨this.1, by omega⟩

/-- Every stored edge sits at its own endpoint pair. -/
def Good (b : Best n m) : Prop := ∀ p f, b p = some f → ends f = p

theorem step_good (w : Fin m → ℝ) (b : Best n m) (e : Fin m) (hb : Good ends b) :
    Good ends (step ends w b e) := by
  intro p f hp
  unfold step at hp
  split_ifs at hp with hl
  · exact hb p f hp
  · have upd : Function.update b (ends e) (some e) p = some f → ends f = p := by
      intro hp
      by_cases hpe : p = ends e
      · subst hpe; simp at hp; rw [← hp]
      · rw [Function.update_of_ne hpe] at hp; exact hb p f hp
    cases hbe : b (ends e) with
    | none => rw [hbe] at hp; exact upd hp
    | some f' =>
      rw [hbe] at hp
      dsimp only at hp
      split_ifs at hp
      · exact upd hp
      · exact hb p f hp

theorem res_good (w : Fin m → ℝ) (l : List (Fin m)) :
    ∀ b : Best n m, Good ends b → Good ends (res ends w b l) := by
  induction l with
  | nil => intro b hb; exact hb
  | cons e l ih => intro b hb; exact ih _ (step_good ends w b e hb)

theorem step_improve (w : Fin m → ℝ) (b : Best n m) (e : Fin m) (p : Fin n × Fin n) (f : Fin m)
    (hp : b p = some f) : ∃ g, step ends w b e p = some g ∧ w g ≤ w f := by
  unfold step
  split_ifs with hl
  · exact ⟨f, hp, le_rfl⟩
  · cases hb : b (ends e) with
    | none =>
      dsimp only
      by_cases hpe : p = ends e
      · rw [hpe, hb] at hp; exact absurd hp (by simp)
      · exact ⟨f, by rw [Function.update_of_ne hpe]; exact hp, le_rfl⟩
    | some f' =>
      dsimp only
      split_ifs with hw
      · by_cases hpe : p = ends e
        · rw [hpe, hb] at hp
          injection hp with hp
          subst hp
          exact ⟨e, by rw [hpe]; simp, le_of_lt hw⟩
        · exact ⟨f, by rw [Function.update_of_ne hpe]; exact hp, le_rfl⟩
      · exact ⟨f, hp, le_rfl⟩

theorem res_improve (w : Fin m → ℝ) (l : List (Fin m)) :
    ∀ (b : Best n m) (p : Fin n × Fin n) (f : Fin m), b p = some f →
      ∃ g, res ends w b l p = some g ∧ w g ≤ w f := by
  induction l with
  | nil => intro b p f hp; exact ⟨f, hp, le_rfl⟩
  | cons e l ih =>
    intro b p f hp
    obtain ⟨g, hg, hgf⟩ := step_improve ends w b e p f hp
    obtain ⟨g', hg', hg'g⟩ := ih _ p g hg
    exact ⟨g', hg', le_trans hg'g hgf⟩

theorem step_covers (w : Fin m → ℝ) (b : Best n m) (e : Fin m) (hl : (ends e).1 ≠ (ends e).2) :
    ∃ g, step ends w b e (ends e) = some g ∧ w g ≤ w e := by
  unfold step
  rw [if_neg hl]
  cases hb : b (ends e) with
  | none => exact ⟨e, by simp, le_rfl⟩
  | some f =>
    dsimp only
    split_ifs with hw
    · exact ⟨e, by simp, le_rfl⟩
    · exact ⟨f, hb, not_lt.1 hw⟩

theorem res_covers (w : Fin m → ℝ) (l : List (Fin m)) :
    ∀ b : Best n m, ∀ e ∈ l, (ends e).1 = (ends e).2 ∨
      ∃ g, res ends w b l (ends e) = some g ∧ w g ≤ w e := by
  induction l with
  | nil => intro b e he; simp at he
  | cons x l ih =>
    intro b e he
    rcases List.mem_cons.1 he with rfl | he'
    · by_cases hl : (ends e).1 = (ends e).2
      · exact Or.inl hl
      · right
        obtain ⟨g, hg, hge⟩ := step_covers ends w b e hl
        obtain ⟨g', hg', hg'g⟩ := res_improve ends w l _ _ g hg
        exact ⟨g', hg', le_trans hg'g hge⟩
    · exact ih _ e he'

end MSTUB.ParAux

open MSTUB.ParAux in
theorem CGSol.S_MSTUB_parallel_min_tree.solution : ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n),
    ∃ T : MSTUB.DTree m (List (Fin m)), ∀ w : Fin m → ℝ, Function.Injective w →
      T.cost w ≤ m ∧ (T.eval w).Nodup ∧ (T.eval w).length ≤ n * n ∧
      ∀ e, e ∈ T.eval w ∨ MSTUB.Supported ends w (T.eval w).toFinset e := by
  intro n m ends
  let U : List (Fin n × Fin n) := (Finset.univ : Finset (Fin n × Fin n)).toList
  let out : Best n m → List (Fin m) := fun b => U.filterMap b
  refine ⟨proc ends out (fun _ => none) (List.finRange m), fun w _ => ?_⟩
  obtain ⟨hev, hcost⟩ := proc_spec ends out w (List.finRange m) (fun _ => none)
  set B := res ends w (fun _ => none) (List.finRange m) with hB
  have hgood : Good ends B := res_good ends w _ _ (fun p f h => by simp at h)
  rw [hev]
  refine ⟨by simpa using hcost, ?_, ?_, ?_⟩
  · refine List.Nodup.filterMap ?_ (Finset.nodup_toList _)
    intro a a' g ha ha'
    rw [← hgood a g ha, ← hgood a' g ha']
  · calc (U.filterMap B).length ≤ U.length := List.length_filterMap_le _ _
      _ = n * n := by simp [U]
  · intro e
    right
    rcases res_covers ends w (List.finRange m) (fun _ => none) e (List.mem_finRange e) with hl | ⟨g, hg, hge⟩
    · unfold MSTUB.Supported
      rw [hl]
      exact Relation.ReflTransGen.refl
    · have hge' : ends g = ends e := hgood _ g hg
      have hgmem : g ∈ out B := List.mem_filterMap.2 ⟨ends e, by simp [U], hg⟩
      apply Relation.ReflTransGen.single
      refine ⟨g, ?_, Or.inl ?_⟩
      · rw [Finset.mem_filter, List.mem_toFinset]
        exact ⟨hgmem, hge⟩
      · rw [hge']
