import Definitions.Def_MSTUB_Defs
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log

namespace MSTUB.SortAux

open MSTUB

variable {m : ℕ}

/-- Post-compose the output of a decision tree. -/
def tmap {α β : Type} (f : α → β) : DTree m α → DTree m β
  | .leaf a => .leaf (f a)
  | .cmp i j l g => .cmp i j (tmap f l) (tmap f g)

/-- Run one tree, then a tree depending on its output. -/
def tbind {α β : Type} : DTree m α → (α → DTree m β) → DTree m β
  | .leaf a, k => k a
  | .cmp i j l g, k => .cmp i j (tbind l k) (tbind g k)

theorem eval_tmap {α β : Type} (f : α → β) (w : Fin m → ℝ) (t : DTree m α) :
    (tmap f t).eval w = f (t.eval w) := by
  induction t with
  | leaf a => rfl
  | cmp i j l g ihl ihg =>
    simp only [tmap, DTree.eval]; split_ifs <;> assumption

theorem cost_tmap {α β : Type} (f : α → β) (w : Fin m → ℝ) (t : DTree m α) :
    (tmap f t).cost w = t.cost w := by
  induction t with
  | leaf a => rfl
  | cmp i j l g ihl ihg =>
    simp only [tmap, DTree.cost]; split_ifs <;> simp [*]

theorem eval_tbind {α β : Type} (w : Fin m → ℝ) (t : DTree m α) (k : α → DTree m β) :
    (tbind t k).eval w = (k (t.eval w)).eval w := by
  induction t with
  | leaf a => rfl
  | cmp i j l g ihl ihg =>
    simp only [tbind, DTree.eval]; split_ifs <;> assumption

theorem cost_tbind {α β : Type} (w : Fin m → ℝ) (t : DTree m α) (k : α → DTree m β) :
    (tbind t k).cost w = t.cost w + (k (t.eval w)).cost w := by
  induction t with
  | leaf a => simp [tbind, DTree.cost, DTree.eval]
  | cmp i j l g ihl ihg =>
    simp only [tbind, DTree.cost, DTree.eval]; split_ifs <;> simp [*] <;> omega

/-- Merging two lists by comparisons. -/
def mergeT : List (Fin m) → List (Fin m) → DTree m (List (Fin m))
  | [], ys => .leaf ys
  | x :: xs, [] => .leaf (x :: xs)
  | x :: xs, y :: ys =>
      .cmp y x (tmap (y :: ·) (mergeT (x :: xs) ys)) (tmap (x :: ·) (mergeT xs (y :: ys)))
termination_by xs ys => xs.length + ys.length

theorem mergeT_spec (w : Fin m → ℝ) : ∀ (xs ys : List (Fin m)),
    (mergeT xs ys).eval w = xs.merge ys (fun a b => decide (w a ≤ w b)) ∧
      (mergeT xs ys).cost w ≤ xs.length + ys.length
  | [], ys => by simp [mergeT, DTree.eval, DTree.cost]
  | x :: xs, [] => by simp [mergeT, DTree.eval, DTree.cost]
  | x :: xs, y :: ys => by
    have h1 := mergeT_spec w (x :: xs) ys
    have h2 := mergeT_spec w xs (y :: ys)
    rw [mergeT]
    simp only [DTree.eval, DTree.cost, eval_tmap, cost_tmap, List.cons_merge_cons]
    by_cases h : w y < w x
    · have : ¬ (w x ≤ w y) := not_le.2 h
      simp only [h, this, if_true, decide_false, Bool.false_eq_true, if_false, h1.1, true_and]
      simp only [List.length_cons] at h1 ⊢; omega
    · have : w x ≤ w y := not_lt.1 h
      simp only [h, this, if_false, decide_true, if_true, h2.1, true_and, Bool.false_eq_true]
      simp only [List.length_cons] at h2 ⊢; omega
termination_by xs ys => xs.length + ys.length

/-- Merge sort with fuel. -/
def msort : ℕ → List (Fin m) → DTree m (List (Fin m))
  | 0, L => .leaf L
  | k + 1, L =>
      if L.length ≤ 1 then .leaf L
      else tbind (msort k (L.take (L.length / 2))) fun a =>
        tbind (msort k (L.drop (L.length / 2))) fun b => mergeT a b

theorem msort_spec (w : Fin m → ℝ) : ∀ (k : ℕ) (L : List (Fin m)), L.length ≤ k →
    List.Perm ((msort k L).eval w) L ∧
      ((msort k L).eval w).Pairwise (fun a b => w a ≤ w b) ∧
      (msort k L).cost w ≤ 3 * L.length * (Nat.log 2 L.length + 1)
  | 0, L, hL => by
    have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [msort, DTree.eval, DTree.cost]
  | k + 1, L, hL => by
    by_cases h1 : L.length ≤ 1
    · simp only [msort, h1, if_true, DTree.eval, DTree.cost]
      refine ⟨List.Perm.refl _, ?_, Nat.zero_le _⟩
      match L, h1 with
      | [], _ => simp
      | [_], _ => simp
    · simp only [msort, h1, if_false, eval_tbind, cost_tbind]
      set ℓ := L.length with hℓ
      have hA := msort_spec w k (L.take (ℓ / 2)) (by simp; omega)
      have hB := msort_spec w k (L.drop (ℓ / 2)) (by simp; omega)
      set A := (msort k (L.take (ℓ / 2))).eval w
      set B := (msort k (L.drop (ℓ / 2))).eval w
      obtain ⟨hM1, hM2⟩ := mergeT_spec w A B
      rw [hM1]
      haveI : Std.Total (fun a b : Fin m => w a ≤ w b) := ⟨fun a b => le_total (w a) (w b)⟩
      haveI : IsTrans (Fin m) (fun a b : Fin m => w a ≤ w b) := ⟨fun a b c h h' => h.trans h'⟩
      refine ⟨?_, ?_, ?_⟩
      · refine (List.merge_perm_append _).trans ?_
        exact (hA.1.append hB.1).trans (by rw [List.take_append_drop])
      · exact List.Pairwise.merge hA.2.1 hB.2.1
      · have lA : A.length = ℓ / 2 := by rw [hA.1.length_eq]; simp; omega
        have lB : B.length = ℓ - ℓ / 2 := by rw [hB.1.length_eq]; simp [← hℓ]
        rw [lA, lB] at hM2
        have cA := hA.2.2
        have cB := hB.2.2
        simp only [List.length_take, List.length_drop, ← hℓ] at cA cB
        rw [show min (ℓ / 2) ℓ = ℓ / 2 by omega] at cA
        have hlog : 0 < Nat.log 2 ℓ := Nat.log_pos (by norm_num) (by omega)
        have la : Nat.log 2 (ℓ / 2) = Nat.log 2 ℓ - 1 := Nat.log_div_base 2 ℓ
        have lb : Nat.log 2 (ℓ - ℓ / 2) ≤ Nat.log 2 ℓ := Nat.log_mono_right (by omega)
        rw [la] at cA
        set g := Nat.log 2 ℓ
        have cB' : 3 * (ℓ - ℓ / 2) * (Nat.log 2 (ℓ - ℓ / 2) + 1) ≤ 3 * (ℓ - ℓ / 2) * (g + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hg : g - 1 + 1 = g := by omega
        rw [hg] at cA
        -- total ≤ 3(ℓ/2) g + 3(ℓ-ℓ/2)(g+1) + ℓ ≤ 3 ℓ (g+1)
        have key : 3 * (ℓ / 2) * g + 3 * (ℓ - ℓ / 2) * (g + 1) + ℓ ≤ 3 * ℓ * (g + 1) := by
          have e : ℓ = ℓ / 2 + (ℓ - ℓ / 2) := by omega
          have hb : 3 * (ℓ - ℓ / 2) ≤ 2 * ℓ := by omega
          nlinarith
        omega

end MSTUB.SortAux

open MSTUB.SortAux in
theorem CGSol.S_MSTUB_sort_tree.solution : ∃ C : ℕ, ∀ (m : ℕ) (L : List (Fin m)), L.Nodup →
    ∃ T : MSTUB.DTree m (List (Fin m)), ∀ w : Fin m → ℝ, Function.Injective w →
      List.Perm (T.eval w) L ∧ (T.eval w).Pairwise (fun a b => w a < w b) ∧
      T.cost w ≤ C * L.length * (Nat.log 2 L.length + 1) := by
  refine ⟨3, fun m L hL => ⟨msort L.length L, fun w hw => ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := msort_spec w L.length L le_rfl
  refine ⟨h1, ?_, h3⟩
  have hnd : ((msort L.length L).eval w).Nodup := h1.nodup_iff.2 hL
  refine (h2.and hnd).imp ?_
  rintro a b ⟨hab, hne⟩
  exact lt_of_le_of_ne hab (fun h => hne (hw h))
