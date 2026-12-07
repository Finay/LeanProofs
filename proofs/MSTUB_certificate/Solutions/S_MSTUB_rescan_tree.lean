import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.Def_MSTUB_CertP
import Definitions.Def_MSTUB_OTreeMonad

open Classical

namespace MSTUB.RescanAux

variable {m : ℕ}

/-- Scan the list `l` comparing `w x < w s`; stop at the first heavier spoke. Output `n + index`. -/
def scanFrom (x : Fin m) : List (Fin m) → ℕ → MSTUB.DTree m ℕ
  | [], n => .leaf n
  | s :: l, n => .cmp x s (.leaf n) (scanFrom x l (n + 1))

theorem scanFrom_eval (w : Fin m → ℝ) (x : Fin m) (l : List (Fin m)) (n : ℕ) :
    (scanFrom x l n).eval w = n + l.findIdx (fun s => decide (w x < w s)) := by
  induction l generalizing n with
  | nil => simp [scanFrom, MSTUB.DTree.eval]
  | cons s l ih =>
    simp only [scanFrom, MSTUB.DTree.eval, List.findIdx_cons]
    by_cases h : w x < w s
    · simp [h]
    · simp only [h, if_false, decide_false, cond_false, ih]
      omega

theorem scanFrom_cost (w : Fin m → ℝ) (x : Fin m) (l : List (Fin m)) (n : ℕ) :
    (scanFrom x l n).cost w ≤ l.findIdx (fun s => decide (w x < w s)) + 1 := by
  induction l generalizing n with
  | nil => simp [scanFrom, MSTUB.DTree.cost]
  | cons s l ih =>
    simp only [scanFrom, MSTUB.DTree.cost, List.findIdx_cons]
    by_cases h : w x < w s
    · simp [h, MSTUB.DTree.cost]
    · simp only [h, if_false, decide_false, cond_false]
      have := ih (n + 1)
      omega

/-- Scan each edge of the list in turn, recording its position in the accumulator. -/
noncomputable def go (I : MSTUB.CertInst m) :
    List (Fin I.k) → (Fin I.k → ℕ) → MSTUB.DTree m (Fin I.k → ℕ)
  | [], acc => .leaf acc
  | e :: es, acc => (scanFrom (I.lab e) (I.record e) 0).bind
      (fun n => go I es (Function.update acc e n))

theorem go_eval (I : MSTUB.CertInst m) (w : Fin m → ℝ) (l : List (Fin I.k)) (acc : Fin I.k → ℕ)
    (e : Fin I.k) : (go I l acc).eval w e = if e ∈ l then I.badPos w e else acc e := by
  induction l generalizing acc with
  | nil => simp [go, MSTUB.DTree.eval]
  | cons x l ih =>
    simp only [go, MSTUB.DTree.eval_bind, scanFrom_eval, zero_add, ih, List.mem_cons]
    by_cases hl : e ∈ l
    · simp [hl]
    · by_cases hx : e = x
      · subst hx; simp [MSTUB.CertInst.badPos]
      · simp [hl, hx, Function.update_of_ne hx]

theorem go_cost (I : MSTUB.CertInst m) (w : Fin m → ℝ) (l : List (Fin I.k)) (acc : Fin I.k → ℕ) :
    (go I l acc).cost w ≤ (l.map (fun e => I.firstBad w e)).sum := by
  induction l generalizing acc with
  | nil => simp [go, MSTUB.DTree.cost]
  | cons x l ih =>
    simp only [go, MSTUB.DTree.cost_bind, List.map_cons, List.sum_cons]
    have h1 := scanFrom_cost w (I.lab x) (I.record x) 0
    have h2 := ih (Function.update acc x ((scanFrom (I.lab x) (I.record x) 0).eval w))
    simp only [MSTUB.CertInst.firstBad]
    simp only [MSTUB.CertInst.firstBad] at h2
    omega

end MSTUB.RescanAux

open MSTUB.RescanAux in
theorem CGSol.S_MSTUB_rescan_tree.solution {m : ℕ} (I : MSTUB.CertInst m) (X : Finset (Fin I.k)) :
    ∃ T : MSTUB.DTree m (Fin I.k → ℕ), ∀ w : Fin m → ℝ,
      (∀ e ∈ X, T.eval w e = I.badPos w e) ∧ T.cost w ≤ ∑ e ∈ X, I.firstBad w e := by
  refine ⟨go I X.toList (fun _ => 0), fun w => ⟨fun e he => ?_, ?_⟩⟩
  · rw [go_eval]; simp [he]
  · have := go_cost I w X.toList (fun _ => 0)
    rwa [Finset.sum_map_toList] at this
