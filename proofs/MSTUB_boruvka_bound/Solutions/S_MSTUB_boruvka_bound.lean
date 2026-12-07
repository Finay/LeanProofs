import Definitions.Def_MSTUB_Defs
import Theorems.Thm_MSTUB_sort_tree
import Theorems.Thm_MSTUB_parallel_min_tree
import Theorems.Thm_MSTUB_kruskal_greedy
import Theorems.Thm_MSTUB_msf_of_supported
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Fintype.Card

namespace CGBoruvkaSketch

/-- Run `t`, then the tree `f a` chosen by its output `a`. -/
def bind {m : ℕ} {α β : Type} : MSTUB.DTree m α → (α → MSTUB.DTree m β) → MSTUB.DTree m β
  | .leaf a, f => f a
  | .cmp i j l g, f => .cmp i j (bind l f) (bind g f)

theorem eval_bind {m : ℕ} {α β : Type} (w : Fin m → ℝ) (f : α → MSTUB.DTree m β) :
    ∀ t : MSTUB.DTree m α, (bind t f).eval w = (f (t.eval w)).eval w
  | .leaf a => rfl
  | .cmp i j l g => by
      simp only [bind, MSTUB.DTree.eval]
      split_ifs
      · exact eval_bind w f l
      · exact eval_bind w f g

theorem cost_bind {m : ℕ} {α β : Type} (w : Fin m → ℝ) (f : α → MSTUB.DTree m β) :
    ∀ t : MSTUB.DTree m α, (bind t f).cost w = t.cost w + (f (t.eval w)).cost w
  | .leaf a => by simp [bind, MSTUB.DTree.cost, MSTUB.DTree.eval]
  | .cmp i j l g => by
      simp only [bind, MSTUB.DTree.cost, MSTUB.DTree.eval]
      split_ifs
      · rw [cost_bind w f l]; omega
      · rw [cost_bind w f g]; omega

theorem log_sq_le (n : ℕ) : Nat.log 2 (n * n) ≤ 2 * Nat.log 2 n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : n * n < 2 ^ (2 * Nat.log 2 n + 2) := by
    calc n * n < 2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1) := Nat.mul_lt_mul'' h1 h1
      _ = 2 ^ (2 * Nat.log 2 n + 2) := by rw [← pow_add]; ring_nf
  have := Nat.log_lt_of_lt_pow (by positivity) h2
  omega

end CGBoruvkaSketch

theorem CGSol.S_MSTUB_boruvka_bound.solution :
    ∃ C : ℕ, ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n),
      ∃ T : MSTUB.DTree m (Finset (Fin m)),
        ∀ w : Fin m → ℝ, Function.Injective w →
          T.cost w ≤ C * m * (Nat.log 2 n + 1) ∧ MSTUB.IsMSF ends w (T.eval w) := by
  obtain ⟨C, hC⟩ := MSTUB.sort_tree
  refine ⟨2 * C + 1, fun n m ends => ?_⟩
  obtain ⟨B, hB⟩ := MSTUB.parallel_min_tree n m ends
  obtain ⟨kr, hkr⟩ := MSTUB.kruskal_greedy n m ends
  classical
  -- a sorting tree for every candidate list (a dummy leaf for lists that are not `Nodup`)
  let S : List (Fin m) → MSTUB.DTree m (List (Fin m)) := fun L =>
    if h : L.Nodup then Classical.choose (hC m L h) else .leaf L
  have hS : ∀ L, L.Nodup → ∀ w : Fin m → ℝ, Function.Injective w →
      List.Perm ((S L).eval w) L ∧ ((S L).eval w).Pairwise (fun a b => w a < w b) ∧
      (S L).cost w ≤ C * L.length * (Nat.log 2 L.length + 1) := by
    intro L hL w hw
    simp only [S, dif_pos hL]
    exact Classical.choose_spec (hC m L hL) w hw
  refine ⟨CGBoruvkaSketch.bind B (fun L =>
      CGBoruvkaSketch.bind (S L) (fun L' => .leaf (kr L'))), fun w hw => ?_⟩
  obtain ⟨hBc, hBn, hBl, hBs⟩ := hB w hw
  set L := B.eval w with hLdef
  obtain ⟨hP, hSo, hSc⟩ := hS L hBn w hw
  set L' := (S L).eval w with hL'def
  have htf : L'.toFinset = L.toFinset := List.toFinset_eq_of_perm _ _ hP
  have hcov : ∀ e, e ∈ L' ∨ MSTUB.Supported ends w L'.toFinset e := by
    intro e
    rw [htf]
    rcases hBs e with h | h
    · exact Or.inl (hP.mem_iff.mpr h)
    · exact Or.inr h
  obtain ⟨hfor, hsup⟩ := hkr w L' hSo hcov
  have heval : (CGBoruvkaSketch.bind B (fun L =>
      CGBoruvkaSketch.bind (S L) (fun L' => .leaf (kr L')))).eval w = kr L' := by
    rw [CGBoruvkaSketch.eval_bind, ← hLdef, CGBoruvkaSketch.eval_bind, ← hL'def]
    rfl
  refine ⟨?_, ?_⟩
  · rw [CGBoruvkaSketch.cost_bind, ← hLdef, CGBoruvkaSketch.cost_bind, ← hL'def]
    simp only [MSTUB.DTree.cost, add_zero]
    have hlenm : L.length ≤ m := by
      have := hBn.length_le_card
      simpa using this
    have hlog : Nat.log 2 L.length ≤ 2 * Nat.log 2 n + 1 :=
      (Nat.log_mono_right hBl).trans (CGBoruvkaSketch.log_sq_le n)
    have h1 : C * L.length * (Nat.log 2 L.length + 1) ≤ C * m * (2 * (Nat.log 2 n + 1)) := by
      apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hlenm)
      omega
    have h2 : m ≤ m * (Nat.log 2 n + 1) := Nat.le_mul_of_pos_right _ (by omega)
    calc B.cost w + (S L).cost w ≤ m + C * m * (2 * (Nat.log 2 n + 1)) := by omega
      _ ≤ (2 * C + 1) * m * (Nat.log 2 n + 1) := by nlinarith
  · rw [heval]
    exact MSTUB.msf_of_supported ends w _ hfor hsup
