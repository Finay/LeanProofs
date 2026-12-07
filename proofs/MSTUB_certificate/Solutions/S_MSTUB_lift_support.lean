import Definitions.Def_MSTUB_Pref
open Classical

namespace MSTUB.CertAux

variable {n m : ℕ}

theorem adj_symm (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) {x y : Fin n}
    (h : MSTUB.Adj ends S x y) : MSTUB.Adj ends S y x := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, h.symm⟩

theorem conn_symm (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) {x y : Fin n}
    (h : MSTUB.Conn ends S x y) : MSTUB.Conn ends S y x := by
  unfold MSTUB.Conn at *
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (adj_symm ends S hab) ih

theorem conn_mono (ends : Fin m → Fin n × Fin n) {S T : Finset (Fin m)} (hST : S ⊆ T)
    {x y : Fin n} (h : MSTUB.Conn ends S x y) : MSTUB.Conn ends T x y :=
  by
  unfold MSTUB.Conn at *
  induction h with
  | refl => exact .refl
  | tail _ hab ih =>
    obtain ⟨e, he, h⟩ := hab
    exact ih.tail ⟨e, hST he, h⟩

theorem conn_thr (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ) (S : Finset (Fin m))
    {a b : ℝ} (hab : a ≤ b) {x y : Fin n}
    (h : MSTUB.Conn ends (S.filter (fun f => w f ≤ a)) x y) :
    MSTUB.Conn ends (S.filter (fun f => w f ≤ b)) x y := by
  refine conn_mono ends ?_ h
  intro f hf
  simp only [Finset.mem_filter] at hf ⊢
  exact ⟨hf.1, hf.2.trans hab⟩

/-- An edge `s` incident to `x` whose other endpoint is `y` joins `x` and `y`. -/
theorem ends_of_other (ends : Fin m → Fin n × Fin n) {x y : Fin n} {s : Fin m}
    (hinc : (ends s).1 = x ∨ (ends s).2 = x) (ho : MSTUB.other ends x s = y) :
    ends s = (x, y) ∨ ends s = (y, x) := by
  unfold MSTUB.other at ho
  split_ifs at ho with h1
  · left; ext <;> simp_all
  · right
    rcases hinc with h | h
    · exact absurd h h1
    · ext <;> simp_all

/-- The spoke `a` of `x` joins `x` to its portal at the spoke's weight. -/
theorem conn_spoke (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ) (S : Finset (Fin m))
    {x : Fin n} {a : Fin m} (hinc : (ends a).1 = x ∨ (ends a).2 = x)
    (hc : MSTUB.Conn ends (S.filter (fun f => w f ≤ w a)) (ends a).1 (ends a).2) :
    MSTUB.Conn ends (S.filter (fun f => w f ≤ w a)) x (MSTUB.other ends x a) := by
  rcases ends_of_other ends hinc rfl with h | h
  · rw [h] at hc; exact hc
  · rw [h] at hc; exact conn_symm ends _ hc

end MSTUB.CertAux

open MSTUB.CertAux in
theorem CGSol.S_MSTUB_lift_support.solution {n m p k : ℕ} (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ)
    (S : Finset (Fin m)) (σ : Fin n → Option (Fin m))
    (hspoke : ∀ v s, σ v = some s →
      MSTUB.Conn ends (S.filter (fun f => w f ≤ w s)) (ends s).1 (ends s).2)
    (hσ : MSTUB.IsSpokes ends σ)
    (ends' : Fin k → Fin p × Fin p) (ι : Fin p → Fin n) (lab : Fin k → Fin m)
    (F' : Finset (Fin k))
    (hproj : ∀ j ∈ F', ∃ a b, σ (ends (lab j)).1 = some a ∧ σ (ends (lab j)).2 = some b ∧
      ι (ends' j).1 = MSTUB.other ends (ends (lab j)).1 a ∧
      ι (ends' j).2 = MSTUB.other ends (ends (lab j)).2 b ∧
      w a ≤ w (lab j) ∧ w b ≤ w (lab j))
    (hlab : ∀ j ∈ F', lab j ∈ S)
    (e : Fin m) (a b : Fin m) (ha : σ (ends e).1 = some a) (hb : σ (ends e).2 = some b)
    (x' y' : Fin p) (hx' : ι x' = MSTUB.other ends (ends e).1 a)
    (hy' : ι y' = MSTUB.other ends (ends e).2 b) (W : ℝ)
    (hchild : MSTUB.Conn ends' (F'.filter (fun j => w (lab j) ≤ W)) x' y') :
    MSTUB.Conn ends (S.filter (fun f => w f ≤ max W (max (w a) (w b)))) (ends e).1 (ends e).2 := by
  -- a spoke `s` of `x` joins `x` to its portal below any threshold `≥ w s`
  have spoke : ∀ x s (T : ℝ), σ x = some s → w s ≤ T →
      MSTUB.Conn ends (S.filter (fun f => w f ≤ T)) x (MSTUB.other ends x s) := fun x s T hs hT =>
    conn_thr ends w S hT (conn_spoke ends w S (hσ x s hs) (hspoke x s hs))
  -- each child-forest edge of weight `≤ W` lifts to a walk below `W` between its portals
  have edge : ∀ j ∈ F', w (lab j) ≤ W →
      MSTUB.Conn ends (S.filter (fun f => w f ≤ W)) (ι (ends' j).1) (ι (ends' j).2) := by
    intro j hj hjW
    obtain ⟨a, b, ha, hb, h1, h2, hwa, hwb⟩ := hproj j hj
    rw [h1, h2]
    have hmid : MSTUB.Conn ends (S.filter (fun f => w f ≤ W))
        (ends (lab j)).1 (ends (lab j)).2 := by
      refine Relation.ReflTransGen.single ⟨lab j, ?_, Or.inl rfl⟩
      simp only [Finset.mem_filter]; exact ⟨hlab j hj, hjW⟩
    exact (conn_symm ends _ (spoke _ a W ha (hwa.trans hjW))).trans
      (hmid.trans (spoke _ b W hb (hwb.trans hjW)))
  have hlift : MSTUB.Conn ends (S.filter (fun f => w f ≤ W)) (ι x') (ι y') := by
    unfold MSTUB.Conn at hchild
    clear hx' hy'
    induction hchild with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih =>
      obtain ⟨j, hj, hxy⟩ := hab
      simp only [Finset.mem_filter] at hj
      refine ih.trans ?_
      rcases hxy with h | h
      · have := edge j hj.1 hj.2; rw [h] at this; exact this
      · have := edge j hj.1 hj.2; rw [h] at this; exact conn_symm ends _ this
  rw [hx', hy'] at hlift
  have hM1 : W ≤ max W (max (w a) (w b)) := le_max_left _ _
  have hM2 : w a ≤ max W (max (w a) (w b)) := (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : w b ≤ max W (max (w a) (w b)) := (le_max_right _ _).trans (le_max_right _ _)
  exact (spoke _ a _ ha hM2).trans ((conn_thr ends w S hM1 hlift).trans
    (conn_symm ends _ (spoke _ b _ hb hM3)))
