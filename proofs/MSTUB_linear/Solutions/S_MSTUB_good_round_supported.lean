import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Definitions.Def_MSTUB_Rounds
import Definitions.Def_MSTUB_Cert
open Classical

namespace MSTUB.GoodAux

variable {p k : ℕ} (ends : Fin k → Fin p × Fin p)

theorem conn_symm {S : Finset (Fin k)} {x y : Fin p}
    (h : MSTUB.Conn ends S x y) : MSTUB.Conn ends S y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨e, he, h⟩ := hab
    exact Relation.ReflTransGen.head ⟨e, he, h.symm⟩ ih

theorem conn_thr (w : Fin k → ℝ) (S : Finset (Fin k)) {a b : ℝ} (hab : a ≤ b) {x y : Fin p}
    (h : MSTUB.Conn ends (S.filter (fun f => w f ≤ a)) x y) :
    MSTUB.Conn ends (S.filter (fun f => w f ≤ b)) x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab' ih =>
    obtain ⟨e, he, h⟩ := hab'
    simp only [Finset.mem_filter] at he
    exact ih.tail ⟨e, Finset.mem_filter.2 ⟨he.1, he.2.trans hab⟩, h⟩

/-- Two rounds in the same block, with no block boundary in between. -/
theorem no_boundary {t i j : ℕ} (ht : 0 < t) (hji : j ≤ i) (h : (i + 1) / t = j / t) :
    (i + 1) % t ≠ 0 := by
  intro h0
  have hi : i / t = j / t := le_antisymm (h ▸ Nat.div_le_div_right (Nat.le_succ i))
    (Nat.div_le_div_right hji)
  have e1 := Nat.div_add_mod i t
  have e2 := Nat.div_add_mod (i + 1) t
  rw [h0, h, ← hi] at e2
  have := Nat.mod_lt i ht
  generalize t * (i / t) = A at e1 e2
  omega

end MSTUB.GoodAux

open MSTUB.GoodAux in
theorem CGSol.S_MSTUB_good_round_supported.solution {p k : ℕ} (ends : Fin k → Fin p × Fin p) (w : Fin k → ℝ)
    (t : ℕ) (σ : ℕ → Fin p → Option (Fin k)) (Fs : ℕ → Finset (Fin k))
    (hmono : ∀ i (x : ℝ) u v, MSTUB.Conn ends ((Fs i).filter (fun f => w f ≤ x)) u v →
      MSTUB.Conn ends ((Fs (i + 1)).filter (fun f => w f ≤ x)) u v)
    (hblock : ∀ i, (i + 1) % t ≠ 0 → σ (i + 1) = σ i)
    (hspoke : ∀ i v s, σ i v = some s →
      MSTUB.Conn ends ((Fs i).filter (fun f => w f ≤ w s)) v (MSTUB.other ends v s))
    (hpersist : ∀ i v s, σ i v = some s → ∃ s', σ (i + 1) v = some s' ∧ w s' ≤ w s)
    (e : Fin k) (j : ℕ) (hj : j < t ^ 2) :
    let a : ℕ → Bool := fun i => MSTUB.pref ends w (σ i) (Fs i) e
    let u := (ends e).1
    let v := (ends e).2
    ((a j = true →
        MSTUB.Supported ends w (Fs ((j / t + 1) * t)) e ∨
        ∃ su sv, σ ((j / t + 1) * t) u = some su ∧ σ ((j / t + 1) * t) v = some sv ∧
          w su ≤ w e ∧ w sv ≤ w e) →
      (a j = false → ∀ su sv, σ j u = some su → σ j v = some sv →
        MSTUB.Conn ends ((Fs (j + 1)).filter (fun f => w f ≤ max (w e) (max (w su) (w sv)))) u v) →
      ¬ MSTUB.BadRound t a j → MSTUB.Supported ends w (Fs (t ^ 2)) e) ∧
    (a j = false → ∀ su sv, σ j u = some su → σ j v = some sv → w e < max (w su) (w sv) →
      MSTUB.Conn ends ((Fs (j + 1)).filter (fun f => w f ≤ max (w su) (w sv))) u v →
      MSTUB.BadRound t a j) := by
  intro a u v
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp at hj
    · exact h
  -- connectivity persists to later rounds
  have mono_iter : ∀ i i', i ≤ i' → ∀ (x : ℝ) y z,
      MSTUB.Conn ends ((Fs i).filter (fun f => w f ≤ x)) y z →
      MSTUB.Conn ends ((Fs i').filter (fun f => w f ≤ x)) y z := by
    intro i i' hii'
    induction i', hii' using Nat.le_induction with
    | base => exact fun _ _ _ h => h
    | succ i' _ ih => exact fun x y z h => hmono i' x y z (ih x y z h)
  -- spokes persist and never get heavier
  have persist_iter : ∀ i i', i ≤ i' → ∀ y s, σ i y = some s →
      ∃ s', σ i' y = some s' ∧ w s' ≤ w s := by
    intro i i' hii'
    induction i', hii' using Nat.le_induction with
    | base => exact fun y s h => ⟨s, h, le_rfl⟩
    | succ i' _ ih =>
      intro y s h
      obtain ⟨s1, h1, hw1⟩ := ih y s h
      obtain ⟨s2, h2, hw2⟩ := hpersist i' y s1 h1
      exact ⟨s2, h2, hw2.trans hw1⟩
  -- spokes are constant inside a block
  have block_const : ∀ i, j ≤ i → i / t = j / t → σ i = σ j := by
    intro i hji
    induction i, hji using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ i hji ih =>
      intro hb
      have hi : i / t = j / t := le_antisymm (hb ▸ Nat.div_le_div_right (Nat.le_succ i))
        (Nat.div_le_div_right hji)
      rw [hblock i (no_boundary ht hji hb), ih hi]
  have pref_iff : ∀ i, a i = true ↔ MSTUB.PrefFind ends w (σ i) (Fs i) e := by
    intro i; simp [a, MSTUB.pref]
  -- if the projection's endpoints are joined at threshold `p(e)` after round `j`, every later
  -- round of the block prefers find
  have lastproj : ∀ su sv, σ j u = some su → σ j v = some sv →
      MSTUB.Conn ends ((Fs (j + 1)).filter (fun f => w f ≤ max (w su) (w sv))) u v →
      ∀ j2, j2 < t ^ 2 → j2 / t = j / t → j < j2 → a j2 = true := by
    intro su sv hsu hsv hc j2 _ hb hlt
    rw [pref_iff, block_const j2 hlt.le hb]
    have hc2 := mono_iter (j + 1) j2 hlt _ _ _ hc
    simp only [MSTUB.PrefFind]
    rw [hsu, hsv]
    exact Or.inr hc2
  refine ⟨?_, ?_⟩
  · intro hfind hproj hnotbad
    unfold MSTUB.Supported
    cases haj : a j with
    | false =>
      have hnf : ¬ MSTUB.PrefFind ends w (σ j) (Fs j) e := by
        rw [← pref_iff, haj]; simp
      cases hsu : σ j u with
      | none => exact absurd (by simp only [MSTUB.PrefFind]; rw [hsu]; trivial) hnf
      | some su =>
      cases hsv : σ j v with
      | none =>
        exact absurd (by simp only [MSTUB.PrefFind]; rw [hsu, hsv]; trivial) hnf
      | some sv =>
      have hc := hproj haj su sv hsu hsv
      by_cases hp : max (w su) (w sv) ≤ w e
      · rw [max_eq_left hp] at hc
        exact mono_iter (j + 1) (t ^ 2) (by omega) _ _ _ hc
      · push_neg at hp
        rw [max_eq_right hp.le] at hc
        exact absurd (Or.inl ⟨haj, lastproj su sv hsu hsv hc⟩) hnotbad
    | true =>
      have hb : (j / t + 1) * t ≤ t ^ 2 := by
        have : j / t < t := (Nat.div_lt_iff_lt_mul ht).2 (by rw [← pow_two]; exact hj)
        rw [pow_two]; exact Nat.mul_le_mul_right _ this
      rcases hfind haj with hs | ⟨su, sv, hsu, hsv, hwu, hwv⟩
      · exact mono_iter _ _ hb _ _ _ hs
      -- a later block prefers find
      have hlater : ∃ j2, j2 < t ^ 2 ∧ a j2 = true ∧ j / t < j2 / t := by
        by_contra hno
        push_neg at hno
        exact hnotbad (Or.inr ⟨haj, fun j2 hj2 ha2 => hno j2 hj2 ha2⟩)
      obtain ⟨j2, hj2, ha2, hlt⟩ := hlater
      have hbj2 : (j / t + 1) * t ≤ j2 :=
        (Nat.mul_le_mul_right _ hlt).trans (Nat.div_mul_le_self j2 t)
      obtain ⟨su', hsu', hwu'⟩ := persist_iter _ _ hbj2 u su hsu
      obtain ⟨sv', hsv', hwv'⟩ := persist_iter _ _ hbj2 v sv hsv
      have hpf := (pref_iff j2).1 ha2
      simp only [MSTUB.PrefFind] at hpf
      rw [hsu', hsv'] at hpf
      have hconn : MSTUB.Conn ends ((Fs j2).filter (fun f => w f ≤ w e)) u v := by
        rcases hpf with heq | hc
        · have h1 := conn_thr ends w _ (hwu'.trans hwu) (hspoke j2 u su' hsu')
          have h2 := conn_thr ends w _ (hwv'.trans hwv) (hspoke j2 v sv' hsv')
          rw [heq] at h1
          exact h1.trans (conn_symm ends h2)
        · exact conn_thr ends w _ (max_le (hwu'.trans hwu) (hwv'.trans hwv)) hc
      exact mono_iter _ _ hj2.le _ _ _ hconn
  · intro haj su sv hsu hsv _ hc
    exact Or.inl ⟨haj, lastproj su sv hsu hsv hc⟩
