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
theorem CGSol.S_MSTUB_batch_guarantee.solution {n m : ℕ} (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ)
    (B : Finset (Fin m)) (k : ℕ) (sel fail : Fin n → Finset (Fin m))
    (hinc : ∀ v, ∀ s ∈ sel v, (ends s).1 = v ∨ (ends s).2 = v)
    (hsel : ∀ v, ∀ e ∈ B, ((ends e).1 = v ∨ (ends e).2 = v) → e ∉ fail v →
      (∃ s ∈ sel v, MSTUB.other ends v s = MSTUB.other ends v e ∧ w s ≤ w e) ∨
        ((sel v).card = k ∧ ∀ s ∈ sel v, w s ≤ w e))
    (Fnew : Finset (Fin m))
    (hF : ∀ (a : ℝ) (x y : Fin n),
      MSTUB.Conn ends ((Finset.univ.biUnion sel).filter (fun f => w f ≤ a)) x y →
        MSTUB.Conn ends (Fnew.filter (fun f => w f ≤ a)) x y)
    (σ : Fin n → Option (Fin m))
    (hσ : ∀ v, (sel v).card = k → ∃ s c, σ v = some s ∧ c ∈ sel v ∧ w s ≤ w c) :
    ∀ e ∈ B, (∀ v, e ∉ fail v) →
      MSTUB.Supported ends w Fnew e ∨
        ∃ a b, σ (ends e).1 = some a ∧ σ (ends e).2 = some b ∧ w a ≤ w e ∧ w b ≤ w e := by
  intro e he hfail
  unfold MSTUB.Supported
  by_cases huv : (ends e).1 = (ends e).2
  · left; rw [huv]; exact Relation.ReflTransGen.refl
  -- a selected edge at `x` towards `y`, no heavier than `e`, joins `x` and `y` in `F_new`
  have step : ∀ x y s, s ∈ sel x → MSTUB.other ends x s = y → w s ≤ w e →
      MSTUB.Adj ends ((Finset.univ.biUnion sel).filter (fun f => w f ≤ w e)) x y := by
    intro x y s hs ho hw
    refine ⟨s, ?_, ends_of_other ends (hinc x s hs) ho⟩
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨⟨x, hs⟩, hw⟩
  have ou : MSTUB.other ends (ends e).1 e = (ends e).2 := by simp [MSTUB.other]
  have ov : MSTUB.other ends (ends e).2 e = (ends e).1 := by
    simp only [MSTUB.other]; rw [if_neg huv]
  rcases hsel (ends e).1 e he (Or.inl rfl) (hfail _) with ⟨s, hs, ho, hw⟩ | ⟨hcu, hwu⟩
  · left
    exact hF _ _ _ (Relation.ReflTransGen.single (step _ _ s hs (ho.trans ou) hw))
  rcases hsel (ends e).2 e he (Or.inr rfl) (hfail _) with ⟨s, hs, ho, hw⟩ | ⟨hcv, hwv⟩
  · left
    exact hF _ _ _ (Relation.ReflTransGen.single
      (adj_symm ends _ (step _ _ s hs (ho.trans ov) hw)))
  right
  obtain ⟨a, c, ha, hc, hac⟩ := hσ _ hcu
  obtain ⟨b, d, hb, hd, hbd⟩ := hσ _ hcv
  exact ⟨a, b, ha, hb, hac.trans (hwu c hc), hbd.trans (hwv d hd)⟩
