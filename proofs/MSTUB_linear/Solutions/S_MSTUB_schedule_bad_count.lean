import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.Def_MSTUB_Rounds
import Theorems.Thm_MSTUB_good_schedule
import Theorems.Thm_MSTUB_bad_rounds_card
import Theorems.Thm_MSTUB_round_state_count
import Theorems.Thm_MSTUB_pref_patterns
open Classical

namespace MSTUB.SchedAux

lemma badRound_of_agree (t : ℕ) (a b : ℕ → Bool) (i : ℕ) (hi : i < t ^ 2)
    (hab : ∀ j, j < t ^ 2 → a j = b j) (h : MSTUB.BadRound t a i) : MSTUB.BadRound t b i := by
  unfold MSTUB.BadRound at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact ⟨by rw [← hab i hi]; exact h1, fun j hj h3 h4 => by rw [← hab j hj]; exact h2 j hj h3 h4⟩
  · right
    exact ⟨by rw [← hab i hi]; exact h1, fun j hj h3 => h2 j hj (by rw [hab j hj]; exact h3)⟩

/-- Round states: spokes, a forest, and a realised preference vector. -/
abbrev St (p k : ℕ) := (Fin p → Option (Fin k)) × Finset (Fin k) × (Fin k → Bool)

/-- Preference vectors realised by some injective weighting, for fixed spokes and forest. -/
noncomputable def V {p k : ℕ} (ends : Fin k → Fin p × Fin p) (σ : Fin p → Option (Fin k))
    (F : Finset (Fin k)) : Finset (Fin k → Bool) :=
  Finset.univ.filter (fun v => ∃ w : Fin k → ℝ, Function.Injective w ∧
    ∀ e, v e = MSTUB.pref ends w σ F e)

noncomputable def S {p k : ℕ} (ends : Fin k → Fin p × Fin p) : Finset (St p k) :=
  Finset.univ.filter (fun s => MSTUB.IsSpokes ends s.1 ∧ MSTUB.IsForest ends s.2.1 ∧
    ∃ w : Fin k → ℝ, Function.Injective w ∧ ∀ e, s.2.2 e = MSTUB.pref ends w s.1 s.2.1 e)

lemma V_card {p k : ℕ} (ends : Fin k → Fin p × Fin p) (σ : Fin p → Option (Fin k))
    (hσ : MSTUB.IsSpokes ends σ) (F : Finset (Fin k)) (hF : MSTUB.IsForest ends F) :
    (V ends σ F).card ≤ (2 * p + k).choose k := by
  have h := MSTUB.pref_patterns ends σ hσ F hF Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h
  refine le_trans ?_ h
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun v (e : (Finset.univ : Finset (Fin k))) => v e.1) ?_ ?_
  · intro v hv
    simp only [V, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv
    obtain ⟨w, hw, hv⟩ := hv
    exact ⟨w, hw, fun e => hv e.1⟩
  · intro v _ v' _ hvv
    funext e
    exact congrFun hvv ⟨e, Finset.mem_univ e⟩

lemma S_card {p k : ℕ} (ends : Fin k → Fin p × Fin p) :
    (S ends).card ≤ (Finset.univ.filter (fun σ : Fin p → Option (Fin k) => MSTUB.IsSpokes ends σ)).card *
        (Finset.univ.filter (fun F : Finset (Fin k) => MSTUB.IsForest ends F)).card *
        (2 * p + k).choose k := by
  set A := Finset.univ.filter (fun σ : Fin p → Option (Fin k) => MSTUB.IsSpokes ends σ)
  set B := Finset.univ.filter (fun F : Finset (Fin k) => MSTUB.IsForest ends F)
  have hsub : S ends ⊆ (A ×ˢ B).biUnion
      (fun x => (V ends x.1 x.2).image (fun v => ((x.1, x.2, v) : St p k))) := by
    intro s hs
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨h1, h2, h3⟩ := hs
    rw [Finset.mem_biUnion]
    refine ⟨(s.1, s.2.1), ?_, ?_⟩
    · simp [A, B, h1, h2]
    · rw [Finset.mem_image]
      exact ⟨s.2.2, by simp [V, h3], rfl⟩
  calc (S ends).card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ A ×ˢ B, ((V ends x.1 x.2).image (fun v => ((x.1, x.2, v) : St p k))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ x ∈ A ×ˢ B, (2 * p + k).choose k := by
        apply Finset.sum_le_sum
        intro x hx
        rw [Finset.mem_product] at hx
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact le_trans Finset.card_image_le (V_card ends x.1 hx.1 x.2 hx.2)
    _ = A.card * B.card * (2 * p + k).choose k := by
        rw [Finset.sum_const, Finset.card_product, smul_eq_mul]

lemma S_pos {p k : ℕ} (ends : Fin k → Fin p × Fin p) : 0 < (S ends).card := by
  apply Finset.card_pos.mpr
  refine ⟨((fun _ => none), ∅, fun e => MSTUB.pref ends (fun e => (e : ℝ)) (fun _ => none) ∅ e), ?_⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, ?_, fun e => (e : ℝ), ?_, fun e => rfl⟩
  · intro v e h; simp at h
  · intro e he; simp at he
  · intro a b h
    have h' : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) := h
    exact Fin.ext (by exact_mod_cast h')

end MSTUB.SchedAux

open MSTUB.SchedAux in
theorem CGSol.S_MSTUB_schedule_bad_count.solution : ∃ c : ℝ, 0 ≤ c ∧ ∀ (p k t : ℕ), 0 < t →
    ∀ ends : Fin k → Fin p × Fin p, ∃ ρ : Fin k → ℕ, (∀ e, ρ e < t ^ 2) ∧
      ∀ w : Fin k → ℝ, Function.Injective w →
      ∀ (σs : ℕ → Fin p → Option (Fin k)) (Fs : ℕ → Finset (Fin k)),
        (∀ i, MSTUB.IsSpokes ends (σs i)) → (∀ i, MSTUB.IsForest ends (Fs i)) →
        ((Finset.univ.filter (fun e =>
            MSTUB.BadRound t (fun i => MSTUB.pref ends w (σs i) (Fs i) e) (ρ e))).card : ℝ)
            * Real.log 2
          ≤ c * (t : ℝ) ^ 2 * (p + Real.sqrt (k * p)) + 2 * k / t := by
  obtain ⟨c, hc⟩ := MSTUB.round_state_count
  refine ⟨max c 0, le_max_right _ _, ?_⟩
  intro p k t ht ends
  -- histories
  let Ht := Fin (t ^ 2) → (S ends)
  let h := Fintype.card Ht
  have hh_eq : h = (S ends).card ^ (t ^ 2) := by
    simp [h, Ht, Fintype.card_fun, Fintype.card_coe]
  have hSpos := S_pos ends
  have hh : 0 < h := by rw [hh_eq]; exact Nat.pow_pos hSpos
  let eqv := Fintype.equivFin Ht
  let ext : Ht → Fin k → ℕ → Bool := fun Hs e j =>
    if hj : j < t ^ 2 then (Hs ⟨j, hj⟩).1.2.2 e else false
  let bad : Fin h → Fin k → Finset (Fin (t ^ 2)) := fun H e =>
    Finset.univ.filter (fun i : Fin (t ^ 2) => MSTUB.BadRound t (ext (eqv.symm H) e) i)
  have hbad : ∀ H e, (bad H e).card ≤ 2 * t := by
    intro H e
    refine le_trans ?_ (MSTUB.bad_rounds_card t (ext (eqv.symm H) e))
    refine Finset.card_le_card_of_injOn (fun i => i.val) ?_ ?_
    · intro i hi
      simp only [bad, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      exact ⟨i.2, hi⟩
    · intro i _ j _ hij; exact Fin.ext hij
  obtain ⟨ρ', hρ'⟩ := MSTUB.good_schedule t k h ht hh bad hbad
  refine ⟨fun e => (ρ' e).val, fun e => (ρ' e).2, ?_⟩
  intro w hw σs Fs hσ hF
  let Hs : Ht := fun i => ⟨(σs i, Fs i, fun e => MSTUB.pref ends w (σs i) (Fs i) e), by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hσ i, hF i, w, hw, fun e => rfl⟩⟩
  have hspec := hρ' (eqv Hs)
  have hsub : Finset.univ.filter (fun e =>
      MSTUB.BadRound t (fun i => MSTUB.pref ends w (σs i) (Fs i) e) (ρ' e).val) ⊆
      Finset.univ.filter (fun e => ρ' e ∈ bad (eqv Hs) e) := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    refine badRound_of_agree t _ _ _ (ρ' e).2 ?_ he
    intro j hj
    simp [ext, hj, Hs]
  have hX : ((Finset.univ.filter (fun e =>
      MSTUB.BadRound t (fun i => MSTUB.pref ends w (σs i) (Fs i) e) (ρ' e).val)).card : ℝ)
        * Real.log 2 ≤ Real.log h + 2 * k / t := by
    refine le_trans ?_ hspec
    have hl : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have : ((Finset.univ.filter (fun e =>
      MSTUB.BadRound t (fun i => MSTUB.pref ends w (σs i) (Fs i) e) (ρ' e).val)).card : ℝ) ≤
      ((Finset.univ.filter (fun e => ρ' e ∈ bad (eqv Hs) e)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact mul_le_mul_of_nonneg_right this hl
  refine le_trans hX ?_
  have hlogS : Real.log ((S ends).card : ℝ) ≤ max c 0 * (p + Real.sqrt (k * p)) := by
    have h1 := hc p k ends
    have hle : ((S ends).card : ℝ) ≤
        (((Finset.univ.filter (fun σ : Fin p → Option (Fin k) => MSTUB.IsSpokes ends σ)).card *
          (Finset.univ.filter (fun F : Finset (Fin k) => MSTUB.IsForest ends F)).card *
          (2 * p + k).choose k : ℕ) : ℝ) := by exact_mod_cast S_card ends
    have hpos : (0 : ℝ) < (S ends).card := by exact_mod_cast hSpos
    have hY : (0 : ℝ) ≤ p + Real.sqrt (k * p) := by positivity
    calc Real.log ((S ends).card : ℝ) ≤ _ := Real.log_le_log hpos hle
      _ ≤ c * (p + Real.sqrt (k * p)) := h1
      _ ≤ max c 0 * (p + Real.sqrt (k * p)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hY
  have hlogh : Real.log (h : ℝ) = ((t ^ 2 : ℕ) : ℝ) * Real.log ((S ends).card : ℝ) := by
    rw [hh_eq, Nat.cast_pow, Real.log_pow]
  have ht2 : (0 : ℝ) ≤ ((t ^ 2 : ℕ) : ℝ) := by positivity
  have : Real.log (h : ℝ) ≤ max c 0 * (t : ℝ) ^ 2 * (p + Real.sqrt (k * p)) := by
    rw [hlogh]
    calc ((t ^ 2 : ℕ) : ℝ) * Real.log ((S ends).card : ℝ)
        ≤ ((t ^ 2 : ℕ) : ℝ) * (max c 0 * (p + Real.sqrt (k * p))) :=
          mul_le_mul_of_nonneg_left hlogS ht2
      _ = max c 0 * (t : ℝ) ^ 2 * (p + Real.sqrt (k * p)) := by push_cast; ring
  linarith
