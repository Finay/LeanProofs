import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Definitions.Def_MSTUB_Rounds
import Definitions.Def_MSTUB_Cert
open Classical

theorem CGSol.S_MSTUB_bad_rounds_card.solution (t : ℕ) (a : ℕ → Bool) :
    ((Finset.range (t ^ 2)).filter (fun i => MSTUB.BadRound t a i)).card ≤ 2 * t := by
  set P := (Finset.range (t ^ 2)).filter
    (fun i => a i = false ∧ ∀ j, j < t ^ 2 → j / t = i / t → i < j → a j = true) with hP
  set Q := (Finset.range (t ^ 2)).filter
    (fun i => a i = true ∧ ∀ j, j < t ^ 2 → a j = true → j / t ≤ i / t) with hQ
  have hsub : (Finset.range (t ^ 2)).filter (fun i => MSTUB.BadRound t a i) ⊆ P ∪ Q := by
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨hr, hb⟩ := hi
    unfold MSTUB.BadRound at hb
    rcases hb with h | h
    · exact Finset.mem_union_left _ (by simp only [hP, Finset.mem_filter]; exact ⟨hr, h⟩)
    · exact Finset.mem_union_right _ (by simp only [hQ, Finset.mem_filter]; exact ⟨hr, h⟩)
  -- project-bad rounds: at most one per block
  have hPc : P.card ≤ t := by
    have hinj : Set.InjOn (fun i => i / t) (P : Set ℕ) := by
      intro i hi i' hi' hii'
      simp only [hP, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hi hi'
      simp only at hii'
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := hi.2.2 i' hi'.1 hii'.symm hlt
        rw [hi'.2.1] at this; exact absurd this (by decide)
      · have := hi'.2.2 i hi.1 hii' hlt
        rw [hi.2.1] at this; exact absurd this (by decide)
    have himg : P.image (fun i => i / t) ⊆ Finset.range t := by
      intro b hb
      simp only [Finset.mem_image, hP, Finset.mem_filter, Finset.mem_range] at hb
      obtain ⟨i, ⟨hi, -⟩, rfl⟩ := hb
      simp only [Finset.mem_range]
      have ht : 0 < t := by
        rcases Nat.eq_zero_or_pos t with h | h
        · subst h; simp at hi
        · exact h
      rw [Nat.div_lt_iff_lt_mul ht]
      simpa [sq] using hi
    calc P.card = (P.image (fun i => i / t)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range t).card := Finset.card_le_card himg
      _ = t := Finset.card_range t
  -- find-bad rounds: all in one block
  have hQc : Q.card ≤ t := by
    rcases Q.eq_empty_or_nonempty with h | ⟨i0, hi0⟩
    · rw [h]; simp
    · have hsubQ : Q ⊆ Finset.Ico (i0 / t * t) (i0 / t * t + t) := by
        intro i hi
        simp only [hQ, Finset.mem_filter, Finset.mem_range] at hi hi0
        have h1 := hi.2.2 i0 hi0.1 hi0.2.1
        have h2 := hi0.2.2 i hi.1 hi.2.1
        have heq : i / t = i0 / t := le_antisymm h2 h1
        simp only [Finset.mem_Ico]
        rw [← heq]
        have ht : 0 < t := by
          rcases Nat.eq_zero_or_pos t with h | h
          · subst h; simp at hi
          · exact h
        constructor
        · exact Nat.div_mul_le_self i t
        · have := Nat.lt_div_mul_add (a := i) ht
          linarith
      calc Q.card ≤ (Finset.Ico (i0 / t * t) (i0 / t * t + t)).card := Finset.card_le_card hsubQ
        _ = t := by simp
  calc _ ≤ (P ∪ Q).card := Finset.card_le_card hsub
    _ ≤ P.card + Q.card := Finset.card_union_le P Q
    _ ≤ 2 * t := by omega
