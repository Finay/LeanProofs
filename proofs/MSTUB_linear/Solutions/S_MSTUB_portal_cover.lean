import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Definitions.Def_MSTUB_Defs

namespace CGPortalCover

theorem aux (n r : ℕ) (hr : 0 < r) (S : Fin n → Finset (Fin n)) :
    ∀ k : ℕ, ∀ J : Finset (Fin n), (∀ v ∈ J, (S v).card = r ^ 2) → J.card = k →
      ∃ P : Finset (Fin n), P.card * r ≤ J.card + n ∧ ∀ v ∈ J, (S v ∩ P).Nonempty := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro J hJ hk
  by_cases hx : ∃ x : Fin n, r ≤ (J.filter (fun v => x ∈ S v)).card
  · obtain ⟨x, hxr⟩ := hx
    set J' := J.filter (fun v => x ∉ S v) with hJ'
    have hsplit := Finset.card_filter_add_card_filter_not (s := J) (fun v => x ∈ S v)
    rw [← hJ'] at hsplit
    have hlt : J'.card < k := by omega
    obtain ⟨P', hP'c, hP'⟩ := ih _ hlt J' (fun v hv => hJ v (Finset.mem_filter.mp hv).1) rfl
    refine ⟨insert x P', ?_, ?_⟩
    · have h1 := Finset.card_insert_le x P'
      have h2 : (insert x P').card * r ≤ (P'.card + 1) * r := Nat.mul_le_mul_right r h1
      rw [Nat.add_mul, one_mul] at h2
      omega
    · intro v hv
      by_cases hxv : x ∈ S v
      · exact ⟨x, Finset.mem_inter.mpr ⟨hxv, Finset.mem_insert_self x P'⟩⟩
      · obtain ⟨y, hy⟩ := hP' v (Finset.mem_filter.mpr ⟨hv, hxv⟩)
        obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
        exact ⟨y, Finset.mem_inter.mpr ⟨hy1, Finset.mem_insert_of_mem hy2⟩⟩
  · simp only [not_exists, not_le] at hx
    -- double counting the incidences between `J` and the vertices
    have hdc : ∑ v ∈ J, (Finset.univ.filter (fun x => x ∈ S v)).card =
        ∑ x : Fin n, (J.filter (fun v => x ∈ S v)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v x => x ∈ S v)
    have hl : ∑ v ∈ J, (Finset.univ.filter (fun x => x ∈ S v)).card = J.card * r ^ 2 := by
      rw [Finset.sum_congr rfl (fun v hv => by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hJ v hv])]
      simp
    have hr' : ∑ x : Fin n, (J.filter (fun v => x ∈ S v)).card ≤ n * (r - 1) := by
      calc ∑ x : Fin n, (J.filter (fun v => x ∈ S v)).card ≤ ∑ _x : Fin n, (r - 1) :=
            Finset.sum_le_sum (fun x _ => by have := hx x; omega)
        _ = n * (r - 1) := by simp
    have hJr : J.card * r ≤ n := by
      by_contra hc
      push Not at hc
      have h1 : n * r < J.card * r * r := Nat.mul_lt_mul_of_pos_right hc hr
      have h2 : n * (r - 1) ≤ n * r := Nat.mul_le_mul_left n (Nat.sub_le r 1)
      have h3 : J.card * r ^ 2 ≤ n * (r - 1) := by rw [← hl, hdc]; exact hr'
      rw [pow_two, ← mul_assoc] at h3
      omega
    classical
    let f : Fin n → Fin n := fun v => if h : (S v).Nonempty then h.choose else v
    refine ⟨J.image f, ?_, ?_⟩
    · have := Nat.mul_le_mul_right r (Finset.card_image_le (s := J) (f := f))
      omega
    · intro v hv
      have hne : (S v).Nonempty := by
        rw [← Finset.card_pos, hJ v hv]; positivity
      refine ⟨f v, Finset.mem_inter.mpr ⟨?_, Finset.mem_image_of_mem f hv⟩⟩
      simp only [f, dif_pos hne]
      exact hne.choose_spec

end CGPortalCover

theorem CGSol.S_MSTUB_portal_cover.solution (n r : ℕ) (hr : 0 < r) (I : Finset (Fin n))
    (S : Fin n → Finset (Fin n)) (hS : ∀ v ∈ I, (S v).card = r ^ 2) :
    ∃ P : Finset (Fin n), P.card * r ≤ 2 * n ∧ ∀ v ∈ I, (S v ∩ P).Nonempty := by
  obtain ⟨P, hP, hcov⟩ := CGPortalCover.aux n r hr S _ I hS rfl
  refine ⟨P, ?_, hcov⟩
  have : I.card ≤ n := by simpa using Finset.card_le_univ I
  omega
