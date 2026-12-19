import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Definitions.Def_E786_DisproofDefs

open E786

/-- The values `t ∈ [1,K]` with `z t ∉ A`, where `z K ≤ N`, inject into the deleted multiples of `z`. -/
lemma E786.fail_card_le (A : Finset ℕ) (N z K : ℕ) (hz : 0 < z) (hK : z * K ≤ N) :
    ((Finset.Icc 1 K).filter (fun t => z * t ∉ A)).card ≤ defect A N z := by
  unfold defect
  rw [← Finset.card_image_of_injective _ (mul_right_injective₀ (Nat.pos_iff_ne_zero.mp hz))]
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hn
  obtain ⟨t, ⟨⟨ht1, htK⟩, htA⟩, rfl⟩ := hn
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
  refine ⟨⟨⟨?_, ?_⟩, htA⟩, dvd_mul_right z t⟩
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp hz) (by omega))
  · calc z * t ≤ z * K := Nat.mul_le_mul_left z htK
      _ ≤ N := hK

theorem CGSol.S_E786_witnesses_lower.solution (d : ℕ) (A : Finset ℕ) (N x y r : ℕ) (hd : 0 < d) (hx : 0 < x)
    (hxy : x ≤ y) (hr : y ≤ r * x) (hgx : Good d A N x) (hgy : Good d A N y) :
    (N : ℝ) / y * (1 - (1 + r : ℝ) / d) - 1 ≤ (witnesses A N x y).card := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  set K := N / y with hKdef
  have hyK : y * K ≤ N := Nat.mul_div_le N y
  have hxK : x * K ≤ N := le_trans (Nat.mul_le_mul_right K hxy) hyK
  have hKN : K ≤ N := le_trans (Nat.le_mul_of_pos_left K hy) hyK
  -- counting
  set T := Finset.Icc 1 K
  have hsub : T.filter (fun t => x * t ∈ A ∧ y * t ∈ A) ⊆ witnesses A N x y := by
    intro t ht
    simp only [T, Finset.mem_filter, Finset.mem_Icc] at ht
    simp only [witnesses, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨ht.1.1, le_trans ht.1.2 hKN⟩, ht.2⟩
  have hcover : T ⊆ T.filter (fun t => x * t ∈ A ∧ y * t ∈ A) ∪
      (T.filter (fun t => x * t ∉ A) ∪ T.filter (fun t => y * t ∉ A)) := by
    intro t ht
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h1 : x * t ∈ A <;> by_cases h2 : y * t ∈ A <;> simp_all
  have hFx := E786.fail_card_le A N x K hx hxK
  have hFy := E786.fail_card_le A N y K hy hyK
  have hcount : K ≤ (witnesses A N x y).card + defect A N x + defect A N y := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (T.filter (fun t => x * t ∈ A ∧ y * t ∈ A))
      (T.filter (fun t => x * t ∉ A) ∪ T.filter (fun t => y * t ∉ A))
    have h3 := Finset.card_union_le (T.filter (fun t => x * t ∉ A))
      (T.filter (fun t => y * t ∉ A))
    have h4 := Finset.card_le_card hsub
    simp only [T, Nat.card_Icc, Nat.add_sub_cancel] at h1 h2 h3 h4 hFx hFy ⊢
    omega
  -- defect bounds
  have hDx : d * y * defect A N x ≤ r * N := by
    have := hgx
    unfold Good at this
    calc d * y * defect A N x ≤ d * (r * x) * defect A N x := by gcongr
      _ = r * (d * x * defect A N x) := by ring
      _ ≤ r * N := Nat.mul_le_mul_left r this
  have hDy : d * y * defect A N y ≤ N := hgy
  -- floor bound
  have hKlt : N < y * (K + 1) := by
    have := Nat.lt_mul_div_succ N hy
    simpa [hKdef] using this
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  have hKlt' : (N : ℝ) < y * (K + 1) := by exact_mod_cast hKlt
  have hDx' : (d : ℝ) * y * defect A N x ≤ r * N := by exact_mod_cast hDx
  have hDy' : (d : ℝ) * y * defect A N y ≤ N := by exact_mod_cast hDy
  have hcount' : (K : ℝ) ≤ (witnesses A N x y).card + defect A N x + defect A N y := by
    exact_mod_cast hcount
  have e1 : (N : ℝ) / y - 1 < K := by
    rw [div_sub_one hyR.ne', div_lt_iff₀ hyR]; linarith
  have e2 : (defect A N x : ℝ) ≤ r * N / (d * y) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have e3 : (defect A N y : ℝ) ≤ N / (d * y) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have e4 : (N : ℝ) / y * (1 - (1 + r : ℝ) / d) = N / y - N / (d * y) - r * N / (d * y) := by
    field_simp
    ring
  rw [e4]
  linarith
