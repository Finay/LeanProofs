import Mathlib.Tactic
import Mathlib.NumberTheory.SumTwoSquares

namespace CGSol.S_Legendre_ankeny_two_squares


/-- If `-m` is not a square mod `p`, then `p` divides `X^2 + m y^2` to an even power. -/
theorem ankeny_desc (p : ℕ) [hp : Fact p.Prime] (m : ℤ)
    (hns : ∀ w : ZMod p, w ^ 2 ≠ -(m : ZMod p)) :
    ∀ (M : ℕ), 0 < M → ∀ X y : ℤ, (M : ℤ) = X ^ 2 + m * y ^ 2 → Even (padicValNat p M) := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro hM X y hXY
  by_cases hpM : p ∣ M
  · have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    have hdvd : (p : ℤ) ∣ X ^ 2 + m * y ^ 2 := by rw [← hXY]; exact_mod_cast hpM
    have hy : (p : ℤ) ∣ y := by
      by_contra hy
      have hy0 : (y : ZMod p) ≠ 0 := by
        rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h0 : ((X ^ 2 + m * y ^ 2 : ℤ) : ZMod p) = 0 := by
        rwa [ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast at h0
      apply hns ((X : ZMod p) / y)
      field_simp
      linear_combination h0
    have hX : (p : ℤ) ∣ X := by
      have : (p : ℤ) ∣ X ^ 2 := by
        have h2 : (p : ℤ) ∣ m * y ^ 2 := Dvd.dvd.mul_left (Dvd.dvd.pow hy two_ne_zero) _
        have := dvd_sub hdvd h2
        simpa using this
      exact hpi.dvd_of_dvd_pow this
    obtain ⟨X', rfl⟩ := hX
    obtain ⟨y', rfl⟩ := hy
    have hM' : (M : ℤ) = (p : ℤ) ^ 2 * (X' ^ 2 + m * y' ^ 2) := by rw [hXY]; ring
    have hnn : 0 ≤ X' ^ 2 + m * y' ^ 2 := by
      have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := by
        have := hp.out.pos; positivity
      have : (0 : ℤ) < (p : ℤ) ^ 2 * (X' ^ 2 + m * y' ^ 2) := by rw [← hM']; exact_mod_cast hM
      exact (pos_of_mul_pos_right this hp2.le).le
    obtain ⟨M', hM'eq⟩ := Int.eq_ofNat_of_zero_le hnn
    have hMM : M = p ^ 2 * M' := by
      have : (M : ℤ) = ((p ^ 2 * M' : ℕ) : ℤ) := by rw [hM', hM'eq]; push_cast; ring
      exact_mod_cast this
    have hM'pos : 0 < M' := by
      rcases Nat.eq_zero_or_pos M' with h | h
      · rw [h] at hMM; omega
      · exact h
    have hlt : M' < M := by
      rw [hMM]
      have : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.out.one_lt
      nlinarith
    have hE := ih M' hlt hM'pos X' y' hM'eq.symm
    rw [hMM, padicValNat.mul (pow_ne_zero 2 hp.out.ne_zero) hM'pos.ne', padicValNat.prime_pow]
    exact Even.add even_two hE
  · rw [padicValNat.eq_zero_of_not_dvd hpM]; exact ⟨0, rfl⟩

theorem solution (m a N : ℕ) (R X y t : ℤ) (hm : Squarefree m)
    (ha : ∀ p : ℕ, p.Prime → p ∣ a → p % 4 ≠ 3)
    (hR : (m : ℤ) = R ^ 2 + N) (hN : (a : ℤ) * N = X ^ 2 + m * y ^ 2)
    (ht : (m : ℤ) ∣ a * t ^ 2 + 1) :
    ∃ u v : ℕ, u ^ 2 + v ^ 2 = N := by
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · exact absurd (ha 3 Nat.prime_three (h ▸ dvd_zero 3)) (by norm_num)
    · exact h
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · exact ⟨0, 0, by simp [hN0]⟩
  obtain ⟨u, v, huv⟩ := Nat.eq_sq_add_sq_iff.mpr (fun p hpN hp3 => by
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpN
    have : Fact p.Prime := ⟨hpp⟩
    have hpN' : p ∣ N := Nat.dvd_of_mem_primeFactors hpN
    have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have hneg1 : ¬ IsSquare (-1 : ZMod p) := by
      rw [ZMod.exists_sq_eq_neg_one_iff]; omega
    by_cases hpm : p ∣ m
    · -- case (ii): impossible
      exfalso
      have hpR : (p : ℤ) ∣ R := by
        apply hpi.dvd_of_dvd_pow (n := 2)
        have : R ^ 2 = (m : ℤ) - N := by linarith
        rw [this]; exact dvd_sub (by exact_mod_cast hpm) (by exact_mod_cast hpN')
      have hp2m : ¬ p * p ∣ m := by
        intro h
        exact hpp.one_lt.ne' (Nat.isUnit_iff.mp (hm p h))
      obtain ⟨N', rfl⟩ := hpN'
      obtain ⟨m', rfl⟩ := hpm
      obtain ⟨R', rfl⟩ := hpR
      have hN'p : ¬ p ∣ N' := by
        rintro ⟨k, rfl⟩
        apply hp2m
        have : ((p * p : ℕ) : ℤ) ∣ ((p * m' : ℕ) : ℤ) := ⟨R' ^ 2 + k, by
          push_cast at hR ⊢; linear_combination hR⟩
        exact_mod_cast this
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      push_cast at hR hN ht
      have hX : (p : ℤ) ∣ X := by
        apply hpi.dvd_of_dvd_pow (n := 2)
        have : X ^ 2 = (p : ℤ) * (a * N' - m' * y ^ 2) := by linear_combination -hN
        rw [this]; exact dvd_mul_right _ _
      obtain ⟨X₁, rfl⟩ := hX
      have hm' : (m' : ℤ) = p * R' ^ 2 + N' := by
        apply mul_left_cancel₀ hp0; linear_combination hR
      have hN2 : (a : ℤ) * N' = p * X₁ ^ 2 + m' * y ^ 2 := by
        apply mul_left_cancel₀ hp0; linear_combination hN
      have htp : (p : ℤ) ∣ a * t ^ 2 + 1 := dvd_trans (dvd_mul_right _ _) ht
      have e1 : ((m' : ℤ) : ZMod p) = ((N' : ℤ) : ZMod p) := by
        rw [hm']; push_cast; rw [ZMod.natCast_self]; ring
      have e2 : ((a : ℤ) : ZMod p) * ((N' : ℤ) : ZMod p) =
          ((m' : ℤ) : ZMod p) * (y : ZMod p) ^ 2 := by
        have := congrArg (fun z : ℤ => (z : ZMod p)) hN2
        push_cast at this ⊢; rw [this, ZMod.natCast_self]; ring
      have e3 : ((a : ℤ) : ZMod p) * (t : ZMod p) ^ 2 + 1 = 0 := by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr htp
        push_cast at this ⊢; exact this
      have hN'0 : ((N' : ℤ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast hN'p
      have e4 : ((a : ℤ) : ZMod p) = (y : ZMod p) ^ 2 := by
        apply mul_right_cancel₀ hN'0
        rw [e2, e1]; ring
      apply hneg1
      refine ⟨(y : ZMod p) * t, ?_⟩
      linear_combination -e3 + (t : ZMod p) ^ 2 * e4
    · -- case (i)
      have hpa : ¬ p ∣ a := fun h => ha p hpp h hp3
      have hns : ∀ w : ZMod p, w ^ 2 ≠ -((m : ℤ) : ZMod p) := by
        intro w hw
        have hRm : ((m : ℤ) : ZMod p) = (R : ZMod p) ^ 2 := by
          have : ((N : ℤ) : ZMod p) = 0 := by
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast hpN'
          rw [hR]; push_cast at this ⊢; rw [this]; ring
        have hR0 : (R : ZMod p) ≠ 0 := by
          intro h0
          apply hpm
          have : ((m : ℤ) : ZMod p) = 0 := by rw [hRm, h0]; ring
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
          exact_mod_cast this
        apply hneg1
        refine ⟨w / R, ?_⟩
        rw [div_mul_div_comm, ← sq, ← sq, hw, hRm, neg_div, div_self (pow_ne_zero 2 hR0)]
      have hE := ankeny_desc p (m : ℤ) hns (a * N) (by positivity) X y (by push_cast; exact hN)
      rw [padicValNat.mul ha0.ne' hNpos.ne', padicValNat.eq_zero_of_not_dvd hpa, zero_add] at hE
      exact hE)
  exact ⟨u, v, huv.symm⟩


end CGSol.S_Legendre_ankeny_two_squares
