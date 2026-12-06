import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

namespace CGSol.S_Legendre_ankeny_aux


open NumberTheorySymbols

/-- Dirichlet in the form we need: a prime `q` with `q = u + N * j`. -/
lemma aux_pick (N u : ℕ) (hN : 0 < N) (hu : u < N) (hcop : IsCoprime (u : ℤ) (N : ℤ)) :
    ∃ q j : ℕ, q.Prime ∧ q = u + N * j := by
  haveI : NeZero N := ⟨by omega⟩
  have hunit : IsUnit (u : ZMod N) :=
    (ZMod.isUnit_iff_coprime u N).mpr (Nat.isCoprime_iff_coprime.mp hcop)
  obtain ⟨q, -, hq, hqe⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit 0
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hu] at hqe
  refine ⟨q, q / N, hq, ?_⟩
  have := Nat.mod_add_div q N
  omega

/-- If `-m` is a Jacobi-square at the prime `q`, then `q * c - b ^ 2 = m`. -/
lemma aux_sq (m q : ℕ) (hq : q.Prime) (hJ : J(-(m : ℤ) | q) = 1) :
    ∃ b c : ℤ, (q : ℤ) * c - b ^ 2 = m := by
  haveI := Fact.mk hq
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJ
  have h0 : (((r.val : ℤ) ^ 2 + m : ℤ) : ZMod q) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hr, Int.cast_neg, Int.cast_natCast]
    ring
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  exact ⟨r.val, c, by linarith⟩

lemma aux_prime_factor (q : ℕ) (hq : q.Prime) (hq4 : q % 4 = 1) (a : ℕ)
    (ha : a = q ∨ a = 2 * q) : ∀ p : ℕ, p.Prime → p ∣ a → p % 4 ≠ 3 := by
  intro p hp hpa
  rcases ha with rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp hq).mp hpa]; omega
  · rcases (Nat.Prime.dvd_mul hp).mp hpa with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h]; omega
    · rw [(Nat.prime_dvd_prime_iff_eq hp hq).mp h]; omega

lemma aux_J_split (m q : ℕ) (hq4 : q % 4 = 1) :
    J(-(m : ℤ) | q) = J((m : ℤ) | q) := by
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  rw [show (-(m : ℤ)) = (-1) * m by ring, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd,
    ZMod.χ₄_nat_one_mod_four hq4, one_mul]

/-- Parity adjustment: for odd `q, m`, `q * c - b ^ 2 = m` yields `2q * h - b' ^ 2 = m`. -/
lemma aux_odd (q m : ℕ) (hq : Odd q) (hm : Odd m) (b c : ℤ) (hbc : (q : ℤ) * c - b ^ 2 = m) :
    ∃ b' h : ℤ, 2 * (q : ℤ) * h - b' ^ 2 = m := by
  obtain ⟨w, hw⟩ := hq
  obtain ⟨s, hs⟩ := hm
  have key : ∀ b c : ℤ, Odd b → (q : ℤ) * c - b ^ 2 = m → ∃ b' h : ℤ, 2 * (q : ℤ) * h - b' ^ 2 = m := by
    intro b c ⟨r, hr⟩ hbc
    subst hr
    rcases Int.even_or_odd c with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact ⟨2 * r + 1, h, by linear_combination hbc⟩
    · exfalso
      have hbc' : ((2 * w + 1 : ℕ) : ℤ) * (2 * h + 1) - (2 * r + 1) ^ 2 = ((2 * s + 1 : ℕ) : ℤ) := by
        rw [← hw, ← hs]; exact hbc
      push_cast at hbc'
      have : (2 : ℤ) ∣ 1 := ⟨2 * w * h + w + h - 2 * r ^ 2 - 2 * r - s, by linear_combination -hbc'⟩
      omega
  rcases Int.even_or_odd b with ⟨r, rfl⟩ | hb
  · refine key (r + r + q) (c + 2 * (r + r) + q) ?_ (by linear_combination hbc)
    rw [hw]; push_cast; exact ⟨r + w, by ring⟩
  · exact key b c hb hbc

theorem solution (m : ℕ) (hm : Squarefree m) (h7 : m % 8 ≠ 7) :
    ∃ (a : ℕ) (b h t : ℤ), 0 < a ∧ (∀ p : ℕ, p.Prime → p ∣ a → p % 4 ≠ 3) ∧
      (a : ℤ) * h - b ^ 2 = m ∧ (m : ℤ) ∣ a * t ^ 2 + 1 := by
  have hm0 : m ≠ 0 := by
    rintro rfl; exact not_squarefree_zero hm
  have h4 : ¬ 4 ∣ m := by
    intro h
    have := hm 2 (by simpa using h)
    simp at this
  have hcases : m % 4 = 1 ∨ m % 8 = 3 ∨ m % 4 = 2 := by omega
  rcases hcases with hA | hB | hC
  · -- m ≡ 1 mod 4: q ≡ 1 mod 4, q ≡ -1 mod m
    obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k + 1 := ⟨m / 4, by omega⟩
    obtain ⟨q, j, hq, rfl⟩ := aux_pick (16 * k + 4) (8 * k + 1) (by omega) (by omega)
      ⟨8 * k + 1, -(4 * k), by push_cast; ring⟩
    have hq4 : (8 * k + 1 + (16 * k + 4) * j) % 4 = 1 := by
      rw [show 8 * k + 1 + (16 * k + 4) * j = 1 + 4 * (2 * k + (4 * k + 1) * j) by ring]
      omega
    obtain ⟨b, c, hbc⟩ := aux_sq (4 * k + 1) _ hq (by
      rw [aux_J_split _ _ hq4, ← jacobiSym.quadratic_reciprocity_one_mod_four hq4
        (Nat.odd_iff.mpr (by omega))]
      rw [jacobiSym.mod_left' (b := 4 * k + 1) (a₂ := -1)]
      · rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_one_mod_four (by omega)]
      · exact Int.modEq_iff_dvd.mpr ⟨-(2 + 4 * j), by push_cast; ring⟩)
    exact ⟨_, b, c, 1, hq.pos, aux_prime_factor _ hq hq4 _ (Or.inl rfl), hbc,
      ⟨2 + 4 * j, by push_cast; ring⟩⟩
  · -- m ≡ 3 mod 8: q ≡ 1 mod 4, 2q ≡ -1 mod m, a = 2q
    obtain ⟨k, rfl⟩ : ∃ k, m = 8 * k + 3 := ⟨m / 8, by omega⟩
    obtain ⟨q, j, hq, rfl⟩ := aux_pick (32 * k + 12) (4 * k + 1) (by omega) (by omega)
      ⟨8 * k + 1, -k, by push_cast; ring⟩
    have hq4 : (4 * k + 1 + (32 * k + 12) * j) % 4 = 1 := by
      rw [show 4 * k + 1 + (32 * k + 12) * j = 1 + 4 * (k + (8 * k + 3) * j) by ring]
      omega
    have hmodd : Odd (8 * k + 3) := Nat.odd_iff.mpr (by omega)
    obtain ⟨b, c, hbc⟩ := aux_sq (8 * k + 3) _ hq (by
      rw [aux_J_split _ _ hq4, ← jacobiSym.quadratic_reciprocity_one_mod_four hq4 hmodd]
      have h2 : J(((2 * (4 * k + 1 + (32 * k + 12) * j) : ℕ) : ℤ) | 8 * k + 3) = J(-1 | 8 * k + 3) :=
        jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr ⟨-(1 + 8 * j), by push_cast; ring⟩)
      rw [Nat.cast_mul, jacobiSym.mul_left, Nat.cast_ofNat, jacobiSym.at_two hmodd,
        jacobiSym.at_neg_one hmodd, ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four] at h2
      have e1 : (8 * k + 3) % 2 = 1 := by omega
      have e2 : (8 * k + 3) % 8 = 3 := by omega
      have e3 : (8 * k + 3) % 4 = 3 := by omega
      simp only [e1, e2, e3] at h2
      norm_num at h2
      push_cast
      linarith)
    obtain ⟨b', h, hbh⟩ := aux_odd _ _ (Nat.odd_iff.mpr (by omega)) hmodd b c hbc
    refine ⟨2 * (4 * k + 1 + (32 * k + 12) * j), b', h, 1, by have := hq.pos; omega,
      aux_prime_factor _ hq hq4 _ (Or.inr rfl), by push_cast at hbh ⊢; linear_combination hbh,
      ⟨1 + 8 * j, by push_cast; ring⟩⟩
  · -- m = 2 m0: q ≡ -1 mod m, q ≡ 1 or 5 mod 8
    obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k + 2 := ⟨m / 4, by omega⟩
    obtain ⟨q, j, hq, rfl⟩ := aux_pick (16 * k + 8) (4 * k + 1) (by omega) (by omega)
      ⟨4 * k + 1, -k, by push_cast; ring⟩
    have hq4 : (4 * k + 1 + (16 * k + 8) * j) % 4 = 1 := by
      rw [show 4 * k + 1 + (16 * k + 8) * j = 1 + 4 * (k + (4 * k + 2) * j) by ring]
      omega
    have hq8 : (4 * k + 1 + (16 * k + 8) * j) % 8 = (4 * k + 1) % 8 := by
      rw [show 4 * k + 1 + (16 * k + 8) * j = (4 * k + 1) + 8 * ((2 * k + 1) * j) by ring]
      omega
    have hm0odd : Odd (2 * k + 1) := Nat.odd_iff.mpr (by omega)
    obtain ⟨b, c, hbc⟩ := aux_sq (4 * k + 2) _ hq (by
      rw [aux_J_split _ _ hq4, show (((4 * k + 2 : ℕ)) : ℤ) = 2 * ((2 * k + 1 : ℕ) : ℤ) by
        push_cast; ring, jacobiSym.mul_left,
        jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),
        ← jacobiSym.quadratic_reciprocity_one_mod_four hq4 hm0odd,
        jacobiSym.mod_left' (b := 2 * k + 1) (a₂ := -1)
          (Int.modEq_iff_dvd.mpr ⟨-(2 + 8 * j), by push_cast; ring⟩),
        jacobiSym.at_neg_one hm0odd, ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four, hq8]
      have e1 : (4 * k + 1 + (16 * k + 8) * j) % 2 = 1 := by omega
      rw [e1]
      rcases Nat.even_or_odd k with ⟨l, rfl⟩ | ⟨l, rfl⟩
      · have f1 : (4 * (l + l) + 1) % 8 = 1 := by omega
        have f2 : (2 * (l + l) + 1) % 4 = 1 := by omega
        have f3 : (2 * (l + l) + 1) % 2 = 1 := by omega
        simp [f1, f2, f3]
      · have f1 : (4 * (2 * l + 1) + 1) % 8 = 5 := by omega
        have f2 : (2 * (2 * l + 1) + 1) % 4 = 3 := by omega
        have f3 : (2 * (2 * l + 1) + 1) % 2 = 1 := by omega
        simp [f1, f2, f3])
    exact ⟨_, b, c, 1, hq.pos, aux_prime_factor _ hq hq4 _ (Or.inl rfl), hbc,
      ⟨1 + 4 * j, by push_cast; ring⟩⟩


end CGSol.S_Legendre_ankeny_aux
