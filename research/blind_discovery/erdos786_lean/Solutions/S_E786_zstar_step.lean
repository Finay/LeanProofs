import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Prime.Basic
import Definitions.Def_E786_DisproofDefs

open Classical
open E786

/-- Bit-length inequality of note #15 Step 4 (agent-5). -/
theorem E786_zstar_bitlen_step (p q r : ℕ) (hp : 2 ^ 20 ≤ p)
    (hq3 : p < q ^ 3) (hq2 : 4 * q ^ 2 ≤ p) (hr2 : q * r ≤ 2 * p) (hq0 : 0 < q) (hr0 : 0 < r) :
    (Nat.log 2 q + 1) ^ 2 + (Nat.log 2 r + 1) ^ 2 + 1 ≤ (Nat.log 2 p + 1) ^ 2 := by
  set a := Nat.log 2 q
  set b := Nat.log 2 r
  set P := Nat.log 2 p
  have hp0 : p ≠ 0 := by omega
  have hqa : 2 ^ a ≤ q := Nat.pow_log_le_self 2 hq0.ne'
  have hrb : 2 ^ b ≤ r := Nat.pow_log_le_self 2 hr0.ne'
  have hpP : 2 ^ P ≤ p := Nat.pow_log_le_self 2 hp0
  have hpP' : p < 2 ^ (P + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
  have hqa' : q < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
  have e1 : 2 * a + 2 < P + 1 := by
    have : 2 ^ (2 * a + 2) < 2 ^ (P + 1) := by
      calc 2 ^ (2 * a + 2) = 4 * (2 ^ a) ^ 2 := by ring
        _ ≤ 4 * q ^ 2 := by gcongr
        _ ≤ p := hq2
        _ < 2 ^ (P + 1) := hpP'
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  have e2 : a + b < P + 2 := by
    have : 2 ^ (a + b) < 2 ^ (P + 2) := by
      calc 2 ^ (a + b) = 2 ^ a * 2 ^ b := by ring
        _ ≤ q * r := Nat.mul_le_mul hqa hrb
        _ ≤ 2 * p := hr2
        _ < 2 * 2 ^ (P + 1) := by omega
        _ = 2 ^ (P + 2) := by ring
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  have e3 : P < 3 * a + 3 := by
    have : 2 ^ P < 2 ^ (3 * a + 3) := by
      calc 2 ^ P ≤ p := hpP
        _ < q ^ 3 := hq3
        _ < (2 ^ (a + 1)) ^ 3 := by gcongr
        _ = 2 ^ (3 * a + 3) := by ring
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  have e4 : 20 < P + 1 := by
    have : 2 ^ 20 < 2 ^ (P + 1) := lt_of_le_of_lt hp hpP'
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  have ha : (3 : ℤ) * (a + 1) ≥ P + 1 := by omega
  have hb : (2 : ℤ) * (a + 1) + 1 ≤ P + 1 := by omega
  have hab : ((a : ℤ) + 1) + (b + 1) ≤ (P + 1) + 2 := by omega
  have hP : (21 : ℤ) ≤ P + 1 := by omega
  have hb0 : (0 : ℤ) ≤ b + 1 := by omega
  have key : ((a : ℤ) + 1) ^ 2 + ((b : ℤ) + 1) ^ 2 + 1 ≤ ((P : ℤ) + 1) ^ 2 := by
    have hbb : ((b : ℤ) + 1) ^ 2 ≤ ((P : ℤ) + 3 - (a + 1)) ^ 2 := by
      apply pow_le_pow_left₀ hb0
      linarith
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb)]
  exact_mod_cast key

theorem CGSol.S_E786_zstar_step.solution (A : Finset ℕ) (N M κ p q r : ℕ) (hp : 2 ^ 20 ≤ p) (hpM : 2 * p ≤ M)
    (hq3 : p < q ^ 3) (hq2 : 4 * q ^ 2 ≤ p) (hr1 : p < 2 * q * r) (hr2 : q * r ≤ 2 * p)
    (hpg : Good 4 A N p) (hqZ : InZstar A N M κ q) (hrZ : InZstar A N M κ r)
    (hqr : Good 4 A N (q * r)) : InZstar A N M κ p := by
  obtain ⟨hq0, _, _, lq, hlq, hEq, hpq⟩ := hqZ
  obtain ⟨hr0, _, _, lr, hlr, hEr, hpr⟩ := hrZ
  have hp0 : 0 < p := by omega
  refine ⟨hp0, by omega, hpg, (p, q * r) :: (lq ++ lr), ?_, ?_, ?_⟩
  · have hκ : 1 ≤ κ := by
      rcases Nat.eq_zero_or_pos κ with h | h
      · exfalso
        rw [h, zero_mul] at hlq
        have hl : lq = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hl] at hpq
        simp at hpq
        have hq1 : q = 1 := by exact_mod_cast hpq
        rw [hq1] at hq3
        omega
      · exact h
    have hbit := E786_zstar_bitlen_step p q r hp hq3 hq2 hr2 hq0 hr0
    simp only [List.length_cons, List.length_append]
    calc lq.length + lr.length + 1
        ≤ κ * (Nat.log 2 q + 1) ^ 2 + κ * (Nat.log 2 r + 1) ^ 2 + κ := by omega
      _ = κ * ((Nat.log 2 q + 1) ^ 2 + (Nat.log 2 r + 1) ^ 2 + 1) := by ring
      _ ≤ κ * (Nat.log 2 p + 1) ^ 2 := Nat.mul_le_mul_left _ hbit
  · intro e he
    rcases List.mem_cons.1 he with h | h
    · subst h
      refine ⟨hp0, Nat.mul_pos hq0 hr0, by omega, by omega, ?_, hr2, hpg, hqr⟩
      have : 2 * q * r = 2 * (q * r) := by ring
      omega
    · rcases List.mem_append.1 h with h | h
      · exact hEq e h
      · exact hEr e h
  · simp only [List.map_cons, List.map_append, List.prod_cons, List.prod_append]
    rw [← hpq, ← hpr]
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq0.ne'
    have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr0.ne'
    push_cast
    field_simp
