import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.BigOperators.Field
import Theorems.Thm_E786_cheb_window

/-- Stacking `J` factor-4 windows above `2^{m₀}`. -/
lemma E786.ml_stack (m0 : ℕ) (hm : 16 ≤ m0) (J : ℕ) :
    (J : ℝ) / (5 * ((m0 : ℝ) + 2 * J)) ≤
      ∑ q ∈ (Finset.Ioc (2 ^ m0) (2 ^ (m0 + 2 * J))).filter Nat.Prime, (1 : ℝ) / q := by
  induction J with
  | zero => simp
  | succ J ih =>
    set n := m0 + 2 * J with hn
    have hsplit : (Finset.Ioc (2 ^ m0) (2 ^ (m0 + 2 * (J + 1)))).filter Nat.Prime =
        (Finset.Ioc (2 ^ m0) (2 ^ n)).filter Nat.Prime ∪
          (Finset.Ioc (2 ^ n) (4 * 2 ^ n)).filter Nat.Prime := by
      have h4 : 4 * 2 ^ n = 2 ^ (m0 + 2 * (J + 1)) := by rw [hn]; ring
      rw [h4, ← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc]
      · exact Nat.pow_le_pow_right (by norm_num) (by omega)
      · exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hdisj : Disjoint ((Finset.Ioc (2 ^ m0) (2 ^ n)).filter Nat.Prime)
        ((Finset.Ioc (2 ^ n) (4 * 2 ^ n)).filter Nat.Prime) :=
      Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)
    rw [hsplit, Finset.sum_union hdisj]
    have hw := (E786.cheb_window (2 ^ n)
      (Nat.pow_le_pow_right (by norm_num) (by omega))).1
    rw [Nat.log_pow (by norm_num)] at hw
    have hnR : (16 : ℝ) ≤ n := by exact_mod_cast (by omega : 16 ≤ n)
    have hnR' : ((n : ℕ) : ℝ) = (m0 : ℝ) + 2 * J := by rw [hn]; push_cast; ring
    rw [hnR'] at hw hnR
    have key : ((J + 1 : ℕ) : ℝ) / (5 * ((m0 : ℝ) + 2 * ((J + 1 : ℕ) : ℝ))) ≤
        (J : ℝ) / (5 * ((m0 : ℝ) + 2 * J)) + 1 / (5 * ((m0 : ℝ) + 2 * J)) := by
      rw [← add_div]
      push_cast
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
    linarith

theorem CGSol.S_E786_mertens_lower.solution (p : ℕ) (hp : 2 ^ 120 ≤ p) :
    1 / 60 ≤ ∑ q ∈ (Finset.range p).filter (fun q => q.Prime ∧ p < q ^ 3 ∧ 4 * q ^ 2 ≤ p),
      (1 : ℝ) / q := by
  set a := Nat.log 2 p with hadef
  have ha : 120 ≤ a := by rw [hadef]; exact Nat.le_log_of_pow_le (by norm_num) hp
  have hlo : 2 ^ a ≤ p := Nat.pow_log_le_self 2 (by positivity)
  have hhi : p < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
  set m0 := a / 3 + 1 with hm0
  set J := (a - 2 * m0 - 2) / 4 with hJ
  have hm16 : 16 ≤ m0 := by omega
  have hJa : a ≤ 24 * J := by omega
  have hsum2 : 2 * (m0 + 2 * J) ≤ a := by omega
  have h3 : a + 1 ≤ 3 * m0 := by omega
  have hsub : (Finset.Ioc (2 ^ m0) (2 ^ (m0 + 2 * J))).filter Nat.Prime ⊆
      (Finset.range p).filter (fun q => q.Prime ∧ p < q ^ 3 ∧ 4 * q ^ 2 ≤ p) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hq ⊢
    obtain ⟨⟨hq1, hq2⟩, hqp⟩ := hq
    have hcube : p < q ^ 3 := by
      calc p < 2 ^ (a + 1) := hhi
        _ ≤ 2 ^ (3 * m0) := Nat.pow_le_pow_right (by norm_num) h3
        _ = (2 ^ m0) ^ 3 := by rw [← pow_mul, mul_comm]
        _ < q ^ 3 := Nat.pow_lt_pow_left hq1 (by norm_num)
    have hsq : 4 * q ^ 2 ≤ p := by
      calc 4 * q ^ 2 ≤ 4 * (2 ^ (m0 + 2 * J)) ^ 2 := by gcongr
        _ = 2 ^ (2 * (m0 + 2 * J) + 2) := by rw [← pow_mul]; ring
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ p := hlo
    have hqpos : 1 ≤ q := hqp.one_lt.le
    refine ⟨?_, hqp, hcube, hsq⟩
    nlinarith
  have hmono : ∑ q ∈ (Finset.Ioc (2 ^ m0) (2 ^ (m0 + 2 * J))).filter Nat.Prime, (1 : ℝ) / q ≤
      ∑ q ∈ (Finset.range p).filter (fun q => q.Prime ∧ p < q ^ 3 ∧ 4 * q ^ 2 ≤ p),
        (1 : ℝ) / q :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
  have hst := E786.ml_stack m0 hm16 J
  have haR : (120 : ℝ) ≤ a := by exact_mod_cast ha
  have hJaR : (a : ℝ) ≤ 24 * J := by exact_mod_cast hJa
  have hsumR : 2 * ((m0 : ℝ) + 2 * J) ≤ a := by exact_mod_cast hsum2
  have hm0R : (16 : ℝ) ≤ m0 := by exact_mod_cast hm16
  have hfin : (1 : ℝ) / 60 ≤ (J : ℝ) / (5 * ((m0 : ℝ) + 2 * J)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  linarith
