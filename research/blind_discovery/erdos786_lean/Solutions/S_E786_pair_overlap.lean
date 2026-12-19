import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Field

/-- A prime dividing a product of two primes is one of them. -/
lemma prime_dvd_mul_primes {p a b : ℕ} (hp : p.Prime) (ha : a.Prime) (hb : b.Prime)
    (h : p ∣ a * b) : p = a ∨ p = b := by
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp ha).1 h)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp hb).1 h)

/-- Pointwise overlap bound: for `f = p q` (`p < q` primes) and `g = p' q'` (`p' < q'` primes),
`1/lcm(f,g) ≤ 1/(fg) + [p ∣ g] p/(fg) + [q ∣ g] q/(fg) + [g = f]/f`. -/
lemma lcm_pointwise (p q p' q' : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hp' : p'.Prime) (hq' : q'.Prime) (hpq' : p' < q') :
    (1 : ℝ) / (Nat.lcm (p * q) (p' * q')) ≤
      1 / ((p * q : ℕ) * (p' * q' : ℕ) : ℝ)
      + (if p ∣ p' * q' then (p : ℝ) / ((p * q : ℕ) * (p' * q' : ℕ) : ℝ) else 0)
      + (if q ∣ p' * q' then (q : ℝ) / ((p * q : ℕ) * (p' * q' : ℕ) : ℝ) else 0)
      + (if p' * q' = p * q then (1 : ℝ) / (p * q : ℕ) else 0) := by
  set f := p * q with hf
  set g := p' * q' with hg
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hf0 : 0 < f := Nat.mul_pos hp0 hq0
  have hg0 : 0 < g := Nat.mul_pos hp'.pos hq'.pos
  have hl0 : 0 < Nat.lcm f g := Nat.lcm_pos hf0 hg0
  have hfR : (0 : ℝ) < f := by exact_mod_cast hf0
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg0
  -- 1/lcm = gcd/(fg)
  have hkey : (1 : ℝ) / (Nat.lcm f g) = (Nat.gcd f g : ℝ) / ((f : ℝ) * g) := by
    have h := Nat.gcd_mul_lcm f g
    have h' : ((Nat.gcd f g : ℕ) : ℝ) * (Nat.lcm f g : ℕ) = (f : ℝ) * g := by exact_mod_cast h
    have hlR : (0 : ℝ) < (Nat.lcm f g : ℕ) := by exact_mod_cast hl0
    rw [div_eq_div_iff hlR.ne' (by positivity)]
    linarith
  rw [hkey]
  have hnn1 : (0 : ℝ) ≤ (if p ∣ g then (p : ℝ) / ((f : ℝ) * g) else 0) := by
    split_ifs <;> positivity
  have hnn2 : (0 : ℝ) ≤ (if q ∣ g then (q : ℝ) / ((f : ℝ) * g) else 0) := by
    split_ifs <;> positivity
  have hnn3 : (0 : ℝ) ≤ (if g = f then (1 : ℝ) / f else 0) := by
    split_ifs <;> positivity
  have hnn0 : (0 : ℝ) ≤ 1 / ((f : ℝ) * g) := by positivity
  by_cases hpg : p ∣ g <;> by_cases hqg : q ∣ g
  · -- both divide: g = f
    have h1 := prime_dvd_mul_primes hp hp' hq' hpg
    have h2 := prime_dvd_mul_primes hq hp' hq' hqg
    have hpp : p = p' ∧ q = q' := by omega
    obtain ⟨rfl, rfl⟩ := hpp
    have hgf : g = f := rfl
    rw [if_pos hgf]
    have : (Nat.gcd f g : ℝ) / ((f : ℝ) * g) = 1 / f := by
      rw [hgf, Nat.gcd_self]; field_simp
    rw [this]; linarith
  · -- p ∣ g only: gcd = gcd p g ≤ p
    have hcop : Nat.Coprime q g := (Nat.Prime.coprime_iff_not_dvd hq).2 hqg
    have hgcd : Nat.gcd f g = Nat.gcd p g := Nat.Coprime.gcd_mul_right_cancel p hcop
    have hle : (Nat.gcd f g : ℝ) ≤ p := by
      rw [hgcd]; exact_mod_cast Nat.gcd_le_left g hp0
    rw [if_pos hpg]
    have : (Nat.gcd f g : ℝ) / ((f : ℝ) * g) ≤ (p : ℝ) / ((f : ℝ) * g) :=
      div_le_div_of_nonneg_right hle (by positivity)
    linarith
  · have hcop : Nat.Coprime p g := (Nat.Prime.coprime_iff_not_dvd hp).2 hpg
    have hgcd : Nat.gcd f g = Nat.gcd q g := Nat.Coprime.gcd_mul_left_cancel q hcop
    have hle : (Nat.gcd f g : ℝ) ≤ q := by
      rw [hgcd]; exact_mod_cast Nat.gcd_le_left g hq0
    rw [if_pos hqg]
    have : (Nat.gcd f g : ℝ) / ((f : ℝ) * g) ≤ (q : ℝ) / ((f : ℝ) * g) :=
      div_le_div_of_nonneg_right hle (by positivity)
    linarith
  · have hc1 : Nat.Coprime p g := (Nat.Prime.coprime_iff_not_dvd hp).2 hpg
    have hc2 : Nat.Coprime q g := (Nat.Prime.coprime_iff_not_dvd hq).2 hqg
    have hcop : Nat.Coprime f g := Nat.coprime_mul_iff_left.2 ⟨hc1, hc2⟩
    have : (Nat.gcd f g : ℝ) = 1 := by rw [hcop]; simp
    rw [this]; linarith

theorem CGSol.S_E786_pair_overlap.solution (W : Finset (ℕ × ℕ)) (Δ : ℝ)
    (hW : ∀ w ∈ W, w.1.Prime ∧ w.2.Prime ∧ w.1 < w.2)
    (hdeg : ∀ s : ℕ, ∑ w ∈ W.filter (fun w => w.1 = s ∨ w.2 = s),
        (1 : ℝ) / (w.1 * w.2 / s) ≤ Δ) :
    ∑ f ∈ W.image (fun w => w.1 * w.2), ∑ g ∈ W.image (fun w => w.1 * w.2),
        (1 : ℝ) / (Nat.lcm f g) ≤
      (1 + 2 * Δ) * (∑ f ∈ W.image (fun w => w.1 * w.2), (1 : ℝ) / f) +
        (∑ f ∈ W.image (fun w => w.1 * w.2), (1 : ℝ) / f) ^ 2 := by
  classical
  set F := W.image (fun w => w.1 * w.2) with hFdef
  set m : ℝ := ∑ f ∈ F, (1 : ℝ) / f with hm
  -- degree bound in the form needed
  have hdegF : ∀ s : ℕ, s.Prime →
      ∑ g ∈ F, (if s ∣ g then (s : ℝ) / g else 0) ≤ Δ := by
    intro s hs
    rw [← Finset.sum_filter]
    have hsub : F.filter (fun g => s ∣ g) ⊆
        (W.filter (fun w => w.1 = s ∨ w.2 = s)).image (fun w => w.1 * w.2) := by
      intro g hg
      rw [Finset.mem_filter] at hg
      obtain ⟨hgF, hsg⟩ := hg
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hgF
      obtain ⟨h1, h2, _⟩ := hW w hw
      refine Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hw, ?_⟩, rfl⟩
      rcases prime_dvd_mul_primes hs h1 h2 hsg with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    calc ∑ g ∈ F.filter (fun g => s ∣ g), (s : ℝ) / g
        ≤ ∑ g ∈ (W.filter (fun w => w.1 = s ∨ w.2 = s)).image (fun w => w.1 * w.2),
            (s : ℝ) / g :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ w ∈ W.filter (fun w => w.1 = s ∨ w.2 = s), (s : ℝ) / ((w.1 * w.2 : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = ∑ w ∈ W.filter (fun w => w.1 = s ∨ w.2 = s), (1 : ℝ) / (w.1 * w.2 / s) := by
          refine Finset.sum_congr rfl (fun w _ => ?_)
          have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne_zero
          push_cast
          rw [one_div_div]
      _ ≤ Δ := hdeg s
  -- per-f bound
  have hper : ∀ f ∈ F, ∑ g ∈ F, (1 : ℝ) / (Nat.lcm f g) ≤
      (1 + 2 * Δ) * ((1 : ℝ) / f) + (1 / f) * m := by
    intro f hf
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨hp, hq, hpq⟩ := hW w hw
    set p := w.1
    set q := w.2
    have hf0 : (0 : ℝ) < ((p * q : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hp.pos hq.pos
    have hpt : ∀ g ∈ F, (1 : ℝ) / (Nat.lcm (p * q) g) ≤
        (1 / ((p * q : ℕ) : ℝ)) * (1 / g)
        + (1 / ((p * q : ℕ) : ℝ)) * (if p ∣ g then (p : ℝ) / g else 0)
        + (1 / ((p * q : ℕ) : ℝ)) * (if q ∣ g then (q : ℝ) / g else 0)
        + (if g = p * q then (1 : ℝ) / ((p * q : ℕ) : ℝ) else 0) := by
      intro g hg
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hg
      obtain ⟨hp', hq', hpq'⟩ := hW w' hw'
      have h := lcm_pointwise p q w'.1 w'.2 hp hq hpq hp' hq' hpq'
      have e1 : (1 : ℝ) / (((p * q : ℕ) : ℝ) * ((w'.1 * w'.2 : ℕ) : ℝ)) =
          (1 / ((p * q : ℕ) : ℝ)) * (1 / ((w'.1 * w'.2 : ℕ) : ℝ)) := by
        rw [one_div_mul_one_div]
      have e2 : ∀ x : ℝ, x / (((p * q : ℕ) : ℝ) * ((w'.1 * w'.2 : ℕ) : ℝ)) =
          (1 / ((p * q : ℕ) : ℝ)) * (x / ((w'.1 * w'.2 : ℕ) : ℝ)) := by
        intro x; rw [div_mul_div_comm, one_mul]
      rw [e1, e2, e2] at h
      have e3 : ∀ (c : Prop) [Decidable c] (x : ℝ),
          (if c then (1 / ((p * q : ℕ) : ℝ)) * x else 0) =
            (1 / ((p * q : ℕ) : ℝ)) * (if c then x else 0) := by
        intro c _ x; split_ifs <;> simp
      rw [e3, e3] at h
      convert h using 1
    calc ∑ g ∈ F, (1 : ℝ) / (Nat.lcm (p * q) g)
        ≤ ∑ g ∈ F, ((1 / ((p * q : ℕ) : ℝ)) * (1 / g)
          + (1 / ((p * q : ℕ) : ℝ)) * (if p ∣ g then (p : ℝ) / g else 0)
          + (1 / ((p * q : ℕ) : ℝ)) * (if q ∣ g then (q : ℝ) / g else 0)
          + (if g = p * q then (1 : ℝ) / ((p * q : ℕ) : ℝ) else 0)) :=
          Finset.sum_le_sum hpt
      _ = (1 / ((p * q : ℕ) : ℝ)) * m
          + (1 / ((p * q : ℕ) : ℝ)) * ∑ g ∈ F, (if p ∣ g then (p : ℝ) / g else 0)
          + (1 / ((p * q : ℕ) : ℝ)) * ∑ g ∈ F, (if q ∣ g then (q : ℝ) / g else 0)
          + (1 : ℝ) / ((p * q : ℕ) : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq' F (p * q),
            if_pos hf]
      _ ≤ (1 / ((p * q : ℕ) : ℝ)) * m + (1 / ((p * q : ℕ) : ℝ)) * Δ
          + (1 / ((p * q : ℕ) : ℝ)) * Δ + (1 : ℝ) / ((p * q : ℕ) : ℝ) := by
          have hpos : (0 : ℝ) ≤ 1 / ((p * q : ℕ) : ℝ) := by positivity
          have a1 := mul_le_mul_of_nonneg_left (hdegF p hp) hpos
          have a2 := mul_le_mul_of_nonneg_left (hdegF q hq) hpos
          linarith
      _ = (1 + 2 * Δ) * ((1 : ℝ) / ((p * q : ℕ) : ℝ)) + (1 / ((p * q : ℕ) : ℝ)) * m := by ring
  calc ∑ f ∈ F, ∑ g ∈ F, (1 : ℝ) / (Nat.lcm f g)
      ≤ ∑ f ∈ F, ((1 + 2 * Δ) * ((1 : ℝ) / f) + (1 / f) * m) := Finset.sum_le_sum hper
    _ = (1 + 2 * Δ) * m + m ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
