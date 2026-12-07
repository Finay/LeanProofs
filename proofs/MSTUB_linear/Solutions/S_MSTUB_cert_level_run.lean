import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.Def_MSTUB_CertTrace
import Definitions.Def_MSTUB_CertRun
import Theorems.Thm_MSTUB_schedule_bad_count
import Theorems.Thm_MSTUB_estimate_prefs
import Theorems.Thm_MSTUB_batch_step
import Theorems.Thm_MSTUB_rescan_tree
import Theorems.Thm_MSTUB_certprog_invariants
import Theorems.Thm_MSTUB_certprog_errors
import Theorems.Thm_MSTUB_certprog_accounting
import Theorems.Thm_MSTUB_sum_size_half
open Classical

namespace MSTUB.RunSketch

/-- The arithmetic of one level: the own terms fit in `C (γd)^22 size`, and the `k` terms in
`4k/(γd³)` resp. `24k/(γd²)`. -/
theorem arith (γ d : ℕ) (hγ : 1 ≤ γ) (hd : 1 ≤ d) (k p : ℕ) (hp : 1 ≤ p)
    (Ce Cb cs : ℝ) (hCe : 0 ≤ Ce) (hCb : 0 ≤ Cb) (hcs : 0 ≤ cs) (L r : ℕ)
    (S T X : ℝ) (hS : S = (p : ℝ) + Real.sqrt ((k : ℝ) * p)) (hT : T = (γ : ℝ) * (d : ℝ) ^ 3)
    (hX : X = (γ : ℝ) * d)
    (hL : (L : ℝ) + 2 = 2 * d) (hr : (r : ℝ) = 8 * T ^ 3) (R2 : ℝ)
    (hR : R2 ≤ (cs * T ^ 2 * S + 2 * k / T) / Real.log 2 + k / T) :
    (cs * T ^ 2 * S + 2 * k / T) / Real.log 2 + k / T
        ≤ (3 * Ce + 300 * Cb + 20 * cs + 100) * X ^ 22 * S + 4 * k / T ∧
    Ce * (T ^ 2 * p + T ^ 2 * Real.sqrt (k * p) + T ^ 3) + Cb * T * p
        + Cb * L * (r : ℝ) ^ 2 * T * (p + Real.sqrt (k * p)) + 3 * ((L : ℝ) + 2) * R2
        ≤ (3 * Ce + 300 * Cb + 20 * cs + 100) * X ^ 22 * S + 24 * k / ((γ : ℝ) * (d : ℝ) ^ 2) ∧
    2 * T ^ 2 * p + T * (p + (r : ℝ) ^ 2 * p) + R2
        ≤ (3 * Ce + 300 * Cb + 20 * cs + 100) * X ^ 22 * S + 4 * k / T := by
  have hγ' : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hsq0 : 0 ≤ Real.sqrt ((k : ℝ) * p) := Real.sqrt_nonneg _
  have hS1 : 1 ≤ S := by rw [hS]; linarith
  have hpS : (p : ℝ) ≤ S := by rw [hS]; linarith
  have hqS : Real.sqrt ((k : ℝ) * p) ≤ S := by rw [hS]; linarith
  have hX1 : 1 ≤ X := by rw [hX]; nlinarith
  have hdX : (d : ℝ) ≤ X := by rw [hX]; nlinarith
  have hT1 : 1 ≤ T := by
    rw [hT]
    have : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd'
    nlinarith
  have hTX : T ≤ X ^ 3 := by
    rw [hT, hX, mul_pow]
    have h1 : (γ : ℝ) ≤ (γ : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (γ : ℝ) ^ 2 := one_le_pow₀ hγ'
      nlinarith
    have h2 : (0 : ℝ) ≤ (d : ℝ) ^ 3 := by positivity
    exact mul_le_mul_of_nonneg_right h1 h2
  have hT0 : 0 < T := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hpow : ∀ j : ℕ, j ≤ 22 → X ^ j ≤ X ^ 22 := fun j hj => pow_le_pow_right₀ hX1 hj
  have hX22 : 1 ≤ X ^ 22 := one_le_pow₀ hX1
  have hY : X ^ 22 ≤ X ^ 22 * S := le_mul_of_one_le_right (by linarith) hS1
  have hY0 : 0 ≤ X ^ 22 * S := by positivity
  have hT2 : T ^ 2 ≤ X ^ 22 := by
    calc T ^ 2 ≤ (X ^ 3) ^ 2 := pow_le_pow_left₀ hT0.le hTX 2
      _ = X ^ 6 := by ring
      _ ≤ X ^ 22 := hpow 6 (by norm_num)
  have hT3 : T ^ 3 ≤ X ^ 22 := by
    calc T ^ 3 ≤ (X ^ 3) ^ 3 := pow_le_pow_left₀ hT0.le hTX 3
      _ = X ^ 9 := by ring
      _ ≤ X ^ 22 := hpow 9 (by norm_num)
  have hTl : T ≤ X ^ 22 := le_trans hTX (hpow 3 (by norm_num))
  have hT7 : T ^ 7 ≤ X ^ 21 := by
    calc T ^ 7 ≤ (X ^ 3) ^ 7 := pow_le_pow_left₀ hT0.le hTX 7
      _ = X ^ 21 := by ring
  have hdT2 : (d : ℝ) * T ^ 2 ≤ X ^ 22 := by
    calc (d : ℝ) * T ^ 2 ≤ X * (X ^ 3) ^ 2 := by
          apply mul_le_mul hdX (pow_le_pow_left₀ hT0.le hTX 2) (by positivity) hX0
      _ = X ^ 7 := by ring
      _ ≤ X ^ 22 := hpow 7 (by norm_num)
  have hr2 : (r : ℝ) ^ 2 = 64 * T ^ 6 := by rw [hr]; ring
  have hL00 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hL0 : (L : ℝ) ≤ 2 * X := by linarith
  have hLr : (L : ℝ) * (r : ℝ) ^ 2 * T ≤ 128 * X ^ 22 := by
    rw [hr2]
    have h7 : T ^ 7 * X ≤ X ^ 22 := by
      calc T ^ 7 * X ≤ X ^ 21 * X := mul_le_mul_of_nonneg_right hT7 hX0
        _ = X ^ 22 := by ring
    have hT70 : 0 ≤ T ^ 7 := by positivity
    have h8 : (L : ℝ) * T ^ 7 ≤ (2 * X) * T ^ 7 := mul_le_mul_of_nonneg_right hL0 hT70
    calc (L : ℝ) * (64 * T ^ 6) * T = 64 * ((L : ℝ) * T ^ 7) := by ring
      _ ≤ 64 * ((2 * X) * T ^ 7) := by linarith
      _ = 128 * (T ^ 7 * X) := by ring
      _ ≤ 128 * X ^ 22 := by linarith
  -- log 2 > 2/3
  have hlog : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have hlog0 : 0 < Real.log 2 := by linarith
  have hA0 : 0 ≤ cs * T ^ 2 * S := by positivity
  have hB0 : 0 ≤ 2 * (k : ℝ) / T := by positivity
  have h1 : (cs * T ^ 2 * S + 2 * k / T) / Real.log 2
      ≤ (3 / 2) * (cs * T ^ 2 * S + 2 * k / T) := by
    rw [div_le_iff₀ hlog0]
    have : 0 ≤ cs * T ^ 2 * S + 2 * k / T := by linarith
    nlinarith
  have h3 : (2 * k : ℝ) / T * (3 / 2) + k / T = 4 * k / T := by
    field_simp; ring
  -- E ≤ (3/2) cs T² S + 4k/T
  have hE' : (cs * T ^ 2 * S + 2 * k / T) / Real.log 2 + k / T
      ≤ (3 / 2) * (cs * T ^ 2 * S) + 4 * k / T := by linarith
  have h2 : cs * T ^ 2 * S ≤ cs * (X ^ 22 * S) := by
    have : T ^ 2 * S ≤ X ^ 22 * S := mul_le_mul_of_nonneg_right hT2 (by linarith)
    calc cs * T ^ 2 * S = cs * (T ^ 2 * S) := by ring
      _ ≤ cs * (X ^ 22 * S) := mul_le_mul_of_nonneg_left this hcs
  have hcsY : 0 ≤ cs * (X ^ 22 * S) := by positivity
  have hCeY : 0 ≤ Ce * (X ^ 22 * S) := by positivity
  have hCbY : 0 ≤ Cb * (X ^ 22 * S) := by positivity
  have hR' : R2 ≤ (3 / 2) * (cs * T ^ 2 * S) + 4 * k / T := le_trans hR hE'
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · have e1 : T ^ 2 * p ≤ X ^ 22 * S := mul_le_mul hT2 hpS (by positivity) (by positivity)
    have e2 : T ^ 2 * Real.sqrt (k * p) ≤ X ^ 22 * S := mul_le_mul hT2 hqS hsq0 (by positivity)
    have e3 : T ^ 3 ≤ X ^ 22 * S := le_trans hT3 hY
    have eCe : Ce * (T ^ 2 * p + T ^ 2 * Real.sqrt (k * p) + T ^ 3) ≤ Ce * (3 * (X ^ 22 * S)) :=
      mul_le_mul_of_nonneg_left (by linarith) hCe
    have e4 : T * p ≤ X ^ 22 * S := mul_le_mul hTl hpS (by positivity) (by positivity)
    have eCb1 : Cb * (T * p) ≤ Cb * (X ^ 22 * S) := mul_le_mul_of_nonneg_left e4 hCb
    have e5 : (L : ℝ) * (r : ℝ) ^ 2 * T * (p + Real.sqrt (k * p)) ≤ 128 * X ^ 22 * (2 * S) :=
      mul_le_mul hLr (by linarith) (by positivity) (by positivity)
    have eCb2 : Cb * ((L : ℝ) * (r : ℝ) ^ 2 * T * (p + Real.sqrt (k * p)))
        ≤ Cb * (128 * X ^ 22 * (2 * S)) := mul_le_mul_of_nonneg_left e5 hCb
    have hk24 : 6 * (d : ℝ) * (4 * k / T) = 24 * k / ((γ : ℝ) * (d : ℝ) ^ 2) := by
      rw [hT]
      have : (d : ℝ) ≠ 0 := by positivity
      have : (γ : ℝ) ≠ 0 := by positivity
      field_simp; ring
    have hdd : (d : ℝ) * (cs * T ^ 2 * S) ≤ cs * (X ^ 22 * S) := by
      have : (d : ℝ) * T ^ 2 * S ≤ X ^ 22 * S := mul_le_mul_of_nonneg_right hdT2 (by linarith)
      calc (d : ℝ) * (cs * T ^ 2 * S) = cs * ((d : ℝ) * T ^ 2 * S) := by ring
        _ ≤ cs * (X ^ 22 * S) := mul_le_mul_of_nonneg_left this hcs
    have h6 : 3 * ((L : ℝ) + 2) * R2 ≤ 3 * ((L : ℝ) + 2) * ((3 / 2) * (cs * T ^ 2 * S) + 4 * k / T) :=
      mul_le_mul_of_nonneg_left hR' (by positivity)
    rw [hL] at h6
    have h6' : 3 * (2 * (d : ℝ)) * ((3 / 2) * (cs * T ^ 2 * S) + 4 * k / T)
        = 9 * ((d : ℝ) * (cs * T ^ 2 * S)) + 6 * (d : ℝ) * (4 * k / T) := by ring
    rw [hL]
    linarith
  · have e1 : T ^ 2 * p ≤ X ^ 22 * S := mul_le_mul hT2 hpS (by positivity) (by positivity)
    have e4 : T * p ≤ X ^ 22 * S := mul_le_mul hTl hpS (by positivity) (by positivity)
    have e6 : T * ((r : ℝ) ^ 2 * p) ≤ 64 * (X ^ 22 * S) := by
      rw [hr2]
      have h7 : T ^ 7 ≤ X ^ 22 := le_trans hT7 (hpow 21 (by norm_num))
      have h8 : T ^ 7 * p ≤ X ^ 22 * S := mul_le_mul h7 hpS (by positivity) (by positivity)
      calc T * (64 * T ^ 6 * p) = 64 * (T ^ 7 * p) := by ring
        _ ≤ 64 * (X ^ 22 * S) := by linarith
    have hT2' : (3 / 2) * (cs * T ^ 2 * S) ≤ 2 * (cs * (X ^ 22 * S)) := by linarith
    have : T * (p + (r : ℝ) ^ 2 * p) = T * p + T * ((r : ℝ) ^ 2 * p) := by ring
    rw [this]
    linarith

end MSTUB.RunSketch

namespace MSTUB.RunLevel

theorem ends_card (t : ℕ) (ht : 0 < t) :
    ((Finset.range (t ^ 2)).filter (fun i => (i + 1) % t = 0)).card ≤ t := by
  have hsub : (Finset.range (t ^ 2)).filter (fun i => (i + 1) % t = 0) ⊆
      (Finset.range t).image (fun j => t * j + (t - 1)) := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hi.2
    rw [Finset.mem_image]
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · subst h; omega
      · exact h
    refine ⟨q - 1, ?_, ?_⟩
    · rw [Finset.mem_range]
      have : t * q ≤ t * t := by rw [← hq]; nlinarith [hi.1]
      have := Nat.le_of_mul_le_mul_left this ht
      omega
    · have : t * (q - 1) + t = t * q := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

theorem badRound_congr (t : ℕ) (a b : ℕ → Bool) (h : ∀ i, i < t ^ 2 → a i = b i) (j : ℕ)
    (hj : j < t ^ 2) : MSTUB.BadRound t a j ↔ MSTUB.BadRound t b j := by
  unfold MSTUB.BadRound
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by rw [← h j hj]; exact h1, fun i hi h3 h4 => by rw [← h i hi]; exact h2 i hi h3 h4⟩
    · exact Or.inr ⟨by rw [← h j hj]; exact h1, fun i hi h3 => h2 i hi (by rw [h i hi]; exact h3)⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by rw [h j hj]; exact h1, fun i hi h3 h4 => by rw [h i hi]; exact h2 i hi h3 h4⟩
    · exact Or.inr ⟨by rw [h j hj]; exact h1, fun i hi h3 => h2 i hi (by rw [← h i hi]; exact h3)⟩

theorem sqrt_sum_le {ι : Type} (s : Finset ι) (a : ι → ℕ) (p : ℝ) (hp : 0 ≤ p) :
    ∑ i ∈ s, Real.sqrt ((a i : ℝ) * p) ≤
      Real.sqrt ((∑ i ∈ s, (a i : ℝ)) * p) * Real.sqrt (s.card : ℝ) := by
  have h := Real.sum_sqrt_mul_sqrt_le s (f := fun i => (a i : ℝ) * p) (g := fun _ => (1 : ℝ))
    (fun i => by positivity) (fun _ => zero_le_one)
  simp only [Real.sqrt_one, mul_one, Finset.sum_const, nsmul_eq_mul] at h
  rwa [← Finset.sum_mul] at h

theorem level {m : ℕ} (I : MSTUB.CertInst m) (c : MSTUB.CertComps I) (d r L : ℕ)
    (A Bc gc Ce Cb cs : ℝ) (hc : c.Good r L A Bc gc Ce Cb cs) (hr : 8 * c.t ^ 3 ≤ r)
    (hd : 1 ≤ d) (hL : L + 2 = 2 * d) (hk : 0 < I.k)
    (hBc : 0 ≤ Bc) (hgc : 0 ≤ gc) (hCe : 0 ≤ Ce) (hCb : 0 ≤ Cb) (hA : Cb ≤ A)
    (w : Fin m → ℝ) (hw : Function.Injective w) :
    MSTUB.IsForest I.ends (c.prog.eval w).1 ∧ (∀ e ∈ (c.prog.eval w).1, I.Adm w e) ∧
    (∀ e ∈ (c.prog.eval w).2.1, ¬ I.Adm w e ∧ (c.prog.eval w).2.2 e = I.badPos w e) ∧
    (((MSTUB.unsupported I.ends (w ∘ I.lab) (c.prog.eval w).1 \ (c.prog.eval w).2.1).card : ℝ)
      ≤ Bc / 2 * I.size + gc * I.k
        + ((cs * (c.t : ℝ) ^ 2 * I.size + 2 * I.k / c.t) / Real.log 2 + I.k / c.t)) ∧
    ∃ RR : ℝ, RR ≤ (cs * (c.t : ℝ) ^ 2 * I.size + 2 * I.k / c.t) / Real.log 2 + I.k / c.t ∧
      (c.prog.cmps w : ℝ)
        ≤ A * I.k + 3 * ∑ e ∈ (c.prog.eval w).2.1, (I.firstBad w e : ℝ)
          + Bc / 2 * I.size + gc * I.k
          + Ce * ((c.t : ℝ) ^ 2 * I.p + (c.t : ℝ) ^ 2 * Real.sqrt (I.k * I.p) + (c.t : ℝ) ^ 3)
          + Cb * c.t * I.p + Cb * L * (r : ℝ) ^ 2 * c.t * (I.p + Real.sqrt (I.k * I.p))
          + 3 * ((L : ℝ) + 2) * RR ∧
      (c.prog.oracleEdges w : ℝ)
        ≤ Bc / 2 * I.size + gc * I.k + 2 * (c.t : ℝ) ^ 2 * I.p
          + c.t * (I.p + (r : ℝ) ^ 2 * I.p) + RR := by
  obtain ⟨ht, hρ, hrec, hsched, hest, hbatch, hres, hch⟩ := hc
  set Q : MSTUB.CertParams I := ⟨c.t, c.ρ, c.est, c.batch, c.rescan, c.child⟩ with hQ
  have hprog : c.prog = Q.prog := rfl
  have hp : 0 < I.p := Fin.pos (I.ends ⟨0, hk⟩).1
  have hr2 : 2 * Q.t < r := by
    have : c.t ≤ c.t ^ 3 := Nat.le_self_pow (by norm_num) _
    show 2 * c.t < r
    omega
  have hrec' : ∀ e, (I.record e).length ≤ 2 * (d - 1) := fun e => by have := hrec e; omega
  have hchild : ∀ I' : MSTUB.CertInst m, I'.p < I.p → (∀ e, (I'.record e).length ≤ 2 * d) →
      MSTUB.CertSpecP A (fun _ => Bc) (fun _ => gc) (d + 1) I' (Q.child I') :=
    fun I' h1 h2 => hch I' h1 (fun e => by have := h2 e; omega)
  have hresc : ∀ (S : Finset (Fin I.k)) (w : Fin m → ℝ), Function.Injective w →
      (∀ e ∈ S, ¬ I.Adm w e) → ∀ e ∈ S, (Q.rescan S).eval w e = I.badPos w e :=
    fun S w _ _ e he => (hres S w).1 e he
  obtain ⟨INV1, INV2⟩ := MSTUB.certprog_invariants A (fun _ => Bc) (fun _ => gc) d r I Q ht hr2
    hk hd hrec' (fun σ Bt w' hw' => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hbatch σ Bt w' hw'
      exact ⟨h1, h2, h4, h5, h6, h7, h8⟩) hresc hchild w hw
  obtain ⟨ERR1, ERR2⟩ := MSTUB.certprog_errors A (fun _ => Bc) (fun _ => gc) d r I Q ht hr2
    hk hd hρ hrec' (fun σ Bt w' hw' => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hbatch σ Bt w' hw'
      exact ⟨h1, h2, h4, h5, h6, h7, h8, h9⟩) hresc hchild w hw
  obtain ⟨AC1, AC2, AC3, AC4, AC5, AC6, AC7, AC8⟩ := MSTUB.certprog_accounting A (fun _ => Bc)
    (fun _ => gc) d r I Q ht hr2 hk hd hρ hrec' (fun σ Bt w' hw' => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hbatch σ Bt w' hw'
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩) hresc hchild w hw
  have hQt : Q.t = c.t := rfl
  set T2 := Q.t ^ 2 with hT2
  set ends := (Finset.range T2).filter (fun i => (i + 1) % Q.t = 0) with hends
  have hS : ∀ i, i < T2 → MSTUB.CertSpecP A (fun _ => Bc) (fun _ => gc) (d + 1) (Q.childI w i)
      (Q.child (Q.childI w i)) := fun i hi => hchild _ (INV2 i hi).1 (INV2 i hi).2.1
  have hCU : ∀ i, i < T2 → (((MSTUB.unsupported (Q.childI w i).ends (w ∘ (Q.childI w i).lab)
      (Q.childOut w i).1 \ (Q.childOut w i).2.1).card : ℝ)
        ≤ Bc * (Q.childI w i).size + gc * (Q.childI w i).k) :=
    fun i hi => (hS i hi w hw).2.2.2.1
  have hCC : ∀ i, i < T2 → (((Q.child (Q.childI w i)).cmps w : ℝ) ≤ A * (Q.childI w i).k
      + 3 * ∑ j ∈ (Q.childOut w i).2.1, ((Q.childI w i).firstBad w j : ℝ)
      + Bc * (Q.childI w i).size + gc * (Q.childI w i).k) :=
    fun i hi => (hS i hi w hw).2.2.2.2.1
  have hCO : ∀ i, i < T2 → (((Q.child (Q.childI w i)).oracleEdges w : ℝ)
      ≤ Bc * (Q.childI w i).size + gc * (Q.childI w i).k) :=
    fun i hi => (hS i hi w hw).2.2.2.2.2
  -- the rounds partition the edges
  have hrnd : ∑ i ∈ Finset.range T2, (Q.rnd i).card = I.k := by
    have := Finset.card_eq_sum_card_fiberwise (f := Q.ρ) (s := Finset.univ)
      (t := Finset.range T2) (fun e _ => Finset.mem_range.2 (hρ e))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  have hrndR : ∑ i ∈ Finset.range T2, ((Q.rnd i).card : ℝ) = I.k := by exact_mod_cast hrnd
  have hKs : ∑ i ∈ Finset.range T2, (Q.childI w i).k ≤ I.k := by
    have := AC1; omega
  have hKsR : ∑ i ∈ Finset.range T2, ((Q.childI w i).k : ℝ) ≤ I.k := by exact_mod_cast hKs
  have hBtk : ∀ i ∈ ends, (Q.mid w i).Bt.card ≤ I.k := fun i hi =>
    le_trans (Finset.single_le_sum (f := fun i => (Q.mid w i).Bt.card) (fun _ _ => Nat.zero_le _) hi)
      (by have := AC1; omega)
  have hAC1R : ∑ i ∈ Finset.range T2, ((Q.childI w i).k : ℝ) + ∑ i ∈ ends, ((Q.mid w i).Bt.card : ℝ)
      ≤ I.k := by exact_mod_cast AC1
  -- portals: 4 Σ p_i ≤ p
  have hPs : 4 * ∑ i ∈ Finset.range T2, (Q.childI w i).p ≤ I.p := by
    have each : ∀ i ∈ Finset.range T2, (Q.childI w i).p * r ≤ 2 * I.p * Q.t := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have h1 := (INV1 i hi'.le).2.2.2.2.2
      have h2 : i / Q.t < Q.t := (Nat.div_lt_iff_lt_mul ht).2 (by rw [← pow_two]; exact hi')
      calc (Q.childI w i).p * r = (Q.st w i).P.card * r := rfl
        _ ≤ 2 * I.p * (i / Q.t) := h1
        _ ≤ 2 * I.p * Q.t := Nat.mul_le_mul_left _ h2.le
    have hsum := Finset.sum_le_sum each
    rw [← Finset.sum_mul, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    have h8 : (∑ i ∈ Finset.range T2, (Q.childI w i).p) * (8 * Q.t ^ 3)
        ≤ (∑ i ∈ Finset.range T2, (Q.childI w i).p) * r := Nat.mul_le_mul_left _ hr
    have : 4 * (∑ i ∈ Finset.range T2, (Q.childI w i).p) * (2 * Q.t ^ 3) ≤ I.p * (2 * Q.t ^ 3) := by
      calc 4 * (∑ i ∈ Finset.range T2, (Q.childI w i).p) * (2 * Q.t ^ 3)
          = (∑ i ∈ Finset.range T2, (Q.childI w i).p) * (8 * Q.t ^ 3) := by ring
        _ ≤ T2 * (2 * I.p * Q.t) := h8.trans hsum
        _ = I.p * (2 * Q.t ^ 3) := by rw [hT2]; ring
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  have hsz : ∑ i ∈ Finset.range T2, (Q.childI w i).size ≤ I.size / 2 := by
    have hP4 : ∑ i ∈ Finset.range T2, ((Q.childI w i).p : ℝ) ≤ I.p / 4 := by
      have : ((4 * ∑ i ∈ Finset.range T2, (Q.childI w i).p : ℕ) : ℝ) ≤ (I.p : ℝ) := by
        exact_mod_cast hPs
      push_cast at this
      linarith
    exact MSTUB.sum_size_half (Finset.range T2) (fun i => ((Q.childI w i).p : ℝ))
      (fun i => ((Q.childI w i).k : ℝ)) I.p I.k (fun _ _ => by positivity) (fun _ _ => by positivity)
      hP4 hKsR
  have hsz0 : ∀ i, 0 ≤ (Q.childI w i).size := fun i => by
    unfold MSTUB.CertInst.size; positivity
  have ht0 : (0 : ℝ) < Q.t := by exact_mod_cast ht
  -- wrong estimates: at most k/t
  set Wn : ℕ := ∑ i ∈ Finset.range T2, ((Q.rnd i).filter (fun e =>
      Q.estOut w i e ≠ MSTUB.pref I.ends (w ∘ I.lab) (Q.st w i).σ (Q.st w i).F e)).card with hWn
  have hW : (Wn : ℝ) ≤ I.k / Q.t := by
    have each : ∀ i ∈ Finset.range T2, ((Q.rnd i).filter (fun e =>
        Q.estOut w i e ≠ MSTUB.pref I.ends (w ∘ I.lab) (Q.st w i).σ (Q.st w i).F e)).card * Q.t
          ≤ (Q.rnd i).card := fun i hi =>
      (hest _ _ _ (INV1 i (Finset.mem_range.1 hi).le).2.2.2.1 (INV1 i (Finset.mem_range.1 hi).le).1
        w hw).1
    have h1 := Finset.sum_le_sum each
    rw [← Finset.sum_mul, hrnd] at h1
    have h2 : (Wn : ℝ) * Q.t ≤ I.k := by exact_mod_cast h1
    rw [le_div_iff₀ ht0]; exact h2
  -- bad rounds
  set Bn : ℕ := (Finset.univ.filter (fun e => MSTUB.BadRound Q.t
      (fun i => MSTUB.pref I.ends (w ∘ I.lab) (Q.st w i).σ (Q.st w i).F e) (Q.ρ e))).card with hBn
  have hB : (Bn : ℝ) * Real.log 2 ≤ cs * (Q.t : ℝ) ^ 2 * I.size + 2 * I.k / Q.t := by
    have hb := hsched w hw (fun i => (Q.st w (min i T2)).σ) (fun i => (Q.st w (min i T2)).F)
      (fun i => (INV1 _ (min_le_right _ _)).2.2.2.1) (fun i => (INV1 _ (min_le_right _ _)).1)
    have heq : (Finset.univ.filter (fun e => MSTUB.BadRound c.t (fun i => MSTUB.pref I.ends
        (w ∘ I.lab) ((fun i => (Q.st w (min i T2)).σ) i) ((fun i => (Q.st w (min i T2)).F) i) e)
        (c.ρ e))) = (Finset.univ.filter (fun e => MSTUB.BadRound Q.t
        (fun i => MSTUB.pref I.ends (w ∘ I.lab) (Q.st w i).σ (Q.st w i).F e) (Q.ρ e))) := by
      refine Finset.filter_congr (fun e _ => badRound_congr Q.t _ _ (fun i hi => ?_) _ (hρ e))
      have hmin : min i T2 = i := min_eq_left hi.le
      dsimp only
      rw [hmin]
    rw [heq] at hb
    exact hb
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hE : (Wn : ℝ) + Bn ≤ (cs * (Q.t : ℝ) ^ 2 * I.size + 2 * I.k / Q.t) / Real.log 2 + I.k / Q.t := by
    have : (Bn : ℝ) ≤ (cs * (Q.t : ℝ) ^ 2 * I.size + 2 * I.k / Q.t) / Real.log 2 := by
      rw [le_div_iff₀ hlog]; exact hB
    linarith
  have E1 : (MSTUB.unsupported I.ends (w ∘ I.lab) (Q.st w T2).F \ (Q.st w T2).R).card ≤
      (∑ i ∈ Finset.range T2,
        (MSTUB.unsupported (Q.childI w i).ends (w ∘ (Q.childI w i).lab) (Q.childOut w i).1 \
          (Q.childOut w i).2.1).card) + Wn + Bn := ERR1
  have E2 : ∑ i ∈ Finset.range T2, (Q.R2 w i).card ≤ Wn + Bn := ERR2
  set E : ℝ := (cs * (Q.t : ℝ) ^ 2 * I.size + 2 * I.k / Q.t) / Real.log 2 + I.k / Q.t with hEdef
  set RR : ℝ := ∑ i ∈ Finset.range T2, ((Q.R2 w i).card : ℝ) with hRRdef
  have hRR0 : 0 ≤ RR := Finset.sum_nonneg (fun _ _ => by positivity)
  have hRRE : RR ≤ E := by
    have : RR ≤ (Wn : ℝ) + Bn := by rw [hRRdef]; exact_mod_cast E2
    linarith
  have hKs0 : 0 ≤ ∑ i ∈ Finset.range T2, ((Q.childI w i).k : ℝ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hSs0 : 0 ≤ ∑ i ∈ Finset.range T2, (Q.childI w i).size :=
    Finset.sum_nonneg (fun i _ => hsz0 i)
  -- the children's share: Σ (Bc size_i + gc k_i) ≤ Bc/2 size + gc k
  have hchildShare : Bc * ∑ i ∈ Finset.range T2, (Q.childI w i).size
      + gc * ∑ i ∈ Finset.range T2, ((Q.childI w i).k : ℝ) ≤ Bc / 2 * I.size + gc * I.k := by
    have h4 : Bc * ∑ i ∈ Finset.range T2, (Q.childI w i).size ≤ Bc * (I.size / 2) :=
      mul_le_mul_of_nonneg_left hsz hBc
    have h5 : gc * ∑ i ∈ Finset.range T2, ((Q.childI w i).k : ℝ) ≤ gc * I.k :=
      mul_le_mul_of_nonneg_left hKsR hgc
    linarith
  have hU : (((MSTUB.unsupported I.ends (w ∘ I.lab) (Q.st w T2).F \ (Q.st w T2).R).card : ℝ)
      ≤ Bc / 2 * I.size + gc * I.k + E) := by
    have h1 : ((MSTUB.unsupported I.ends (w ∘ I.lab) (Q.st w T2).F \ (Q.st w T2).R).card : ℝ)
        ≤ (∑ i ∈ Finset.range T2,
          ((MSTUB.unsupported (Q.childI w i).ends (w ∘ (Q.childI w i).lab) (Q.childOut w i).1 \
            (Q.childOut w i).2.1).card : ℝ)) + Wn + Bn := by exact_mod_cast E1
    have h2 := Finset.sum_le_sum (fun i hi => hCU i (Finset.mem_range.1 hi))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
    linarith
  -- comparisons
  have hcm : Q.prog.cmps w = ∑ i ∈ Finset.range T2,
      ((Q.est (Q.st w i).σ (Q.st w i).F (Q.rnd i)).cost (w ∘ I.lab) + (Q.child (Q.childI w i)).cmps w)
      + ∑ i ∈ ends, ((Q.batch (Q.mid w i).σ (Q.mid w i).Bt).cost w
        + (Q.rescan (Q.batchOut w i).2.2.2).cost w) := by
    rw [Q.prog_cmps, hends, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Q.step_cmps, Q.round_cmps]
    split_ifs with h
    · have hm : (MSTUB.roundStep I Q.ρ Q.est Q.child i (Q.st w i)).eval w = Q.mid w i := rfl
      rw [hm, AC6 i (by rw [hends]; exact Finset.mem_filter.2 ⟨hi, h⟩)]
    · rfl
  have hoe : Q.prog.oracleEdges w = ∑ i ∈ Finset.range T2,
      ((Q.child (Q.childI w i)).oracleEdges w + (Q.mergeSet w i).card)
      + ∑ i ∈ ends, ((Q.mid w i).F ∪ (Q.batchOut w i).1).card := by
    rw [Q.prog_oracleEdges, hends, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Q.step_oracleEdges, AC8]
    split_ifs with h
    · have hm : (MSTUB.roundStep I Q.ρ Q.est Q.child i (Q.st w i)).eval w = Q.mid w i := rfl
      rw [hm, AC7 i (by rw [hends]; exact Finset.mem_filter.2 ⟨hi, h⟩)]
    · rfl
  have hT2R : ((T2 : ℕ) : ℝ) = (Q.t : ℝ) ^ 2 := by rw [hT2]; push_cast; ring
  have hk0 : (0 : ℝ) ≤ I.k := by positivity
  have hp0 : (0 : ℝ) ≤ I.p := by positivity
  have hsqkp : 0 ≤ Real.sqrt ((I.k : ℝ) * I.p) := Real.sqrt_nonneg _
  have hA0 : 0 ≤ A := le_trans hCb hA
  have hne : (ends.card : ℝ) ≤ Q.t := by
    have h : ends.card ≤ Q.t := ends_card Q.t ht
    exact_mod_cast h
  have hne0 : (0 : ℝ) ≤ ends.card := by positivity
  -- estimator costs
  have hEq : ∑ i ∈ Finset.range T2, Real.sqrt (((Q.rnd i).card : ℝ) * I.p)
      ≤ Q.t * Real.sqrt ((I.k : ℝ) * I.p) := by
    have h := sqrt_sum_le (Finset.range T2) (fun i => (Q.rnd i).card) (I.p : ℝ) hp0
    rw [hrndR, Finset.card_range, hT2R, Real.sqrt_sq ht0.le] at h
    linarith
  have hest_i : ∀ i ∈ Finset.range T2,
      ((Q.est (Q.st w i).σ (Q.st w i).F (Q.rnd i)).cost (w ∘ I.lab) : ℝ)
        ≤ Ce * I.p + Ce * Q.t * Real.sqrt (((Q.rnd i).card : ℝ) * I.p) + Ce * Q.t := by
    intro i hi
    have h := (hest (Q.st w i).σ (Q.st w i).F (Q.rnd i) (INV1 i (Finset.mem_range.1 hi).le).2.2.2.1
      (INV1 i (Finset.mem_range.1 hi).le).1 w hw).2
    have h' : ((Q.est (Q.st w i).σ (Q.st w i).F (Q.rnd i)).cost (w ∘ I.lab) : ℝ)
        ≤ Ce * (I.p + Q.t * Real.sqrt (((Q.rnd i).card : ℝ) * I.p) + Q.t) := h
    linarith
  have F1 := Finset.sum_le_sum hest_i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at F1
  rw [hT2R] at F1
  -- child costs
  have hfbsplit : ∀ i, i < T2 → (∑ j ∈ (Q.childOut w i).2.1, ((Q.childI w i).firstBad w j : ℝ))
      ≤ ∑ j ∈ Q.up w i, ((Q.childI w i).firstBad w j : ℝ) + 2 * d * (Q.R2 w i).card := by
    intro i hi
    have hsub : Q.R2 w i ⊆ (Q.childOut w i).2.1 := Finset.filter_subset _ _
    rw [← Finset.sum_sdiff hsub]
    have h2 : ∑ j ∈ Q.R2 w i, ((Q.childI w i).firstBad w j : ℝ) ≤ ∑ j ∈ Q.R2 w i, (2 * d : ℝ) :=
      Finset.sum_le_sum (fun j hj => by have := AC3 i hi j hj; exact_mod_cast this)
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : ∑ j ∈ (Q.childOut w i).2.1 \ Q.R2 w i, ((Q.childI w i).firstBad w j : ℝ) =
        ∑ j ∈ Q.up w i, ((Q.childI w i).firstBad w j : ℝ) := rfl
    linarith
  have hchild_i : ∀ i ∈ Finset.range T2, ((Q.child (Q.childI w i)).cmps w : ℝ)
      ≤ A * (Q.childI w i).k + 3 * ∑ j ∈ Q.up w i, ((Q.childI w i).firstBad w j : ℝ)
        + 3 * (2 * d) * ((Q.R2 w i).card : ℝ) + Bc * (Q.childI w i).size
        + gc * (Q.childI w i).k := by
    intro i hi
    have h1 := hCC i (Finset.mem_range.1 hi)
    have h2 := hfbsplit i (Finset.mem_range.1 hi)
    linarith
  have F3 := Finset.sum_le_sum hchild_i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at F3
  -- block ends
  have hblock_i : ∀ i ∈ ends, ((Q.batch (Q.mid w i).σ (Q.mid w i).Bt).cost w : ℝ)
      + ((Q.rescan (Q.batchOut w i).2.2.2).cost w : ℝ)
      ≤ Cb * ((Q.mid w i).Bt.card : ℝ) + Cb * I.p + Cb * L * (r : ℝ) ^ 2 * I.p
        + Cb * L * (r : ℝ) ^ 2 * Real.sqrt (((Q.mid w i).Bt.card : ℝ) * I.p)
        + 3 * ∑ e ∈ (Q.batchOut w i).2.2.2, (I.firstBad w e : ℝ) := by
    intro i _
    obtain ⟨-, -, -, -, -, -, -, -, -, h10⟩ := hbatch (Q.mid w i).σ (Q.mid w i).Bt w hw
    have h10' : ((Q.batch (Q.mid w i).σ (Q.mid w i).Bt).cost w : ℝ)
        ≤ Cb * ((Q.mid w i).Bt.card + I.p)
          + Cb * L * (r : ℝ) ^ 2 * (I.p + Real.sqrt (((Q.mid w i).Bt.card : ℝ) * I.p))
          + 2 * ∑ e ∈ (Q.batchOut w i).2.2.2, (I.firstBad w e : ℝ) := h10
    have h11 : ((Q.rescan (Q.batchOut w i).2.2.2).cost w : ℝ)
        ≤ ∑ e ∈ (Q.batchOut w i).2.2.2, (I.firstBad w e : ℝ) := by
      have := (hres (Q.batchOut w i).2.2.2 w).2
      exact_mod_cast this
    linarith
  have F4 := Finset.sum_le_sum hblock_i
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at F4
  have hSq : ∑ i ∈ ends, Real.sqrt (((Q.mid w i).Bt.card : ℝ) * I.p)
      ≤ Q.t * Real.sqrt ((I.k : ℝ) * I.p) := by
    have h1 : ∑ i ∈ ends, Real.sqrt (((Q.mid w i).Bt.card : ℝ) * I.p)
        ≤ ∑ i ∈ ends, Real.sqrt ((I.k : ℝ) * I.p) := by
      refine Finset.sum_le_sum (fun i hi => Real.sqrt_le_sqrt ?_)
      have : ((Q.mid w i).Bt.card : ℝ) ≤ I.k := by exact_mod_cast hBtk i hi
      exact mul_le_mul_of_nonneg_right this hp0
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right hne hsqkp
    linarith
  have hAC2 : ∑ i ∈ Finset.range T2, ∑ j ∈ Q.up w i, ((Q.childI w i).firstBad w j : ℝ)
      + ∑ i ∈ ends, ∑ e ∈ (Q.batchOut w i).2.2.2, (I.firstBad w e : ℝ)
      ≤ ∑ e ∈ (Q.st w T2).R, (I.firstBad w e : ℝ) := by exact_mod_cast AC2
  have hBs0 : 0 ≤ ∑ i ∈ ends, ((Q.mid w i).Bt.card : ℝ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have P1 : Ce * Q.t * ∑ i ∈ Finset.range T2, Real.sqrt (((Q.rnd i).card : ℝ) * I.p)
      ≤ Ce * Q.t * (Q.t * Real.sqrt ((I.k : ℝ) * I.p)) :=
    mul_le_mul_of_nonneg_left hEq (by positivity)
  have P2 : A * ∑ i ∈ Finset.range T2, ((Q.childI w i).k : ℝ)
      + Cb * ∑ i ∈ ends, ((Q.mid w i).Bt.card : ℝ) ≤ A * I.k := by
    have h1 : Cb * ∑ i ∈ ends, ((Q.mid w i).Bt.card : ℝ) ≤ A * ∑ i ∈ ends, ((Q.mid w i).Bt.card : ℝ) :=
      mul_le_mul_of_nonneg_right hA hBs0
    have h2 := mul_le_mul_of_nonneg_left hAC1R hA0
    linarith
  have P4 : (ends.card : ℝ) * (Cb * I.p) ≤ Q.t * (Cb * I.p) :=
    mul_le_mul_of_nonneg_right hne (by positivity)
  have P5 : (ends.card : ℝ) * (Cb * L * (r : ℝ) ^ 2 * I.p) ≤ Q.t * (Cb * L * (r : ℝ) ^ 2 * I.p) :=
    mul_le_mul_of_nonneg_right hne (by positivity)
  have P6 : Cb * L * (r : ℝ) ^ 2 * ∑ i ∈ ends, Real.sqrt (((Q.mid w i).Bt.card : ℝ) * I.p)
      ≤ Cb * L * (r : ℝ) ^ 2 * (Q.t * Real.sqrt ((I.k : ℝ) * I.p)) :=
    mul_le_mul_of_nonneg_left hSq (by positivity)
  have hLR : (L : ℝ) + 2 = 2 * d := by exact_mod_cast hL
  -- oracle edges
  have horc_i : ∀ i ∈ Finset.range T2, ((Q.child (Q.childI w i)).oracleEdges w : ℝ)
      + ((Q.mergeSet w i).card : ℝ)
      ≤ Bc * (Q.childI w i).size + gc * (Q.childI w i).k + 2 * I.p + ((Q.R2 w i).card : ℝ) := by
    intro i hi
    have h1 := hCO i (Finset.mem_range.1 hi)
    have h2 : ((Q.mergeSet w i).card : ℝ) ≤ 2 * I.p + (Q.R2 w i).card := by
      exact_mod_cast AC4 i (Finset.mem_range.1 hi)
    linarith
  have F5 := Finset.sum_le_sum horc_i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at F5
  rw [hT2R] at F5
  have hend_i : ∀ i ∈ ends, ((((Q.mid w i).F ∪ (Q.batchOut w i).1).card : ℕ) : ℝ)
      ≤ I.p + (r : ℝ) ^ 2 * I.p := by
    intro i hi
    exact_mod_cast AC5 i hi
  have F6 := Finset.sum_le_sum hend_i
  rw [Finset.sum_const, nsmul_eq_mul] at F6
  have P7 : (ends.card : ℝ) * (I.p + (r : ℝ) ^ 2 * I.p) ≤ Q.t * (I.p + (r : ℝ) ^ 2 * I.p) :=
    mul_le_mul_of_nonneg_right hne (by positivity)
  -- assemble
  have hFin := INV1 T2 le_rfl
  rw [hprog, Q.prog_eval, ← hQt, ← hT2]
  refine ⟨hFin.1, hFin.2.1, hFin.2.2.1, hU, RR, hRRE, ?_, ?_⟩
  · rw [hcm]
    push_cast
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hLRR : 3 * ((L : ℝ) + 2) * RR
        = 3 * (2 * d) * ∑ i ∈ Finset.range T2, ((Q.R2 w i).card : ℝ) := by rw [hLR, hRRdef]
    linarith
  · rw [hoe]
    push_cast
    rw [Finset.sum_add_distrib]
    linarith

end MSTUB.RunLevel
theorem CGSol.S_MSTUB_cert_level_run.solution : ∃ (A C : ℝ) (a : ℕ), 0 ≤ A ∧ 0 ≤ C ∧
    ∀ γ : ℕ, 1 ≤ γ → ∀ Bc gc : ℝ, 0 ≤ Bc → 0 ≤ gc →
    ∀ (m d : ℕ), 1 ≤ d → ∀ I : MSTUB.CertInst m, (∀ e, (I.record e).length ≤ 2 * (d - 1)) →
      (∀ I' : MSTUB.CertInst m, I'.p < I.p → (∀ e, (I'.record e).length ≤ 2 * d) →
        ∃ T' : MSTUB.OTree m (Finset (Fin I'.k) × Finset (Fin I'.k) × (Fin I'.k → ℕ)),
          MSTUB.CertSpecP A (fun _ => Bc) (fun _ => gc) 0 I' T') →
      ∃ T : MSTUB.OTree m (Finset (Fin I.k) × Finset (Fin I.k) × (Fin I.k → ℕ)),
        ∀ w : Fin m → ℝ, Function.Injective w →
          MSTUB.IsForest I.ends (T.eval w).1 ∧
          (∀ e ∈ (T.eval w).1, I.Adm w e) ∧
          (∀ e ∈ (T.eval w).2.1, ¬ I.Adm w e ∧ (T.eval w).2.2 e = I.badPos w e) ∧
          (((MSTUB.unsupported I.ends (w ∘ I.lab) (T.eval w).1 \ (T.eval w).2.1).card : ℝ)
            ≤ Bc / 2 * I.size + gc * I.k + C * ((γ : ℝ) * d) ^ a * I.size
              + 4 * I.k / ((γ : ℝ) * (d : ℝ) ^ 3)) ∧
          ((T.cmps w : ℝ) ≤ A * I.k + 3 * ∑ e ∈ (T.eval w).2.1, (I.firstBad w e : ℝ)
            + Bc / 2 * I.size + gc * I.k + C * ((γ : ℝ) * d) ^ a * I.size
              + 24 * I.k / ((γ : ℝ) * (d : ℝ) ^ 2)) ∧
          ((T.oracleEdges w : ℝ) ≤ Bc / 2 * I.size + gc * I.k + C * ((γ : ℝ) * d) ^ a * I.size
              + 4 * I.k / ((γ : ℝ) * (d : ℝ) ^ 3)) := by
  obtain ⟨cs, hcs0, hsched⟩ := MSTUB.schedule_bad_count
  obtain ⟨Ce, hE⟩ := MSTUB.estimate_prefs
  obtain ⟨Cb, hB⟩ := MSTUB.batch_step
  have hCe0 : 0 ≤ max Ce 0 := le_max_right _ _
  have hCb0 : 0 ≤ max Cb 0 := le_max_right _ _
  refine ⟨max Cb 0, 3 * max Ce 0 + 300 * max Cb 0 + 20 * cs + 100, 22, hCb0, by positivity, ?_⟩
  intro γ hγ Bc gc hBc hgc m d hd I hI hch
  by_cases hk : I.k = 0
  · haveI : IsEmpty (Fin I.k) := by rw [hk]; infer_instance
    refine ⟨.leaf (∅, ∅, fun _ => 0), fun w hw => ?_⟩
    have hs : 0 ≤ I.size := by unfold MSTUB.CertInst.size; positivity
    simp only [MSTUB.OTree.eval_leaf, MSTUB.OTree.cmps_leaf, MSTUB.OTree.oracleEdges_leaf]
    refine ⟨fun e => isEmptyElim e, fun e => isEmptyElim e, fun e => isEmptyElim e, ?_, ?_, ?_⟩
    · rw [Finset.eq_empty_of_isEmpty (_ \ _)]
      simp only [Finset.card_empty, Nat.cast_zero, hk]
      positivity
    · simp only [Nat.cast_zero, hk, Finset.eq_empty_of_isEmpty (∅ : Finset (Fin I.k))]
      positivity
    · simp only [Nat.cast_zero, hk]
      positivity
  have hk1 : 0 < I.k := Nat.pos_of_ne_zero hk
  have hp1 : 0 < I.p := Fin.pos (I.ends ⟨0, hk1⟩).1
  set t : ℕ := γ * d ^ 3 with ht
  have ht0 : 0 < t := by positivity
  set r : ℕ := 8 * t ^ 3 with hr
  have hr0 : 0 < r := by positivity
  set L : ℕ := 2 * (d - 1) with hL
  obtain ⟨ρ, hρ, hρbad⟩ := hsched I.p I.k t ht0 I.ends
  obtain ⟨c, hct, hgood⟩ : ∃ c : MSTUB.CertComps I,
      c.t = t ∧ c.Good r L (max Cb 0) Bc gc (max Ce 0) (max Cb 0) cs := by
    refine ⟨⟨t, ρ,
      fun σ F S => if h : MSTUB.IsSpokes I.ends σ ∧ MSTUB.IsForest I.ends F then
        Classical.choose (hE I.p I.k t ht0 I.ends σ h.1 F h.2 S) else .leaf (fun _ => true),
      fun σ Bt => Classical.choose (hB m I L r hr0 hI σ Bt),
      fun S => Classical.choose (MSTUB.rescan_tree I S),
      fun I' => if h : I'.p < I.p ∧ ∀ e, (I'.record e).length ≤ 2 * d then
        Classical.choose (hch I' h.1 h.2) else .leaf (∅, ∅, fun _ => 0)⟩, rfl, ?_⟩
    refine ⟨ht0, hρ, hI, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw σs Fs hσs hFs
      exact hρbad (w ∘ I.lab) (hw.comp I.lab.injective) σs Fs hσs hFs
    · intro σ F S hσ hF w hw
      have hh : MSTUB.IsSpokes I.ends σ ∧ MSTUB.IsForest I.ends F := ⟨hσ, hF⟩
      dsimp only
      simp only [dif_pos hh]
      obtain ⟨h1, h2⟩ := Classical.choose_spec (hE I.p I.k t ht0 I.ends σ hσ F hF S)
        (w ∘ I.lab) (hw.comp I.lab.injective)
      refine ⟨h1, h2.trans ?_⟩
      apply mul_le_mul_of_nonneg_right (le_max_left _ _)
      positivity
    · intro σ Bt w hw
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
        Classical.choose_spec (hB m I L r hr0 hI σ Bt) w hw
      simp only [MSTUB.BatchSpec]
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10.trans ?_⟩
      have e1 : Cb ≤ max Cb 0 := le_max_left _ _
      have q1 : (0 : ℝ) ≤ (Bt.card : ℝ) + I.p := by positivity
      have q2 : (0 : ℝ) ≤ (L : ℝ) * (r : ℝ) ^ 2 * (I.p + Real.sqrt (Bt.card * I.p)) := by positivity
      nlinarith
    · intro S w
      exact Classical.choose_spec (MSTUB.rescan_tree I S) w
    · intro I' hI'p hI'r
      have hr2 : ∀ e, (I'.record e).length ≤ 2 * d := fun e => by
        have := hI'r e; omega
      have hh : I'.p < I.p ∧ ∀ e, (I'.record e).length ≤ 2 * d := ⟨hI'p, hr2⟩
      dsimp only
      rw [dif_pos hh]
      exact Classical.choose_spec (hch I' hh.1 hh.2)
  have hr8 : 8 * c.t ^ 3 ≤ r := by rw [hct]
  refine ⟨c.prog, fun w hw => ?_⟩
  have hLd : L + 2 = 2 * d := by omega
  obtain ⟨hF, hFadm, hR, U1, RR, U2, K1, K2⟩ := MSTUB.RunLevel.level I c d r L _ _ _ _ _ _ hgood
    hr8 hd hLd hk1 hBc hgc hCe0 hCb0 le_rfl w hw
  have htc : (c.t : ℝ) = (γ : ℝ) * (d : ℝ) ^ 3 := by rw [hct, ht]; push_cast; ring
  have hLc : (L : ℝ) + 2 = 2 * d := by exact_mod_cast hLd
  have hrc : (r : ℝ) = 8 * ((γ : ℝ) * (d : ℝ) ^ 3) ^ 3 := by rw [hr, ht]; push_cast; ring
  rw [htc] at U1 U2 K1 K2
  have hsz : I.size = (I.p : ℝ) + Real.sqrt ((I.k : ℝ) * I.p) := rfl
  obtain ⟨A1, A2, A3⟩ := MSTUB.RunSketch.arith γ d hγ hd I.k I.p hp1 (max Ce 0) (max Cb 0) cs
    hCe0 hCb0 hcs0 L r I.size ((γ : ℝ) * (d : ℝ) ^ 3) ((γ : ℝ) * d) hsz rfl rfl hLc hrc RR U2
  refine ⟨hF, hFadm, hR, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
