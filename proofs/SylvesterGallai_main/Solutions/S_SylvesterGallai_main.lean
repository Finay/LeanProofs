import Mathlib.Tactic

namespace CGSol.S_SylvesterGallai_main


/-- Kelly's descent step, with `w = p - q`, `v = r - q`, `x = q + a v`, `y = q + b v`.
If the angle of triangle `p x y` at `x` is not acute, then the squared distance from `x`
to line `p y` is smaller than the squared distance from `p` to line `q r`. -/
theorem sg_step_real (w1 w2 v1 v2 a b : ℝ) (hA : w2 * v1 - w1 * v2 ≠ 0) (hab : a ≠ b)
    (hdot : (b - a) * ((w1 * v1 + w2 * v2) - a * (v1 ^ 2 + v2 ^ 2)) ≤ 0) :
    ((b - a) * (w2 * v1 - w1 * v2)) ^ 2 / ((w1 - b * v1) ^ 2 + (w2 - b * v2) ^ 2) <
      (w2 * v1 - w1 * v2) ^ 2 / (v1 ^ 2 + v2 ^ 2) := by
  have hA2 : 0 < (w2 * v1 - w1 * v2) ^ 2 := by positivity
  have hVpos : 0 < v1 ^ 2 + v2 ^ 2 := by
    rcases eq_or_ne v1 0 with h1 | h1
    · rcases eq_or_ne v2 0 with h2 | h2
      · exfalso; apply hA; rw [h1, h2]; ring
      · positivity
    · positivity
  have hW : 0 < (w1 - a * v1) ^ 2 + (w2 - a * v2) ^ 2 := by
    rcases eq_or_ne (w1 - a * v1) 0 with h1 | h1
    · rcases eq_or_ne (w2 - a * v2) 0 with h2 | h2
      · exfalso; apply hA
        have e1 : w1 = a * v1 := by linarith
        have e2 : w2 = a * v2 := by linarith
        rw [e1, e2]; ring
      · positivity
    · positivity
  have hPY : (w1 - b * v1) ^ 2 + (w2 - b * v2) ^ 2
      = (w1 - a * v1) ^ 2 + (w2 - a * v2) ^ 2
        - 2 * ((b - a) * ((w1 * v1 + w2 * v2) - a * (v1 ^ 2 + v2 ^ 2)))
        + (b - a) ^ 2 * (v1 ^ 2 + v2 ^ 2) := by ring
  have hlt : (b - a) ^ 2 * (v1 ^ 2 + v2 ^ 2) < (w1 - b * v1) ^ 2 + (w2 - b * v2) ^ 2 := by
    rw [hPY]; linarith
  have hden : 0 < (w1 - b * v1) ^ 2 + (w2 - b * v2) ^ 2 := by
    have : 0 ≤ (b - a) ^ 2 * (v1 ^ 2 + v2 ^ 2) := by positivity
    linarith
  rw [div_lt_div_iff₀ hden hVpos, mul_pow]
  have := mul_lt_mul_of_pos_left hlt hA2
  linarith

/-- The descent step in point coordinates. `p` is off the line through `q`, `r`, and
`x = q + a (r - q)`, `y = q + b (r - q)` are distinct points of that line with a non-acute
angle of `p x y` at `x`. Then `x` is off the line `p y`, and it is strictly closer to that
line than `p` is to line `q r` (squared distances, as area² / base²). -/
theorem sg_step (p q r x y : ℝ × ℝ) (a b : ℝ)
    (hA : (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) ≠ 0) (hab : a ≠ b)
    (hx1 : x.1 = q.1 + a * (r.1 - q.1)) (hx2 : x.2 = q.2 + a * (r.2 - q.2))
    (hy1 : y.1 = q.1 + b * (r.1 - q.1)) (hy2 : y.2 = q.2 + b * (r.2 - q.2))
    (hdot : (b - a) * (((p.1 - q.1) * (r.1 - q.1) + (p.2 - q.2) * (r.2 - q.2))
        - a * ((r.1 - q.1) ^ 2 + (r.2 - q.2) ^ 2)) ≤ 0) :
    (p.1 - x.1) * (y.2 - x.2) - (p.2 - x.2) * (y.1 - x.1) ≠ 0 ∧
    ((p.1 - x.1) * (y.2 - x.2) - (p.2 - x.2) * (y.1 - x.1)) ^ 2 /
        ((p.1 - y.1) ^ 2 + (p.2 - y.2) ^ 2) <
      ((q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)) ^ 2 /
        ((q.1 - r.1) ^ 2 + (q.2 - r.2) ^ 2) := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  obtain ⟨r1, r2⟩ := r
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only at hA hx1 hx2 hy1 hy2 hdot ⊢
  subst hx1 hx2 hy1 hy2
  have hA' : (q1 - p1) * (r2 - p2) - (q2 - p2) * (r1 - p1)
      = (p2 - q2) * (r1 - q1) - (p1 - q1) * (r2 - q2) := by ring
  have hcr : (p1 - (q1 + a * (r1 - q1))) * (q2 + b * (r2 - q2) - (q2 + a * (r2 - q2)))
      - (p2 - (q2 + a * (r2 - q2))) * (q1 + b * (r1 - q1) - (q1 + a * (r1 - q1)))
      = -((b - a) * ((p2 - q2) * (r1 - q1) - (p1 - q1) * (r2 - q2))) := by ring
  have hV : (q1 - r1) ^ 2 + (q2 - r2) ^ 2 = (r1 - q1) ^ 2 + (r2 - q2) ^ 2 := by ring
  have hPY : (p1 - (q1 + b * (r1 - q1))) ^ 2 + (p2 - (q2 + b * (r2 - q2))) ^ 2
      = ((p1 - q1) - b * (r1 - q1)) ^ 2 + ((p2 - q2) - b * (r2 - q2)) ^ 2 := by ring
  rw [hA'] at hA ⊢
  rw [hcr, hV, hPY, neg_sq]
  refine ⟨neg_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hab)) hA), ?_⟩
  exact sg_step_real (p1 - q1) (p2 - q2) (r1 - q1) (r2 - q2) a b hA hab hdot

theorem solution (S : Finset (ℝ × ℝ))
    (h : ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S,
      (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) ≠ 0) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∀ r ∈ S,
      (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) = 0 → r = p ∨ r = q := by
  classical
  set T := (S ×ˢ S ×ˢ S).filter (fun t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
    (t.2.1.1 - t.1.1) * (t.2.2.2 - t.1.2) - (t.2.1.2 - t.1.2) * (t.2.2.1 - t.1.1) ≠ 0) with hT
  have memT : ∀ a b c : ℝ × ℝ, a ∈ S → b ∈ S → c ∈ S →
      (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0 → (a, b, c) ∈ T := by
    intro a b c ha hb hc habc
    simp only [hT, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha, hb, hc⟩, habc⟩
  have hne : T.Nonempty := by
    obtain ⟨p, hp, q, hq, r, hr, hpqr⟩ := h
    exact ⟨_, memT p q r hp hq hr hpqr⟩
  obtain ⟨⟨p, q, r⟩, hmem, hmin⟩ := T.exists_min_image (fun t =>
    ((t.2.1.1 - t.1.1) * (t.2.2.2 - t.1.2) - (t.2.1.2 - t.1.2) * (t.2.2.1 - t.1.1)) ^ 2 /
      ((t.2.1.1 - t.2.2.1) ^ 2 + (t.2.1.2 - t.2.2.2) ^ 2)) hne
  simp only [hT, Finset.mem_filter, Finset.mem_product] at hmem
  obtain ⟨⟨hp, hq, hr⟩, hA⟩ := hmem
  refine ⟨q, hq, r, hr, ?_, ?_⟩
  · rintro rfl; apply hA; ring
  intro s hs hcol
  by_contra hsne
  push_neg at hsne
  obtain ⟨hsq, hsr⟩ := hsne
  -- parametrize s = q + l (r - q)
  have hqr : r.1 - q.1 ≠ 0 ∨ r.2 - q.2 ≠ 0 := by
    by_contra hc; push_neg at hc; apply hA; rw [show r.1 = q.1 by linarith [hc.1],
      show r.2 = q.2 by linarith [hc.2]]; ring
  obtain ⟨l, hl1, hl2⟩ : ∃ l : ℝ, s.1 = q.1 + l * (r.1 - q.1) ∧ s.2 = q.2 + l * (r.2 - q.2) := by
    rcases hqr with h1 | h2
    · refine ⟨(s.1 - q.1) / (r.1 - q.1), ?_, ?_⟩
      · field_simp; ring
      · field_simp; linarith [hcol]
    · refine ⟨(s.2 - q.2) / (r.2 - q.2), ?_, ?_⟩
      · field_simp; linarith [hcol]
      · field_simp; ring
  have hl0 : l ≠ 0 := by
    rintro rfl; apply hsq; ext <;> simp [hl1, hl2]
  have hl1' : l ≠ 1 := by
    rintro rfl; apply hsr; ext <;> simp [hl1, hl2]
  have q1 : q.1 = q.1 + 0 * (r.1 - q.1) := by ring
  have q2 : q.2 = q.2 + 0 * (r.2 - q.2) := by ring
  have r1 : r.1 = q.1 + 1 * (r.1 - q.1) := by ring
  have r2 : r.2 = q.2 + 1 * (r.2 - q.2) := by ring
  -- any successful descent step contradicts minimality
  have finish : ∀ x y : ℝ × ℝ, x ∈ S → y ∈ S → ∀ a b : ℝ, a ≠ b →
      x.1 = q.1 + a * (r.1 - q.1) → x.2 = q.2 + a * (r.2 - q.2) →
      y.1 = q.1 + b * (r.1 - q.1) → y.2 = q.2 + b * (r.2 - q.2) →
      (b - a) * (((p.1 - q.1) * (r.1 - q.1) + (p.2 - q.2) * (r.2 - q.2))
        - a * ((r.1 - q.1) ^ 2 + (r.2 - q.2) ^ 2)) ≤ 0 → False := by
    intro x y hx hy a b hab hx1 hx2 hy1 hy2 hd
    obtain ⟨hne0, hlt⟩ := sg_step p q r x y a b hA hab hx1 hx2 hy1 hy2 hd
    have := hmin (x, p, y) (memT x p y hx hp hy hne0)
    simp only at this
    linarith
  set m := (p.1 - q.1) * (r.1 - q.1) + (p.2 - q.2) * (r.2 - q.2)
  set V := (r.1 - q.1) ^ 2 + (r.2 - q.2) ^ 2
  rcases lt_or_gt_of_ne hl0 with hneg | hpos
  · -- q lies between s and r
    rcases le_total m 0 with hm | hm
    · exact finish q r hq hr 0 1 (by norm_num) q1 q2 r1 r2 (by nlinarith)
    · exact finish q s hq hs 0 l (Ne.symm hl0) q1 q2 hl1 hl2 (by nlinarith)
  · rcases lt_or_gt_of_ne hl1' with hlt | hgt
    · -- s lies between q and r
      rcases le_total (m - l * V) 0 with hm | hm
      · exact finish s r hs hr l 1 hl1' hl1 hl2 r1 r2 (by nlinarith)
      · exact finish s q hs hq l 0 hl0 hl1 hl2 q1 q2 (by nlinarith)
    · -- r lies between q and s
      rcases le_total (m - 1 * V) 0 with hm | hm
      · exact finish r s hr hs 1 l (Ne.symm hl1') r1 r2 hl1 hl2 (by nlinarith)
      · exact finish r q hr hq 1 0 (by norm_num) r1 r2 q1 q2 (by nlinarith)


end CGSol.S_SylvesterGallai_main
