import Definitions.Def_MSTUB_Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort

namespace ChainMax
open MSTUB

noncomputable def bind {m : ℕ} {α β : Type} : DTree m α → (α → DTree m β) → DTree m β
  | .leaf a, f => f a
  | .cmp i j lt ge, f => .cmp i j (bind lt f) (bind ge f)

theorem eval_bind {m : ℕ} {α β : Type} (w : Fin m → ℝ) (t : DTree m α) (f : α → DTree m β) :
    (bind t f).eval w = (f (t.eval w)).eval w := by
  induction t with
  | leaf a => rfl
  | cmp i j lt ge ihl ihg =>
    simp only [bind, DTree.eval]
    split_ifs <;> assumption

theorem cost_bind {m : ℕ} {α β : Type} (w : Fin m → ℝ) (t : DTree m α) (f : α → DTree m β) :
    (bind t f).cost w = t.cost w + (f (t.eval w)).cost w := by
  induction t with
  | leaf a => simp [bind, DTree.cost, DTree.eval]
  | cmp i j lt ge ihl ihg =>
    simp only [bind, DTree.cost, DTree.eval]
    split_ifs <;> omega

noncomputable def seqAll {m : ℕ} {β : Type} : (q : ℕ) → (Fin q → DTree m β) → DTree m (Fin q → β)
  | 0, _ => .leaf (fun i => i.elim0)
  | q + 1, t => bind (t 0) (fun b => bind (seqAll q (fun i => t i.succ))
      (fun r => .leaf (Fin.cases b r)))

theorem seqAll_spec {m : ℕ} {β : Type} (w : Fin m → ℝ) :
    ∀ (q : ℕ) (t : Fin q → DTree m β),
      (∀ i, (seqAll q t).eval w i = (t i).eval w) ∧ (seqAll q t).cost w = ∑ i, (t i).cost w := by
  intro q
  induction q with
  | zero => intro t; exact ⟨fun i => i.elim0, by simp [seqAll, DTree.cost]⟩
  | succ q ih =>
    intro t
    obtain ⟨ih1, ih2⟩ := ih (fun i => t i.succ)
    refine ⟨fun i => ?_, ?_⟩
    · simp only [seqAll, eval_bind, DTree.eval]
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simp [ih1]
    · simp only [seqAll, cost_bind, DTree.cost]
      rw [Fin.sum_univ_succ, ih2]
      omega

/-- binary-search cost bound: the number of bits of `L`. -/
def gB (L : ℕ) : ℕ := if L = 0 then 0 else Nat.log 2 L + 1

theorem gB_mono {a b : ℕ} (h : a ≤ b) : gB a ≤ gB b := by
  unfold gB
  split_ifs with h1 h2 <;> try omega
  have := Nat.log_mono_right (b := 2) h
  omega

theorem gB_half (L : ℕ) (hL : 1 ≤ L) : gB (L / 2) + 1 ≤ gB L := by
  unfold gB
  rcases Nat.lt_or_ge L 2 with h2 | h2
  · have : L = 1 := by omega
    subst this; simp
  · have hpos : 0 < Nat.log 2 L := Nat.log_pos (by norm_num) h2
    have hd := Nat.log_div_base 2 L
    split_ifs with h3 h4 <;> omega

theorem gB_le (c h : ℕ) : gB c ≤ h + 1 + c / 2 ^ h := by
  unfold gB
  split_ifs with hc
  · exact Nat.zero_le _
  · have h1 : c < (c / 2 ^ h + 1) * 2 ^ h := by
      have := Nat.div_add_mod c (2 ^ h)
      have := Nat.mod_lt c (Nat.two_pow_pos h)
      nlinarith
    have h2 : c / 2 ^ h + 1 ≤ 2 ^ (c / 2 ^ h) := Nat.lt_two_pow_self
    have h3 : c < 2 ^ (h + c / 2 ^ h) := by
      rw [pow_add]
      calc c < (c / 2 ^ h + 1) * 2 ^ h := h1
        _ ≤ 2 ^ (c / 2 ^ h) * 2 ^ h := Nat.mul_le_mul_right _ h2
        _ = 2 ^ h * 2 ^ (c / 2 ^ h) := by ring
    have := Nat.log_lt_of_lt_pow hc h3
    omega

/-- Binary search for the threshold of a prefix-closed comparison predicate. -/
theorem bsearch {m : ℕ} (x : Fin m) : ∀ (L : ℕ) (a : Fin L → Fin m), ∃ D : DTree m ℕ,
    ∀ w : Fin m → ℝ, D.cost w ≤ gB L ∧ D.eval w ≤ L ∧
      ((∀ r s : Fin L, r ≤ s → w (a s) < w x → w (a r) < w x) →
        ∀ r : Fin L, ((r : ℕ) < D.eval w ↔ w (a r) < w x)) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro a
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    exact ⟨.leaf 0, fun w => ⟨by simp [DTree.cost, gB], by simp [DTree.eval], fun _ r => r.elim0⟩⟩
  · set mid := L / 2 with hmid
    have hmidL : mid < L := Nat.div_lt_self hL (by norm_num)
    obtain ⟨Dlo, hlo⟩ := ih mid hmidL (fun r => a ⟨r, by omega⟩)
    obtain ⟨Dhi, hhi⟩ := ih (L - mid - 1) (by omega) (fun r => a ⟨mid + 1 + r, by omega⟩)
    refine ⟨.cmp (a ⟨mid, hmidL⟩) x (bind Dhi (fun t => .leaf (mid + 1 + t)))
      (bind Dlo (fun t => .leaf t)), fun w => ?_⟩
    obtain ⟨clo, elo, slo⟩ := hlo w
    obtain ⟨chi, ehi, shi⟩ := hhi w
    have hglo : gB mid + 1 ≤ gB L := gB_half L hL
    have hghi : gB (L - mid - 1) ≤ gB mid := gB_mono (by omega)
    by_cases hc : w (a ⟨mid, hmidL⟩) < w x
    · simp only [DTree.cost, DTree.eval, if_pos hc, cost_bind, eval_bind]
      refine ⟨by omega, by omega, fun hmono r => ?_⟩
      by_cases hr : (r : ℕ) ≤ mid
      · have : w (a r) < w x := hmono r ⟨mid, hmidL⟩ (by simp only [Fin.le_def, Fin.val_mk]; omega) hc
        simp only [this, iff_true]; omega
      · have hmono' : ∀ r s : Fin (L - mid - 1), r ≤ s →
            w (a ⟨mid + 1 + s, by omega⟩) < w x → w (a ⟨mid + 1 + r, by omega⟩) < w x :=
          fun r s hrs => hmono _ _ (by simp only [Fin.le_def, Fin.val_mk] at hrs ⊢; omega)
        have := shi hmono' ⟨r - mid - 1, by omega⟩
        have hr' : (⟨mid + 1 + (r - mid - 1), by omega⟩ : Fin L) = r := by
          ext; simp; omega
        simp only [hr'] at this
        rw [← this]; constructor <;> intro <;> omega
    · simp only [DTree.cost, DTree.eval, if_neg hc, cost_bind, eval_bind]
      refine ⟨by omega, by omega, fun hmono r => ?_⟩
      by_cases hr : (r : ℕ) < mid
      · have hmono' : ∀ r s : Fin mid, r ≤ s →
            w (a ⟨s, by omega⟩) < w x → w (a ⟨r, by omega⟩) < w x :=
          fun r s hrs => hmono _ _ (by simp only [Fin.le_def, Fin.val_mk] at hrs ⊢; omega)
        exact slo hmono' ⟨r, hr⟩
      · have : ¬ w (a r) < w x := fun h => hc (hmono ⟨mid, hmidL⟩ r (by simp only [Fin.le_def, Fin.val_mk]; omega) h)
        simp only [this, iff_false]; omega

theorem geo1 (K : ℕ) :
    ∑ h ∈ Finset.range K, ((h : ℝ) + 1) * (1 / 2) ^ h = 4 - (2 * K + 4) * (1 / 2) ^ K := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast; ring

theorem geo1_le (K : ℕ) : ∑ h ∈ Finset.range K, ((h : ℝ) + 1) * (1 / 2) ^ h ≤ 4 := by
  rw [geo1]
  have : 0 ≤ (2 * (K : ℝ) + 4) * (1 / 2) ^ K := by positivity
  linarith

end ChainMax

namespace ChainMax
open MSTUB

section
variable {m q : ℕ} (par : ℕ → ℕ) (lab : ℕ → Fin m) (qs : Fin q → ℕ × ℕ)

/-- nodes at level `h` that some query passes through -/
def V (h : ℕ) : Finset ℕ :=
  (Finset.univ.filter (fun i : Fin q => h < (qs i).2)).image (fun i => par^[h] (qs i).1)

/-- query lengths `> h+1` of queries through `v` at level `h` -/
def KS (h v : ℕ) : Finset ℕ :=
  (Finset.univ.filter (fun i : Fin q => par^[h] (qs i).1 = v ∧ h + 1 < (qs i).2)).image
    (fun i => (qs i).2)

/-- number of queries through `v` at level `h` -/
def cnt (h v : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin q => h < (qs i).2 ∧ par^[h] (qs i).1 = v)).card

noncomputable def rep (h v : ℕ) (r : Fin (KS par qs h v).card) : Fin q :=
  Classical.choose (Finset.mem_image.mp ((KS par qs h v).orderEmbOfFin_mem rfl r))

theorem rep_spec (h v : ℕ) (r : Fin (KS par qs h v).card) :
    par^[h] (qs (rep par qs h v r)).1 = v ∧ h + 1 < (qs (rep par qs h v r)).2 ∧
      (qs (rep par qs h v r)).2 = (KS par qs h v).orderEmbOfFin rfl r := by
  obtain ⟨hmem, heq⟩ :=
    Classical.choose_spec (Finset.mem_image.mp ((KS par qs h v).orderEmbOfFin_mem rfl r))
  have hmem' := (Finset.mem_filter.mp hmem).2
  exact ⟨hmem'.1, hmem'.2, heq⟩

noncomputable def bsT (h v : ℕ) (S : Fin q → Option (Fin m)) : DTree m ℕ :=
  Classical.choose (bsearch (lab v) (KS par qs h v).card
    (fun r => (S (rep par qs h v r)).getD (lab v)))

open Classical in
noncomputable def upd (h : ℕ) (S : Fin q → Option (Fin m)) (ts : Fin (V par qs h).card → ℕ) :
    Fin q → Option (Fin m) := fun i =>
  if h < (qs i).2 then
    if (qs i).2 = h + 1 then some (lab (par^[h] (qs i).1))
    else if hx : ∃ r : Fin (V par qs h).card, (V par qs h).orderEmbOfFin rfl r = par^[h] (qs i).1 then
      if hy : ∃ r' : Fin (KS par qs h (par^[h] (qs i).1)).card,
          (KS par qs h (par^[h] (qs i).1)).orderEmbOfFin rfl r' = (qs i).2 then
        if ((Classical.choose hy : Fin _) : ℕ) < ts (Classical.choose hx) then
          some (lab (par^[h] (qs i).1)) else S i
      else S i
    else S i
  else S i

noncomputable def step (h : ℕ) (S : Fin q → Option (Fin m)) : DTree m (Fin q → Option (Fin m)) :=
  bind (seqAll (V par qs h).card (fun r => bsT par lab qs h ((V par qs h).orderEmbOfFin rfl r) S))
    (fun ts => .leaf (upd par lab qs h S ts))

noncomputable def go : ℕ → (Fin q → Option (Fin m)) → DTree m (Fin q → Option (Fin m))
  | 0, S => .leaf S
  | h + 1, S => bind (step par lab qs h S) (go h)

def IsMaxOn (w : Fin m → ℝ) (h : ℕ) (i : Fin q) (e : Fin m) : Prop :=
  (∃ j, h ≤ j ∧ j < (qs i).2 ∧ lab (par^[j] (qs i).1) = e) ∧
    ∀ j, h ≤ j → j < (qs i).2 → w (lab (par^[j] (qs i).1)) ≤ w e

def Inv (w : Fin m → ℝ) (h : ℕ) (S : Fin q → Option (Fin m)) : Prop :=
  ∀ i : Fin q, h < (qs i).2 → ∃ e, S i = some e ∧ IsMaxOn par lab qs w h i e

theorem mono_cmp (w : Fin m → ℝ) (h : ℕ) (i i' : Fin q) (e e' : Fin m)
    (hi : IsMaxOn par lab qs w (h + 1) i e) (hi' : IsMaxOn par lab qs w (h + 1) i' e')
    (hnode : par^[h] (qs i).1 = par^[h] (qs i').1) (hk : (qs i).2 ≤ (qs i').2) : w e ≤ w e' := by
  obtain ⟨⟨j, hj1, hj2, rfl⟩, -⟩ := hi
  have hpj : par^[j] (qs i).1 = par^[j] (qs i').1 := by
    have : j = (j - h) + h := by omega
    rw [this, Function.iterate_add_apply, Function.iterate_add_apply, hnode]
  rw [hpj]
  exact hi'.2 j hj1 (by omega)

theorem step_spec (w : Fin m → ℝ) (h : ℕ) (S : Fin q → Option (Fin m))
    (hS : Inv par lab qs w (h + 1) S) :
    Inv par lab qs w h ((step par lab qs h S).eval w) ∧
      (step par lab qs h S).cost w ≤ ∑ v ∈ V par qs h, gB (cnt par qs h v) := by
  obtain ⟨hsq1, hsq2⟩ := seqAll_spec w (V par qs h).card
    (fun r => bsT par lab qs h ((V par qs h).orderEmbOfFin rfl r) S)
  constructor
  · intro i hik
    simp only [step, eval_bind, DTree.eval, upd, if_pos hik]
    by_cases hk1 : (qs i).2 = h + 1
    · rw [if_pos hk1]
      refine ⟨_, rfl, ⟨h, le_rfl, hik, rfl⟩, fun j hj1 hj2 => ?_⟩
      have : j = h := by omega
      subst this; exact le_rfl
    · rw [if_neg hk1]
      have hvmem : par^[h] (qs i).1 ∈ V par qs h :=
        Finset.mem_image.mpr ⟨i, by simp [hik], rfl⟩
      have hx : ∃ r : Fin (V par qs h).card, (V par qs h).orderEmbOfFin rfl r = par^[h] (qs i).1 := by
        have : par^[h] (qs i).1 ∈ Set.range ((V par qs h).orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hvmem
        exact this
      have hkmem : (qs i).2 ∈ KS par qs h (par^[h] (qs i).1) :=
        Finset.mem_image.mpr ⟨i, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
      have hy : ∃ r' : Fin (KS par qs h (par^[h] (qs i).1)).card,
          (KS par qs h (par^[h] (qs i).1)).orderEmbOfFin rfl r' = (qs i).2 := by
        have : (qs i).2 ∈ Set.range ((KS par qs h (par^[h] (qs i).1)).orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hkmem
        exact this
      rw [dif_pos hx, dif_pos hy, hsq1]
      obtain ⟨ei, hei, hmaxi⟩ := hS i (by omega)
      -- the binary search at node v
      have hbs : bsT par lab qs h ((V par qs h).orderEmbOfFin rfl (Classical.choose hx)) S =
          bsT par lab qs h (par^[h] (qs i).1) S := by rw [Classical.choose_spec hx]
      rw [hbs]
      set v := par^[h] (qs i).1 with hv
      obtain ⟨-, -, hcorr⟩ := Classical.choose_spec (bsearch (lab v) (KS par qs h v).card
        (fun r => (S (rep par qs h v r)).getD (lab v))) w
      -- values at representatives
      have hrepval : ∀ r : Fin (KS par qs h v).card, ∃ e, S (rep par qs h v r) = some e ∧
          IsMaxOn par lab qs w (h + 1) (rep par qs h v r) e := by
        intro r
        obtain ⟨h1, h2, -⟩ := rep_spec par qs h v r
        exact hS _ (by omega)
      have hmono : ∀ r s : Fin (KS par qs h v).card, r ≤ s →
          w ((S (rep par qs h v s)).getD (lab v)) < w (lab v) →
          w ((S (rep par qs h v r)).getD (lab v)) < w (lab v) := by
        intro r s hrs hlt
        obtain ⟨er, her, hmr⟩ := hrepval r
        obtain ⟨es, hes, hms⟩ := hrepval s
        rw [her, Option.getD_some]
        rw [hes, Option.getD_some] at hlt
        obtain ⟨hr1, -, hr3⟩ := rep_spec par qs h v r
        obtain ⟨hs1, -, hs3⟩ := rep_spec par qs h v s
        have hle : (KS par qs h v).orderEmbOfFin rfl r ≤ (KS par qs h v).orderEmbOfFin rfl s :=
          ((KS par qs h v).orderEmbOfFin rfl).le_iff_le.mpr hrs
        exact lt_of_le_of_lt (mono_cmp par lab qs w h _ _ er es hmr hms (hr1.trans hs1.symm)
          (by rw [hr3, hs3]; exact hle)) hlt
      have hc := hcorr hmono (Classical.choose hy)
      -- compare representative with query i
      obtain ⟨er, her, hmr⟩ := hrepval (Classical.choose hy)
      obtain ⟨hr1, -, hr3⟩ := rep_spec par qs h v (Classical.choose hy)
      have hreq : (qs (rep par qs h v (Classical.choose hy))).2 = (qs i).2 := by
        rw [hr3, Classical.choose_spec hy]
      have hw1 : w er ≤ w ei := mono_cmp par lab qs w h _ _ er ei hmr hmaxi hr1 (le_of_eq hreq)
      have hw2 : w ei ≤ w er := mono_cmp par lab qs w h _ _ ei er hmaxi hmr hr1.symm (le_of_eq hreq.symm)
      rw [her, Option.getD_some] at hc
      by_cases hlt : ((Classical.choose hy : Fin _) : ℕ) <
          (bsT par lab qs h v S).eval w
      · rw [if_pos hlt]
        have hwl : w ei < w (lab v) := lt_of_le_of_lt hw2 (hc.mp hlt)
        refine ⟨_, rfl, ⟨h, le_rfl, hik, rfl⟩, fun j hj1 hj2 => ?_⟩
        rcases Nat.eq_or_lt_of_le hj1 with hj | hj
        · subst hj; exact le_rfl
        · exact le_trans (hmaxi.2 j hj hj2) (le_of_lt hwl)
      · rw [if_neg hlt]
        have hwl : w (lab v) ≤ w ei := by
          have : ¬ w er < w (lab v) := fun h' => hlt (hc.mpr h')
          exact le_trans (not_lt.mp this) hw1
        refine ⟨ei, hei, ⟨?_, fun j hj1 hj2 => ?_⟩⟩
        · obtain ⟨j, hj1, hj2, hj3⟩ := hmaxi.1
          exact ⟨j, by omega, hj2, hj3⟩
        · rcases Nat.eq_or_lt_of_le hj1 with hj | hj
          · subst hj; exact hwl
          · exact hmaxi.2 j hj hj2
  · simp only [step, cost_bind, DTree.cost, add_zero]
    rw [hsq2]
    calc ∑ r, (bsT par lab qs h ((V par qs h).orderEmbOfFin rfl r) S).cost w
        ≤ ∑ r : Fin (V par qs h).card, gB (cnt par qs h ((V par qs h).orderEmbOfFin rfl r)) := by
          apply Finset.sum_le_sum
          intro r _
          set v := (V par qs h).orderEmbOfFin rfl r
          obtain ⟨hcost, -, -⟩ := Classical.choose_spec (bsearch (lab v) (KS par qs h v).card
            (fun r => (S (rep par qs h v r)).getD (lab v))) w
          refine le_trans hcost (gB_mono ?_)
          refine le_trans Finset.card_image_le (Finset.card_le_card ?_)
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨by omega, hi.1⟩
      _ = ∑ v ∈ V par qs h, gB (cnt par qs h v) := by
          conv_rhs => rw [← Finset.map_orderEmbOfFin_univ (V par qs h) rfl]
          rw [Finset.sum_map]
          rfl

theorem go_spec (w : Fin m → ℝ) : ∀ (h : ℕ) (S : Fin q → Option (Fin m)),
    Inv par lab qs w h S →
    Inv par lab qs w 0 ((go par lab qs h S).eval w) ∧
      (go par lab qs h S).cost w ≤ ∑ j ∈ Finset.range h, ∑ v ∈ V par qs j, gB (cnt par qs j v) := by
  intro h
  induction h with
  | zero => intro S hS; exact ⟨hS, by simp [go, DTree.cost]⟩
  | succ h ih =>
    intro S hS
    obtain ⟨hI, hc⟩ := step_spec par lab qs w h S hS
    obtain ⟨hI', hc'⟩ := ih _ hI
    refine ⟨by simp only [go, eval_bind]; exact hI', ?_⟩
    simp only [go, cost_bind]
    rw [Finset.sum_range_succ]
    omega

theorem sum_cnt_le (j : ℕ) : ∑ v ∈ V par qs j, cnt par qs j v ≤ q := by
  have := Finset.card_eq_sum_card_image (fun i : Fin q => par^[j] (qs i).1)
    (Finset.univ.filter (fun i : Fin q => j < (qs i).2))
  have hle : (Finset.univ.filter (fun i : Fin q => j < (qs i).2)).card ≤ q := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin q)) (fun i : Fin q => j < (qs i).2)
  calc ∑ v ∈ V par qs j, cnt par qs j v
      = ∑ b ∈ (Finset.univ.filter (fun i : Fin q => j < (qs i).2)).image
          (fun i : Fin q => par^[j] (qs i).1),
          ((Finset.univ.filter (fun i : Fin q => j < (qs i).2)).filter
            (fun a => par^[j] (qs a).1 = b)).card := by
        unfold V cnt
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [Finset.filter_filter]
    _ ≤ q := by rw [← this]; exact hle

theorem level_bound {N : ℕ} (hV : ∀ h, (V par qs h).card * 2 ^ h ≤ N) (j : ℕ) :
    ((∑ v ∈ V par qs j, gB (cnt par qs j v) : ℕ) : ℝ) ≤
      (N : ℝ) * (((j : ℝ) + 1) * (1 / 2) ^ j) + (q : ℝ) * (1 / 2) ^ j := by
  have h1 : ∑ v ∈ V par qs j, gB (cnt par qs j v) ≤ (V par qs j).card * (j + 1) + q / 2 ^ j := by
    calc _ ≤ ∑ v ∈ V par qs j, (j + 1 + cnt par qs j v / 2 ^ j) :=
          Finset.sum_le_sum (fun v _ => gB_le _ _)
      _ = (V par qs j).card * (j + 1) + ∑ v ∈ V par qs j, cnt par qs j v / 2 ^ j := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ ≤ _ := by
          apply Nat.add_le_add_left
          rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos j), Finset.sum_mul]
          calc _ ≤ ∑ v ∈ V par qs j, cnt par qs j v :=
                Finset.sum_le_sum (fun v _ => Nat.div_mul_le_self _ _)
            _ ≤ q := sum_cnt_le par qs j
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  have h2 : ((V par qs j).card : ℝ) ≤ N * (1 / 2) ^ j := by
    have := hV j
    rw [one_div_pow, mul_one_div, le_div_iff₀ h2j]
    exact_mod_cast this
  have h3 : ((q / 2 ^ j : ℕ) : ℝ) ≤ q * (1 / 2) ^ j := by
    have := Nat.cast_div_le (α := ℝ) (m := q) (n := 2 ^ j)
    push_cast at this
    rw [one_div_pow, mul_one_div]; exact this
  have h1' : ((∑ v ∈ V par qs j, gB (cnt par qs j v) : ℕ) : ℝ) ≤
      ((V par qs j).card : ℝ) * ((j : ℝ) + 1) + ((q / 2 ^ j : ℕ) : ℝ) := by
    exact_mod_cast h1
  have hj0 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h2 hj0]

theorem total_bound {N : ℕ} (hV : ∀ h, (V par qs h).card * 2 ^ h ≤ N) (K : ℕ) :
    ∑ j ∈ Finset.range K, ∑ v ∈ V par qs j, gB (cnt par qs j v) ≤ 4 * (N + q) := by
  have hR : ((∑ j ∈ Finset.range K, ∑ v ∈ V par qs j, gB (cnt par qs j v) : ℕ) : ℝ) ≤
      4 * N + 2 * q := by
    rw [Nat.cast_sum]
    calc _ ≤ ∑ j ∈ Finset.range K, ((N : ℝ) * (((j : ℝ) + 1) * (1 / 2) ^ j) + (q : ℝ) * (1 / 2) ^ j) :=
          Finset.sum_le_sum (fun j _ => level_bound par qs hV j)
      _ = (N : ℝ) * ∑ j ∈ Finset.range K, (((j : ℝ) + 1) * (1 / 2) ^ j) +
            (q : ℝ) * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ (N : ℝ) * 4 + (q : ℝ) * 2 := by
          have hN : (0 : ℝ) ≤ N := by positivity
          have hq : (0 : ℝ) ≤ q := by positivity
          have := geo1_le K
          have := sum_geometric_two_le K
          nlinarith
      _ = 4 * N + 2 * q := by ring
  have : ((∑ j ∈ Finset.range K, ∑ v ∈ V par qs j, gB (cnt par qs j v) : ℕ) : ℝ) ≤
      ((4 * (N + q) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    have : (0 : ℝ) ≤ q := by positivity
    linarith
  exact_mod_cast this

end

end ChainMax

open MSTUB ChainMax in
theorem CGSol.S_MSTUB_chain_max.solution :
    ∃ C : ℕ, ∀ (N m q : ℕ) (par : ℕ → ℕ) (lab : ℕ → Fin m) (qs : Fin q → ℕ × ℕ),
      (∀ h : ℕ, ((Finset.univ.filter (fun i : Fin q => h < (qs i).2)).image
          (fun i : Fin q => par^[h] (qs i).1)).card * 2 ^ h ≤ N) →
      ∃ T : MSTUB.DTree m (Fin q → Option (Fin m)),
        ∀ w : Fin m → ℝ, Function.Injective w →
          T.cost w ≤ C * (N + q) ∧
          ∀ i : Fin q,
            (T.eval w i = none ↔ (qs i).2 = 0) ∧
            ∀ e, T.eval w i = some e →
              (∃ j < (qs i).2, lab (par^[j] (qs i).1) = e) ∧
              ∀ j < (qs i).2, w (lab (par^[j] (qs i).1)) ≤ w e := by
  refine ⟨4, ?_⟩
  intro N m q par lab qs hV
  refine ⟨bind (go par lab qs (Finset.univ.sup (fun i : Fin q => (qs i).2)) (fun _ => none))
    (fun S => .leaf (fun i => if (qs i).2 = 0 then none else S i)), ?_⟩
  intro w _
  have hInvK : Inv par lab qs w (Finset.univ.sup (fun i : Fin q => (qs i).2)) (fun _ => none) :=
    fun i hi => absurd hi (not_lt.mpr (Finset.le_sup (f := fun i : Fin q => (qs i).2)
      (Finset.mem_univ i)))
  obtain ⟨hInv0, hcost⟩ := go_spec par lab qs w _ _ hInvK
  refine ⟨?_, fun i => ?_⟩
  · rw [cost_bind]
    simp only [DTree.cost, add_zero]
    exact le_trans hcost (total_bound par qs hV _)
  · rw [eval_bind]
    simp only [DTree.eval]
    by_cases hk : (qs i).2 = 0
    · simp [hk]
    · rw [if_neg hk]
      obtain ⟨e, he, hmax⟩ := hInv0 i (by omega)
      rw [he]
      refine ⟨by simp [hk], fun e' he' => ?_⟩
      cases he'
      obtain ⟨j, -, hj, hje⟩ := hmax.1
      exact ⟨⟨j, hj, hje⟩, fun j hj => hmax.2 j (Nat.zero_le _) hj⟩
