import Definitions.Def_MSTUB_Defs
import Mathlib.Algebra.BigOperators.Fin
import Theorems.Thm_MSTUB_chain_max
import Theorems.Thm_MSTUB_boruvka_hierarchy_pos

-- cg assemble: switch off what this file did not see when verified
attribute [-instance] MSTUB.instMonadDTree MSTUB.instMonadOTree
attribute [-simp] MSTUB.DTree.cost_less MSTUB.OTree.cmps_leaf MSTUB.OTree.oracleEdges_bind MSTUB.OTree.cmps_bind MSTUB.OTree.oracleEdges_callMSF MSTUB.OTree.oracleEdges_leaf MSTUB.DTree.cost_leaf MSTUB.OTree.oracleEdges_less MSTUB.OTree.cmps_ofDTree MSTUB.OTree.bind_eq MSTUB.DTree.bind_eq MSTUB.DTree.pure_eq MSTUB.OTree.eval_leaf MSTUB.DTree.eval_leaf MSTUB.DTree.eval_less MSTUB.OTree.pure_eq MSTUB.OTree.eval_bind MSTUB.OTree.eval_less MSTUB.OTree.oracleEdges_ofDTree MSTUB.DTree.cost_bind MSTUB.OTree.cmps_less MSTUB.OTree.cmps_callMSF MSTUB.OTree.eval_callMSF MSTUB.DTree.eval_bind MSTUB.OTree.eval_ofDTree

namespace KomlosRed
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
    · simp only [seqAll, cost_bind, eval_bind, DTree.cost, DTree.eval]
      rw [Fin.sum_univ_succ, ih2]
      omega

noncomputable def comb {m : ℕ} : Option (Fin m) → Option (Fin m) → DTree m (Option (Fin m))
  | some x, some y => .cmp x y (.leaf (some y)) (.leaf (some x))
  | some x, none => .leaf (some x)
  | none, some y => .leaf (some y)
  | none, none => .leaf none

theorem comb_cost {m : ℕ} (w : Fin m → ℝ) (a b : Option (Fin m)) : (comb a b).cost w ≤ 1 := by
  rcases a with _ | x <;> rcases b with _ | y <;> simp [comb, DTree.cost]

theorem comb_some {m : ℕ} (w : Fin m → ℝ) (x y : Fin m) :
    (comb (some x) (some y)).eval w = some (if w x < w y then y else x) := by
  simp only [comb, DTree.eval]; split_ifs <;> rfl

end KomlosRed

open MSTUB KomlosRed in
theorem CGSol.S_MSTUB_komlos.solution :
    ∃ C : ℕ, ∀ (n m q : ℕ) (ends : Fin m → Fin n × Fin n) (F : Finset (Fin m)),
      MSTUB.IsForest ends F → ∀ qs : Fin q → Fin n × Fin n,
      ∃ T : MSTUB.DTree m (Fin q → Option (Fin m)),
        ∀ w : Fin m → ℝ, Function.Injective w →
          T.cost w ≤ C * (n + q) ∧
          ∀ i : Fin q,
            (T.eval w i = none ↔ ∀ e, ¬ MSTUB.OnPath ends F (qs i).1 (qs i).2 e) ∧
            ∀ e, T.eval w i = some e →
              MSTUB.OnPath ends F (qs i).1 (qs i).2 e ∧
              ∀ f, MSTUB.OnPath ends F (qs i).1 (qs i).2 f → w f ≤ w e := by
  classical
  obtain ⟨C1, h1⟩ := MSTUB.chain_max
  obtain ⟨C2, h2⟩ := MSTUB.boruvka_hierarchy_pos
  refine ⟨C2 + 2 * C1 + 1, ?_⟩
  intro n m q ends F hF qs
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- no edges: every path is empty and every answer is `none`
    refine ⟨.leaf (fun _ => none), fun w _ => ⟨by simp [DTree.cost], fun i => ⟨?_, ?_⟩⟩⟩
    · exact ⟨fun _ e => e.elim0, fun _ => rfl⟩
    · intro e; exact e.elim0
  obtain ⟨T2, hT2⟩ := h2 n m ends F hm hF
  -- meet level of the query endpoints in the hierarchy `out`
  let kq : ((ℕ → ℕ) × (ℕ → Fin m)) → Fin q → ℕ := fun out i =>
    if h : ∃ k, out.1^[k] ((qs i).1 : ℕ) = out.1^[k] ((qs i).2 : ℕ) then Nat.find h else 0
  let qsU : ((ℕ → ℕ) × (ℕ → Fin m)) → Fin q → ℕ × ℕ := fun out i => (((qs i).1 : ℕ), kq out i)
  let qsV : ((ℕ → ℕ) × (ℕ → Fin m)) → Fin q → ℕ × ℕ := fun out i => (((qs i).2 : ℕ), kq out i)
  let D : ((ℕ → ℕ) × (ℕ → Fin m)) → (Fin q → ℕ × ℕ) → DTree m (Fin q → Option (Fin m)) :=
    fun out qq =>
      if hH : (∀ h : ℕ, ((Finset.univ.filter (fun i : Fin q => h < (qq i).2)).image
          (fun i : Fin q => out.1^[h] (qq i).1)).card * 2 ^ h ≤ n) then
        Classical.choose (h1 n m q out.1 out.2 qq hH)
      else .leaf (fun _ => none)
  refine ⟨bind T2 (fun out => bind (D out (qsU out)) (fun aU => bind (D out (qsV out))
    (fun aV => seqAll q (fun i => comb (aU i) (aV i))))), ?_⟩
  intro w hw
  obtain ⟨hcost2, hsize, hpath⟩ := hT2 w hw
  set out := T2.eval w with hout
  -- properties of the meet level
  have kq_spec : ∀ i, (∃ k, out.1^[k] ((qs i).1 : ℕ) = out.1^[k] ((qs i).2 : ℕ)) →
      out.1^[kq out i] ((qs i).1 : ℕ) = out.1^[kq out i] ((qs i).2 : ℕ) ∧
      ∀ j < kq out i, out.1^[j] ((qs i).1 : ℕ) ≠ out.1^[j] ((qs i).2 : ℕ) := by
    intro i hex
    simp only [kq, dif_pos hex]
    exact ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have kq_none : ∀ i, ¬ (∃ k, out.1^[k] ((qs i).1 : ℕ) = out.1^[k] ((qs i).2 : ℕ)) → kq out i = 0 := by
    intro i hex; simp only [kq, dif_neg hex]
  have kq_act : ∀ i h, h < kq out i →
      (∃ k, out.1^[k] ((qs i).1 : ℕ) = out.1^[k] ((qs i).2 : ℕ)) ∧
      out.1^[h] ((qs i).1 : ℕ) ≠ out.1^[h] ((qs i).2 : ℕ) := by
    intro i h hh
    by_cases hex : ∃ k, out.1^[k] ((qs i).1 : ℕ) = out.1^[k] ((qs i).2 : ℕ)
    · exact ⟨hex, (kq_spec i hex).2 h hh⟩
    · rw [kq_none i hex] at hh; omega
  -- the size hypothesis for both query families
  have hHU : ∀ h : ℕ, ((Finset.univ.filter (fun i : Fin q => h < (qsU out i).2)).image
      (fun i : Fin q => out.1^[h] (qsU out i).1)).card * 2 ^ h ≤ n := by
    intro h
    refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)) (hsize h)
    intro x hx
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨hex, hne⟩ := kq_act i h hi
    exact ⟨(qs i).1, ⟨(qs i).2, hne, hex⟩, rfl⟩
  have hHV : ∀ h : ℕ, ((Finset.univ.filter (fun i : Fin q => h < (qsV out i).2)).image
      (fun i : Fin q => out.1^[h] (qsV out i).1)).card * 2 ^ h ≤ n := by
    intro h
    refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)) (hsize h)
    intro x hx
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨⟨k, hk⟩, hne⟩ := kq_act i h hi
    exact ⟨(qs i).2, ⟨(qs i).1, Ne.symm hne, k, hk.symm⟩, rfl⟩
  have hDU : D out (qsU out) = Classical.choose (h1 n m q out.1 out.2 (qsU out) hHU) := by
    simp only [D, dif_pos hHU]
  have hDV : D out (qsV out) = Classical.choose (h1 n m q out.1 out.2 (qsV out) hHV) := by
    simp only [D, dif_pos hHV]
  obtain ⟨hcU, hU⟩ := Classical.choose_spec (h1 n m q out.1 out.2 (qsU out) hHU) w hw
  obtain ⟨hcV, hV⟩ := Classical.choose_spec (h1 n m q out.1 out.2 (qsV out) hHV) w hw
  rw [← hDU] at hcU hU
  rw [← hDV] at hcV hV
  set aU := (D out (qsU out)).eval w with haU
  set aV := (D out (qsV out)).eval w with haV
  obtain ⟨hsq1, hsq2⟩ := seqAll_spec w q (fun i => comb (aU i) (aV i))
  refine ⟨?_, ?_⟩
  · -- cost
    rw [cost_bind, cost_bind, cost_bind, hsq2, ← hout]
    have hs : ∑ i : Fin q, (comb (aU i) (aV i)).cost w ≤ q := by
      calc ∑ i : Fin q, (comb (aU i) (aV i)).cost w ≤ ∑ _i : Fin q, 1 :=
            Finset.sum_le_sum (fun i _ => comb_cost w _ _)
        _ = q := by simp
    have e1 : C2 * n ≤ C2 * (n + q) := Nat.mul_le_mul_left _ (by omega)
    have e2 : q ≤ 1 * (n + q) := by omega
    nlinarith [hcU, hcV, hs, e1, e2, hcost2]
  · intro i
    rw [eval_bind, eval_bind, eval_bind, ← hout, ← haU, ← haV, hsq1]
    obtain ⟨hUn, hUs⟩ := hU i
    obtain ⟨hVn, hVs⟩ := hV i
    have hpi := hpath (qs i).1 (qs i).2
    by_cases hex : ∃ k, out.1^[k] ((qs i).1 : ℕ) = out.1^[k] ((qs i).2 : ℕ)
    · obtain ⟨hk, hmin⟩ := kq_spec i hex
      have hiff := hpi.2 (kq out i) hk hmin
      by_cases hk0 : kq out i = 0
      · have ha : aU i = none := hUn.mpr hk0
        have hb : aV i = none := hVn.mpr hk0
        rw [ha, hb]
        have huv : (qs i).1 = (qs i).2 := by
          rw [hk0] at hk; exact Fin.ext hk
        simp only [comb, DTree.eval, true_iff, reduceCtorEq, false_implies, implies_true, and_true]
        intro e he
        apply he.2.2
        rw [huv]; exact Relation.ReflTransGen.refl
      · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (fun h => hk0 (hUn.mp h))
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (fun h => hk0 (hVn.mp h))
        obtain ⟨⟨jx, hjx, hxe⟩, hxm⟩ := hUs x hx
        obtain ⟨⟨jy, hjy, hye⟩, hym⟩ := hVs y hy
        rw [hx, hy, comb_some]
        set c := if w x < w y then y else x with hc
        have hxc : w x ≤ w c := by
          simp only [hc]; split_ifs with h
          · exact le_of_lt h
          · exact le_rfl
        have hyc : w y ≤ w c := by
          simp only [hc]; split_ifs with h
          · exact le_rfl
          · exact not_lt.mp h
        have hcmem : (∃ j < kq out i, c = out.2 (out.1^[j] ((qs i).1 : ℕ)) ∨
            c = out.2 (out.1^[j] ((qs i).2 : ℕ))) := by
          simp only [hc]; split_ifs
          · exact ⟨jy, hjy, Or.inr hye.symm⟩
          · exact ⟨jx, hjx, Or.inl hxe.symm⟩
        have hcbound : ∀ j < kq out i, w (out.2 (out.1^[j] ((qs i).1 : ℕ))) ≤ w c ∧
            w (out.2 (out.1^[j] ((qs i).2 : ℕ))) ≤ w c :=
          fun j hj => ⟨le_trans (hxm j hj) hxc, le_trans (hym j hj) hyc⟩
        have hcp := (hiff c).mpr ⟨hcmem, hcbound⟩
        refine ⟨?_, ?_⟩
        · simp only [reduceCtorEq, false_iff, not_forall, not_not]
          exact ⟨c, hcp.1⟩
        · intro e he
          simp only [Option.some.injEq] at he
          rw [← he]; exact hcp
    · have hk0 := kq_none i hex
      have ha : aU i = none := hUn.mpr hk0
      have hb : aV i = none := hVn.mpr hk0
      rw [ha, hb]
      have hno := hpi.1 (fun k hk => hex ⟨k, hk⟩)
      simp only [comb, DTree.eval, true_iff, reduceCtorEq, false_implies, implies_true, and_true]
      exact hno
