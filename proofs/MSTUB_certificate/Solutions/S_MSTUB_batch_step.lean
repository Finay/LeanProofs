import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Definitions.Def_MSTUB_Rounds
import Definitions.Def_MSTUB_Cert
import Definitions.Def_MSTUB_OTreeMonad
import Theorems.Thm_MSTUB_select_admissible_rej
import Theorems.Thm_MSTUB_portal_cover
import Theorems.Thm_MSTUB_batch_guarantee
import Theorems.Thm_MSTUB_sum_log_le_sqrt
open Classical

namespace MSTUB.BatchAux

/-! ### Sequencing one tree per vertex -/

/-- Run `t v` for every vertex `v` of a list, collecting the outputs. -/
def seqF {m p : ℕ} {β : Type} (t : Fin p → MSTUB.DTree m β) (d : β) :
    List (Fin p) → MSTUB.DTree m (Fin p → β)
  | [] => .leaf (fun _ => d)
  | v :: vs => (t v).bind (fun r => (seqF t d vs).bind (fun f => .leaf (Function.update f v r)))

theorem seqF_eval {m p : ℕ} {β : Type} (t : Fin p → MSTUB.DTree m β) (d : β) (w : Fin m → ℝ) :
    ∀ (l : List (Fin p)) (u : Fin p), u ∈ l → (seqF t d l).eval w u = (t u).eval w := by
  intro l
  induction l with
  | nil => intro u hu; simp at hu
  | cons v vs ih =>
    intro u hu
    simp only [seqF, MSTUB.DTree.eval_bind, MSTUB.DTree.eval_leaf]
    by_cases huv : u = v
    · subst huv; simp
    · rw [Function.update_of_ne huv]
      exact ih u ((List.mem_cons.1 hu).resolve_left huv)

theorem seqF_cost {m p : ℕ} {β : Type} (t : Fin p → MSTUB.DTree m β) (d : β) (w : Fin m → ℝ) :
    ∀ (l : List (Fin p)), (seqF t d l).cost w = (l.map (fun v => (t v).cost w)).sum := by
  intro l
  induction l with
  | nil => simp [seqF, MSTUB.DTree.cost]
  | cons v vs ih =>
    simp only [seqF, MSTUB.DTree.cost_bind, MSTUB.DTree.cost_leaf, List.map_cons,
      List.sum_cons, ih]
    omega

/-! ### Level edges as root edges -/

variable {m : ℕ} (I : MSTUB.CertInst m)

noncomputable def inv (x : Fin m) : Option (Fin I.k) :=
  if h : ∃ e, I.lab e = x then some (Classical.choose h) else none

theorem inv_lab (e : Fin I.k) : inv I (I.lab e) = some e := by
  have h : ∃ e', I.lab e' = I.lab e := ⟨e, rfl⟩
  simp only [inv, dif_pos h]
  exact congrArg some (I.lab.injective (Classical.choose_spec h))

/-- The group (far endpoint at `v`) of a root edge. -/
noncomputable def grp (v : Fin I.p) (x : Fin m) : Fin I.p :=
  match inv I x with
  | some e => MSTUB.other I.ends v e
  | none => v

/-- The projection record of a root edge. -/
noncomputable def recd (x : Fin m) : List (Fin m) :=
  match inv I x with
  | some e => I.record e
  | none => []

theorem grp_lab (v : Fin I.p) (e : Fin I.k) : grp I v (I.lab e) = MSTUB.other I.ends v e := by
  simp [grp, inv_lab]

theorem recd_lab (e : Fin I.k) : recd I (I.lab e) = I.record e := by
  simp [recd, inv_lab]

/-- The batch edges at `v`. -/
noncomputable def inc (Bt : Finset (Fin I.k)) (v : Fin I.p) : Finset (Fin I.k) :=
  Bt.filter (fun e => (I.ends e).1 = v ∨ (I.ends e).2 = v)

/-- Pull a set of root edges back to level edges. -/
noncomputable def pb (X : Finset (Fin m)) : Finset (Fin I.k) := Finset.univ.filter (fun e => I.lab e ∈ X)

theorem mem_pb {X : Finset (Fin m)} {e : Fin I.k} : e ∈ pb I X ↔ I.lab e ∈ X := by simp [pb]

theorem pb_map {X : Finset (Fin m)} {A : Finset (Fin I.k)} (hX : X ⊆ A.map I.lab) :
    (pb I X).map I.lab = X := by
  ext x
  simp only [Finset.mem_map, mem_pb]
  constructor
  · rintro ⟨e, he, rfl⟩; exact he
  · intro hx
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.1 (hX hx)
    exact ⟨e, hx, rfl⟩

theorem pb_sub {X : Finset (Fin m)} {A : Finset (Fin I.k)} (hX : X ⊆ A.map I.lab) :
    pb I X ⊆ A := by
  intro e he
  obtain ⟨e', he', hee⟩ := Finset.mem_map.1 (hX ((mem_pb I).1 he))
  rw [I.lab.injective hee] at he'; exact he'

/-! ### Counting lemmas -/

theorem sum_inc_le (Bt : Finset (Fin I.k)) : ∑ v, ((inc I Bt v).card : ℝ) ≤ 2 * Bt.card := by
  have h : ∀ v, ((inc I Bt v).card : ℝ) =
      ∑ e ∈ Bt, if (I.ends e).1 = v ∨ (I.ends e).2 = v then (1 : ℝ) else 0 := by
    intro v; rw [inc, Finset.card_filter]; push_cast; rfl
  simp_rw [h]
  rw [Finset.sum_comm]
  calc ∑ e ∈ Bt, ∑ v, (if (I.ends e).1 = v ∨ (I.ends e).2 = v then (1 : ℝ) else 0)
      ≤ ∑ _e ∈ Bt, (2 : ℝ) := by
        apply Finset.sum_le_sum
        intro e _
        rw [Finset.sum_boole]
        have : (Finset.univ.filter (fun v => (I.ends e).1 = v ∨ (I.ends e).2 = v)) ⊆
            {(I.ends e).1, (I.ends e).2} := by
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hv with h | h
          · left; exact h.symm
          · right; exact h.symm
        have h2 := (Finset.card_le_card this).trans Finset.card_le_two
        exact_mod_cast h2
    _ = 2 * Bt.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem natlog_le (d : ℕ) : (Nat.log 2 d : ℝ) ≤ 2 * Real.log (d + 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hpow : (2 : ℝ) ^ (Nat.log 2 d) ≤ d := by
    exact_mod_cast Nat.pow_log_le_self 2 hd.ne'
  have hlog : (Nat.log 2 d : ℝ) * Real.log 2 ≤ Real.log (d + 1) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    linarith
  have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    norm_num at this ⊢; linarith
  have h0 : (0 : ℝ) ≤ Nat.log 2 d := Nat.cast_nonneg _
  nlinarith

/-- Each failed edge is charged at its at most two endpoints. -/
theorem sum_fail_le (fk : Fin I.p → Finset (Fin I.k)) (Bt : Finset (Fin I.k))
    (hfk : ∀ v, fk v ⊆ inc I Bt v) (f : Fin I.k → ℝ) (hf : ∀ e, 0 ≤ f e) :
    ∑ v, ∑ e ∈ fk v, f e ≤ 2 * ∑ e ∈ Finset.univ.biUnion fk, f e := by
  set U := Finset.univ.biUnion fk
  have h1 : ∀ v, ∑ e ∈ fk v, f e = ∑ e ∈ U, if e ∈ fk v then f e else 0 := by
    intro v
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2]
    intro e he; exact Finset.mem_biUnion.2 ⟨v, Finset.mem_univ v, he⟩
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsub : (Finset.univ.filter (fun v => e ∈ fk v)) ⊆ {(I.ends e).1, (I.ends e).2} := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have := hfk v hv
    simp only [inc, Finset.mem_filter] at this
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases this.2 with h | h
    · left; exact h.symm
    · right; exact h.symm
  have hc : ((Finset.univ.filter (fun v => e ∈ fk v)).card : ℝ) ≤ 2 := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_le_two
  nlinarith [hf e]

end MSTUB.BatchAux

open MSTUB.BatchAux in
theorem CGSol.S_MSTUB_batch_step.solution : ∃ C : ℝ, ∀ (m : ℕ) (I : MSTUB.CertInst m) (L r : ℕ), 0 < r →
    (∀ e, (I.record e).length ≤ L) →
    ∀ (σ : Fin I.p → Option (Fin I.k)) (Bt : Finset (Fin I.k)),
    ∃ T : MSTUB.DTree m
        (Finset (Fin I.k) × Finset (Fin I.p) × (Fin I.p → Option (Fin I.k)) × Finset (Fin I.k)),
      ∀ w : Fin m → ℝ, Function.Injective w →
        let D := (T.eval w).1
        let P' := (T.eval w).2.1
        let σ' := (T.eval w).2.2.1
        let fail := (T.eval w).2.2.2
        let wk : Fin I.k → ℝ := w ∘ I.lab
        D ⊆ Bt ∧ (∀ e ∈ D, I.Adm w e) ∧ D.card ≤ r ^ 2 * I.p ∧ P'.card * r ≤ 2 * I.p ∧
        fail ⊆ Bt ∧ (∀ e ∈ fail, ¬ I.Adm w e) ∧
        (∀ v s, σ' v = some s → σ v = some s ∨
          (s ∈ D ∧ ((I.ends s).1 = v ∨ (I.ends s).2 = v) ∧ MSTUB.other I.ends v s ∈ P')) ∧
        (∀ v s, σ v = some s → ∃ s', σ' v = some s' ∧ wk s' ≤ wk s) ∧
        (∀ Fnew : Finset (Fin I.k),
          (∀ (x : ℝ) u v, MSTUB.Conn I.ends (D.filter (fun f => wk f ≤ x)) u v →
            MSTUB.Conn I.ends (Fnew.filter (fun f => wk f ≤ x)) u v) →
          ∀ e ∈ Bt, e ∉ fail →
            MSTUB.Supported I.ends wk Fnew e ∨
            ∃ su sv, σ' (I.ends e).1 = some su ∧ σ' (I.ends e).2 = some sv ∧
              wk su ≤ wk e ∧ wk sv ≤ wk e) ∧
        (T.cost w : ℝ) ≤ C * (Bt.card + I.p) + C * L * r ^ 2 * (I.p + Real.sqrt (Bt.card * I.p))
          + 2 * ∑ e ∈ fail, (I.firstBad w e : ℝ) := by
  obtain ⟨C₀, hC₀⟩ := MSTUB.select_admissible_rej
  refine ⟨4 * C₀ + 1, fun m I L r hr hL σ Bt => ?_⟩
  -- the selection tree at each vertex, on root edges
  have hlen : ∀ v, ∀ x ∈ (inc I Bt v).map I.lab, (recd I x).length ≤ L := by
    intro v x hx
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.1 hx
    rw [recd_lab]; exact hL e
  have hex := fun v => hC₀ m I.p ((inc I Bt v).map I.lab) (grp I v) (recd I) L (r ^ 2) (hlen v)
  choose Tsel hTsel using hex
  -- data computed from the selections `res`
  let selk : (Fin I.p → Finset (Fin m) × Finset (Fin m)) → Fin I.p → Finset (Fin I.k) :=
    fun res v => pb I (res v).1
  let failk : (Fin I.p → Finset (Fin m) × Finset (Fin m)) → Fin I.p → Finset (Fin I.k) :=
    fun res v => pb I (res v).2
  let Sv : (Fin I.p → Finset (Fin m) × Finset (Fin m)) → Fin I.p → Finset (Fin I.p) :=
    fun res v => (selk res v).image (MSTUB.other I.ends v)
  let Iset : (Fin I.p → Finset (Fin m) × Finset (Fin m)) → Finset (Fin I.p) :=
    fun res => Finset.univ.filter (fun v => (Sv res v).card = r ^ 2)
  have hcov : ∀ res, ∃ P : Finset (Fin I.p), P.card * r ≤ 2 * I.p ∧
      ∀ v ∈ Iset res, (Sv res v ∩ P).Nonempty := fun res =>
    MSTUB.portal_cover I.p r hr (Iset res) (Sv res) (fun v hv => (Finset.mem_filter.1 hv).2)
  choose Pset hPset using hcov
  let cand : (Fin I.p → Finset (Fin m) × Finset (Fin m)) → Fin I.p → Option (Fin I.k) :=
    fun res v => if h : ∃ s ∈ selk res v, MSTUB.other I.ends v s ∈ Pset res
      then some (Classical.choose h) else none
  have cand_spec : ∀ res v c, cand res v = some c →
      c ∈ selk res v ∧ MSTUB.other I.ends v c ∈ Pset res := by
    intro res v c hc
    simp only [cand] at hc
    split_ifs at hc with h
    · cases hc; exact Classical.choose_spec h
  -- the spoke update at `v`: keep the lighter of the old spoke and the candidate
  let spv : (Fin I.p → Finset (Fin m) × Finset (Fin m)) → Fin I.p → MSTUB.DTree m (Option (Fin I.k)) :=
    fun res v => match σ v, cand res v with
      | some s0, some c => .cmp (I.lab c) (I.lab s0) (.leaf (some c)) (.leaf (some s0))
      | none, some c => .leaf (some c)
      | s, none => .leaf s
  have spv_spec : ∀ res v (w : Fin m → ℝ),
      (spv res v).cost w ≤ 1 ∧
      (∀ s, (spv res v).eval w = some s → σ v = some s ∨ cand res v = some s) ∧
      (∀ s0, σ v = some s0 → ∃ s', (spv res v).eval w = some s' ∧ w (I.lab s') ≤ w (I.lab s0)) ∧
      (∀ c, cand res v = some c →
        ∃ s', (spv res v).eval w = some s' ∧ w (I.lab s') ≤ w (I.lab c)) := by
    intro res v w
    rcases h1 : σ v with _ | s0 <;> rcases h2 : cand res v with _ | c
    · simp [spv, h1, h2, MSTUB.DTree.eval, MSTUB.DTree.cost]
    · simp [spv, h1, h2, MSTUB.DTree.eval, MSTUB.DTree.cost]
    · simp [spv, h1, h2, MSTUB.DTree.eval, MSTUB.DTree.cost]
    · simp only [spv, h1, h2, MSTUB.DTree.eval, MSTUB.DTree.cost]
      by_cases hlt : w (I.lab c) < w (I.lab s0)
      · simp only [if_pos hlt, MSTUB.DTree.eval, MSTUB.DTree.cost]
        refine ⟨le_refl _, ?_, ?_, ?_⟩
        · intro s hs; cases hs; right; rfl
        · intro s1 hs1; cases hs1; exact ⟨c, rfl, hlt.le⟩
        · intro c1 hc1; cases hc1; exact ⟨c, rfl, le_rfl⟩
      · simp only [if_neg hlt, MSTUB.DTree.eval, MSTUB.DTree.cost]
        refine ⟨le_refl _, ?_, ?_, ?_⟩
        · intro s hs; cases hs; left; rfl
        · intro s1 hs1; cases hs1; exact ⟨s0, rfl, le_rfl⟩
        · intro c1 hc1; cases hc1; exact ⟨s0, rfl, not_lt.1 hlt⟩
  let T := (seqF Tsel (∅, ∅) (List.finRange I.p)).bind (fun res =>
    (seqF (spv res) none (List.finRange I.p)).bind (fun σ' =>
      .leaf (Finset.univ.biUnion (selk res), Pset res, σ', Finset.univ.biUnion (failk res))))
  refine ⟨T, fun w hw => ?_⟩
  -- evaluate
  set R := (seqF Tsel (∅, ∅) (List.finRange I.p)).eval w with hR
  have hRv : ∀ v, R v = (Tsel v).eval w := fun v =>
    seqF_eval Tsel (∅, ∅) w _ v (List.mem_finRange v)
  set Sg := (seqF (spv R) none (List.finRange I.p)).eval w with hSg
  have hSgv : ∀ v, Sg v = (spv R v).eval w := fun v =>
    seqF_eval (spv R) none w _ v (List.mem_finRange v)
  have hTe : T.eval w = (Finset.univ.biUnion (selk R), Pset R, Sg, Finset.univ.biUnion (failk R)) := by
    simp only [T, MSTUB.DTree.eval_bind, MSTUB.DTree.eval_leaf]; rfl
  have hTc : T.cost w = (seqF Tsel (∅, ∅) (List.finRange I.p)).cost w +
      (seqF (spv R) none (List.finRange I.p)).cost w := by
    simp only [T, MSTUB.DTree.cost_bind, MSTUB.DTree.cost_leaf, MSTUB.DTree.eval_bind]; rfl
  -- the selection guarantees at each vertex
  have hS := fun v => hTsel v w hw
  simp only at hS
  rw [hTe]
  dsimp only
  have selsub : ∀ v, (R v).1 ⊆ (inc I Bt v).map I.lab := fun v => by rw [hRv]; exact (hS v).1
  have failsub : ∀ v, (R v).2 ⊆ (inc I Bt v).map I.lab := fun v => by
    rw [hRv]; exact (hS v).2.2.2.2.1
  have selk_inc : ∀ v, selk R v ⊆ inc I Bt v := fun v => pb_sub I (selsub v)
  have failk_inc : ∀ v, failk R v ⊆ inc I Bt v := fun v => pb_sub I (failsub v)
  have inc_sub : ∀ v, inc I Bt v ⊆ Bt := fun v => Finset.filter_subset _ _
  have selk_card : ∀ v, (selk R v).card = ((R v).1).card := fun v => by
    rw [← pb_map I (selsub v), Finset.card_map]
  have adm_iff : ∀ e : Fin I.k, (∀ s ∈ recd I (I.lab e), w s ≤ w (I.lab e)) ↔ I.Adm w e := by
    intro e; rw [recd_lab]; rfl
  refine ⟨?_, ?_, ?_, (hPset R).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- D ⊆ Bt
    intro e he
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.1 he
    exact inc_sub v (selk_inc v hv)
  · -- declared edges are admissible
    intro e he
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.1 he
    have h := (hS v).2.1 (I.lab e) (by rw [← hRv]; exact (mem_pb I).1 hv)
    exact (adm_iff e).1 h
  · -- |D| ≤ r² p
    calc (Finset.univ.biUnion (selk R)).card ≤ ∑ v, (selk R v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v : Fin I.p, r ^ 2 := Finset.sum_le_sum (fun v _ => by
          rw [selk_card, hRv]; exact (hS v).2.2.2.1)
      _ = r ^ 2 * I.p := by simp [mul_comm]
  · -- fail ⊆ Bt
    intro e he
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.1 he
    exact inc_sub v (failk_inc v hv)
  · -- failed edges are inadmissible
    intro e he
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.1 he
    have h := (hS v).2.2.2.2.2.1 (I.lab e) (by rw [← hRv]; exact (mem_pb I).1 hv)
    rwa [adm_iff e] at h
  · -- new spokes
    intro v s hs
    rw [hSgv] at hs
    rcases (spv_spec R v w).2.1 s hs with h | h
    · left; exact h
    · right
      obtain ⟨hsel, hP⟩ := cand_spec R v s h
      refine ⟨Finset.mem_biUnion.2 ⟨v, Finset.mem_univ v, hsel⟩, ?_, hP⟩
      have := selk_inc v hsel
      simp only [inc, Finset.mem_filter] at this
      exact this.2
  · -- spokes persist and get lighter
    intro v s hs
    obtain ⟨s', h1, h2⟩ := (spv_spec R v w).2.2.1 s hs
    exact ⟨s', by rw [hSgv]; exact h1, h2⟩
  · -- Lemma 3.2
    intro Fnew hF e he hef
    refine MSTUB.batch_guarantee I.ends (w ∘ I.lab) Bt (r ^ 2) (selk R) (failk R) ?_ ?_ Fnew hF
      Sg ?_ e he ?_
    · intro v s hs
      have := selk_inc v hs
      simp only [inc, Finset.mem_filter] at this
      exact this.2
    · intro v e he hinc hnf
      have hx : I.lab e ∈ (inc I Bt v).map I.lab :=
        Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨he, hinc⟩)
      have hnf' : I.lab e ∉ (R v).2 := fun h => hnf ((mem_pb I).2 h)
      have h3 := (hS v).2.2.2.2.2.2.1 (I.lab e) hx (by rw [← hRv]; exact hnf')
      rw [← hRv] at h3
      rcases h3 with ⟨s, hs, hg, hws⟩ | ⟨hcard, hall⟩
      · left
        obtain ⟨s', _, rfl⟩ := Finset.mem_map.1 (selsub v hs)
        refine ⟨s', (mem_pb I).2 hs, ?_, hws⟩
        rw [grp_lab, grp_lab] at hg; exact hg
      · right
        refine ⟨by rw [selk_card]; exact hcard, fun s hs => hall _ ((mem_pb I).1 hs)⟩
    · intro v hfull
      -- a full vertex has a candidate spoke
      have hinj : Set.InjOn (MSTUB.other I.ends v) ↑(selk R v) := by
        intro a ha b hb hab
        have h := (hS v).2.2.1
        rw [← hRv] at h
        have := h ((mem_pb I).1 ha) ((mem_pb I).1 hb) (by rw [grp_lab, grp_lab]; exact hab)
        exact I.lab.injective this
      have hSv : (Sv R v).card = r ^ 2 := by
        simp only [Sv]; rw [Finset.card_image_of_injOn hinj]; exact hfull
      have hI : v ∈ Iset R := Finset.mem_filter.2 ⟨Finset.mem_univ v, hSv⟩
      obtain ⟨x, hx⟩ := (hPset R).2 v hI
      obtain ⟨hxS, hxP⟩ := Finset.mem_inter.1 hx
      obtain ⟨c0, hc0, rfl⟩ := Finset.mem_image.1 hxS
      have hcand : ∃ c, cand R v = some c := by
        simp only [cand]
        rw [dif_pos ⟨c0, hc0, hxP⟩]
        exact ⟨_, rfl⟩
      obtain ⟨c, hc⟩ := hcand
      obtain ⟨s', h1, h2⟩ := (spv_spec R v w).2.2.2 c hc
      exact ⟨s', c, by rw [hSgv]; exact h1, (cand_spec R v c hc).1, h2⟩
    · intro v hv
      exact hef (Finset.mem_biUnion.2 ⟨v, Finset.mem_univ v, hv⟩)
  · -- cost
    rw [hTc, seqF_cost, seqF_cost, ← Fin.sum_univ_def, ← Fin.sum_univ_def]
    push_cast
    have hsp : ∑ v, ((spv R v).cost w : ℝ) ≤ I.p := by
      calc ∑ v, ((spv R v).cost w : ℝ) ≤ ∑ _v : Fin I.p, (1 : ℝ) :=
            Finset.sum_le_sum (fun v _ => by exact_mod_cast (spv_spec R v w).1)
        _ = I.p := by simp
    -- per-vertex selection cost
    have hfb : ∀ v, (∑ x ∈ (R v).2, ((recd I x).findIdx (fun s => decide (w x < w s)) + 1) : ℕ) =
        ∑ e ∈ failk R v, I.firstBad w e := by
      intro v
      rw [← pb_map I (failsub v), Finset.sum_map]
      apply Finset.sum_congr rfl
      intro e _
      simp only [MSTUB.CertInst.firstBad, recd_lab]
    have hsel_cost : ∀ v, ((Tsel v).cost w : ℝ) ≤ C₀ * (inc I Bt v).card +
        L * C₀ * r ^ 2 * (Nat.log 2 (inc I Bt v).card + 1) +
        ∑ e ∈ failk R v, (I.firstBad w e : ℝ) := by
      intro v
      have h := (hS v).2.2.2.2.2.2.2
      rw [← hRv, hfb v, Finset.card_map] at h
      exact_mod_cast h
    have hsum1 := sum_inc_le I Bt
    have hsum2 : ∑ v, (Nat.log 2 (inc I Bt v).card : ℝ) ≤ 4 * Real.sqrt (Bt.card * I.p) := by
      calc ∑ v, (Nat.log 2 (inc I Bt v).card : ℝ)
          ≤ ∑ v, 2 * Real.log ((inc I Bt v).card + 1) :=
            Finset.sum_le_sum (fun v _ => natlog_le _)
        _ = 2 * ∑ v, Real.log ((inc I Bt v).card + 1) := by rw [Finset.mul_sum]
        _ ≤ 2 * Real.sqrt (I.p * ∑ v, ((inc I Bt v).card : ℝ)) := by
            have := MSTUB.sum_log_le_sqrt I.p (fun v => (inc I Bt v).card)
            linarith
        _ ≤ 2 * Real.sqrt (I.p * (2 * Bt.card)) := by
            gcongr
        _ = 2 * (Real.sqrt 2 * Real.sqrt (Bt.card * I.p)) := by
            rw [← Real.sqrt_mul (by norm_num)]; congr 2; ring
        _ ≤ 4 * Real.sqrt (Bt.card * I.p) := by
            have h2 : Real.sqrt 2 ≤ 2 := by
              rw [Real.sqrt_le_left (by norm_num)]; norm_num
            have := Real.sqrt_nonneg ((Bt.card : ℝ) * I.p)
            nlinarith
    have hsum3 := sum_fail_le I (failk R) Bt failk_inc (fun e => (I.firstBad w e : ℝ))
      (fun e => Nat.cast_nonneg _)
    have hC0 : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg _
    have hLr : (0 : ℝ) ≤ L * C₀ * r ^ 2 := by positivity
    have hsq := Real.sqrt_nonneg ((Bt.card : ℝ) * I.p)
    have hbig : ∑ v, ((Tsel v).cost w : ℝ) ≤ C₀ * (2 * Bt.card) +
        L * C₀ * r ^ 2 * (4 * Real.sqrt (Bt.card * I.p) + I.p) +
        2 * ∑ e ∈ Finset.univ.biUnion (failk R), (I.firstBad w e : ℝ) := by
      calc ∑ v, ((Tsel v).cost w : ℝ)
          ≤ ∑ v, (C₀ * (inc I Bt v).card + L * C₀ * r ^ 2 * (Nat.log 2 (inc I Bt v).card + 1) +
              ∑ e ∈ failk R v, (I.firstBad w e : ℝ)) := Finset.sum_le_sum (fun v _ => hsel_cost v)
        _ = C₀ * ∑ v, ((inc I Bt v).card : ℝ) +
              L * C₀ * r ^ 2 * (∑ v, (Nat.log 2 (inc I Bt v).card : ℝ) + I.p) +
              ∑ v, ∑ e ∈ failk R v, (I.firstBad w e : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              Finset.sum_add_distrib]
            simp
        _ ≤ _ := by
            gcongr
    have hp : (0 : ℝ) ≤ I.p := Nat.cast_nonneg _
    have hB : (0 : ℝ) ≤ Bt.card := Nat.cast_nonneg _
    have hX : (0 : ℝ) ≤ L * r ^ 2 := by positivity
    have k1 : 0 ≤ (L * r ^ 2 : ℝ) * C₀ * I.p := by positivity
    have k2 : 0 ≤ (L * r ^ 2 : ℝ) * I.p := by positivity
    have k3 : 0 ≤ (L * r ^ 2 : ℝ) * Real.sqrt (Bt.card * I.p) := by positivity
    have k4 : 0 ≤ (C₀ : ℝ) * Bt.card := by positivity
    have k5 : 0 ≤ (C₀ : ℝ) * I.p := by positivity
    have key : C₀ * (2 * (Bt.card : ℝ)) + L * C₀ * r ^ 2 * (4 * Real.sqrt (Bt.card * I.p) + I.p)
        + I.p ≤ (4 * C₀ + 1) * (Bt.card + I.p) +
          (4 * C₀ + 1) * L * r ^ 2 * (I.p + Real.sqrt (Bt.card * I.p)) := by
      nlinarith
    linarith
