import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Definitions.Def_MSTUB_Rounds
import Definitions.Def_MSTUB_Cert
import Theorems.Thm_MSTUB_log_choose_le
import Theorems.Thm_MSTUB_sum_log_le_sqrt
open Classical

namespace MSTUB.RoundAux

variable {n m : ℕ}

theorem conn_mono (ends : Fin m → Fin n × Fin n) {A B : Finset (Fin m)} (hAB : A ⊆ B) {u v : Fin n}
    (h : MSTUB.Conn ends A u v) : MSTUB.Conn ends B u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih =>
    obtain ⟨e, he, h⟩ := hxy
    exact ih.tail ⟨e, hAB he, h⟩

theorem conn_symm (ends : Fin m → Fin n × Fin n) {S : Finset (Fin m)} {u v : Fin n}
    (h : MSTUB.Conn ends S u v) : MSTUB.Conn ends S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih =>
    obtain ⟨e, he, h1 | h1⟩ := hxy
    · exact Relation.ReflTransGen.head ⟨e, he, Or.inr h1⟩ ih
    · exact Relation.ReflTransGen.head ⟨e, he, Or.inl h1⟩ ih

theorem conn_edge (ends : Fin m → Fin n × Fin n) {S : Finset (Fin m)} {e : Fin m} (he : e ∈ S) :
    MSTUB.Conn ends S (ends e).1 (ends e).2 :=
  Relation.ReflTransGen.single ⟨e, he, Or.inl rfl⟩

/-- Vertices that are the least element of their `S`-component (agent-1's `forest_card`). -/
noncomputable def minSet (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => ∀ u, MSTUB.Conn ends S v u → v ≤ u)

theorem forest_card_add (ends : Fin m → Fin n × Fin n) (F : Finset (Fin m)) :
    MSTUB.IsForest ends F → F.card + (minSet ends F).card ≤ n := by
  induction F using Finset.induction_on with
  | empty =>
    intro _
    simpa using (Finset.card_le_univ (minSet ends (∅ : Finset (Fin m)))).trans (by simp)
  | insert e F0 heF0 ih =>
    intro hF
    have hF0 : MSTUB.IsForest ends F0 := fun h hh =>
      ⟨(hF h (Finset.mem_insert_of_mem hh)).1, fun hc => (hF h (Finset.mem_insert_of_mem hh)).2
        (conn_mono ends (Finset.erase_subset_erase h (Finset.subset_insert e F0)) hc)⟩
    have hsep : ¬ MSTUB.Conn ends F0 (ends e).1 (ends e).2 := by
      have := (hF e (Finset.mem_insert_self e F0)).2
      rwa [Finset.erase_insert heF0] at this
    have hsub : minSet ends (insert e F0) ⊆ minSet ends F0 := by
      intro v hv
      simp only [minSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact fun u hu => hv u (conn_mono ends (Finset.subset_insert e F0) hu)
    have hmin : ∀ x : Fin n, ∃ a, MSTUB.Conn ends F0 x a ∧ a ∈ minSet ends F0 := by
      intro x
      have hne : (Finset.univ.filter (fun y => MSTUB.Conn ends F0 x y)).Nonempty :=
        ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
      refine ⟨_, (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2, ?_⟩
      simp only [minSet, Finset.mem_filter, Finset.mem_univ, true_and]
      intro u hu
      apply Finset.min'_le
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2.trans hu
    obtain ⟨a, ha, haM⟩ := hmin (ends e).1
    obtain ⟨b, hb, hbM⟩ := hmin (ends e).2
    have hab : a ≠ b := by
      rintro rfl
      exact hsep (ha.trans (conn_symm ends hb))
    have hconn : MSTUB.Conn ends (insert e F0) a b := by
      have hs : F0 ⊆ insert e F0 := Finset.subset_insert e F0
      exact ((conn_symm ends (conn_mono ends hs ha)).trans
        (conn_edge ends (Finset.mem_insert_self e F0))).trans (conn_mono ends hs hb)
    have hss : minSet ends (insert e F0) ⊂ minSet ends F0 := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq => ?_⟩
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · rw [← heq] at hbM
        simp only [minSet, Finset.mem_filter, Finset.mem_univ, true_and] at hbM
        exact absurd (hbM a (conn_symm ends hconn)) (not_le.2 hlt)
      · rw [← heq] at haM
        simp only [minSet, Finset.mem_filter, Finset.mem_univ, true_and] at haM
        exact absurd (haM b hconn) (not_le.2 hlt)
    have h1 := Finset.card_lt_card hss
    have h2 := ih hF0
    rw [Finset.card_insert_of_notMem heF0]
    omega

theorem forest_card (ends : Fin m → Fin n × Fin n) (F : Finset (Fin m))
    (hF : MSTUB.IsForest ends F) : F.card ≤ n :=
  le_trans (Nat.le_add_right _ _) (forest_card_add ends F hF)

/-- Number of edges with at most `p` elements among `k`: `∑_{j ≤ p} C(k,j) ≤ C(k+p,p)`. -/
theorem small_subsets_card (k p : ℕ) :
    (Finset.univ.filter (fun F : Finset (Fin k) => F.card ≤ p)).card ≤ (k + p).choose p := by
  have h1 : (Finset.univ.filter (fun F : Finset (Fin k) => F.card ≤ p)) ⊆
      (Finset.range (p + 1)).biUnion (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin k))) := by
    intro F hF
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨F.card, by omega, Finset.subset_univ _, rfl⟩
  have h2 : ((Finset.range (p + 1)).biUnion
      (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin k)))).card ≤
      ∑ j ∈ Finset.range (p + 1), k.choose j := by
    refine (Finset.card_biUnion_le).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro j _
    simp [Finset.card_powersetCard]
  have h3 : ∑ j ∈ Finset.range (p + 1), k.choose j ≤ (k + p).choose p := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_le_sum
    intro j hj
    simp only [Finset.mem_range] at hj
    have : 1 ≤ p.choose (p - j) := Nat.choose_pos (Nat.sub_le p j)
    calc k.choose j = k.choose j * 1 := by ring
      _ ≤ k.choose j * p.choose (p - j) := Nat.mul_le_mul_left _ this
  exact (Finset.card_le_card h1).trans (h2.trans h3)

end MSTUB.RoundAux

open MSTUB.RoundAux in
theorem CGSol.S_MSTUB_round_state_count.solution : ∃ c : ℝ, ∀ (p k : ℕ) (ends : Fin k → Fin p × Fin p),
    Real.log (((Finset.univ.filter (fun σ : Fin p → Option (Fin k) => MSTUB.IsSpokes ends σ)).card *
        (Finset.univ.filter (fun F : Finset (Fin k) => MSTUB.IsForest ends F)).card *
        (2 * p + k).choose k : ℕ) : ℝ)
      ≤ c * (p + Real.sqrt (k * p)) := by
  refine ⟨8, fun p k ends => ?_⟩
  set Sp := (Finset.univ.filter (fun σ : Fin p → Option (Fin k) => MSTUB.IsSpokes ends σ)).card
  set Fo := (Finset.univ.filter (fun F : Finset (Fin k) => MSTUB.IsForest ends F)).card
  set Bc := (2 * p + k).choose k
  have hsq0 : 0 ≤ Real.sqrt ((k : ℝ) * p) := Real.sqrt_nonneg _
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  -- positivity of the three factors
  have hSp : 1 ≤ Sp := by
    apply Finset.card_pos.2
    refine ⟨fun _ => none, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro v e h; cases h
  have hFo : 1 ≤ Fo := by
    apply Finset.card_pos.2
    refine ⟨∅, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro e he; simp at he
  have hBc : 1 ≤ Bc := Nat.choose_pos (by omega)
  -- degrees
  let d : Fin p → ℕ := fun v => (Finset.univ.filter (fun e : Fin k => (ends e).1 = v)).card +
    (Finset.univ.filter (fun e : Fin k => (ends e).2 = v)).card
  have hdsum : ∑ v, d v = 2 * k := by
    have h1 : ∑ v, (Finset.univ.filter (fun e : Fin k => (ends e).1 = v)).card = k := by
      rw [← Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_univ ((ends e).1))]
      simp
    have h2 : ∑ v, (Finset.univ.filter (fun e : Fin k => (ends e).2 = v)).card = k := by
      rw [← Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_univ ((ends e).2))]
      simp
    simp only [d, Finset.sum_add_distrib, h1, h2]; ring
  -- spokes
  have hSp_le : Sp ≤ ∏ v, (d v + 1) := by
    let t : Fin p → Finset (Option (Fin k)) := fun v =>
      insert none ((Finset.univ.filter (fun e : Fin k => (ends e).1 = v ∨ (ends e).2 = v)).image some)
    have hsub : (Finset.univ.filter (fun σ : Fin p → Option (Fin k) => MSTUB.IsSpokes ends σ)) ⊆
        Fintype.piFinset t := by
      intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rw [Fintype.mem_piFinset]
      intro v
      simp only [t, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      cases hv : σ v with
      | none => exact Or.inl rfl
      | some e => exact Or.inr ⟨e, hσ v e hv, rfl⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Fintype.card_piFinset]
    apply Finset.prod_le_prod'
    intro v _
    simp only [t]
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.add_le_add_right ((Finset.card_image_le).trans ?_) 1
    rw [Finset.filter_or]
    exact Finset.card_union_le _ _
  -- forests
  have hFo_le : Fo ≤ (k + p).choose p := by
    refine le_trans (Finset.card_le_card ?_) (small_subsets_card k p)
    intro F hF
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF ⊢
    exact forest_card ends F hF
  -- log bounds
  have hlogSp : Real.log (Sp : ℝ) ≤ 2 * Real.sqrt (k * p) := by
    have hprod_pos : ∀ v ∈ (Finset.univ : Finset (Fin p)), ((d v : ℝ) + 1) ≠ 0 := by
      intro v _; positivity
    calc Real.log (Sp : ℝ) ≤ Real.log ((∏ v, (d v + 1) : ℕ) : ℝ) := by
          apply Real.log_le_log (by exact_mod_cast hSp)
          exact_mod_cast hSp_le
      _ = ∑ v, Real.log ((d v : ℝ) + 1) := by
          push_cast
          exact Real.log_prod hprod_pos
      _ ≤ Real.sqrt (p * ∑ v, (d v : ℝ)) := MSTUB.sum_log_le_sqrt p d
      _ = Real.sqrt (2 * (k * p)) := by
          congr 1
          have : (∑ v, (d v : ℝ)) = ((∑ v, d v : ℕ) : ℝ) := by push_cast; rfl
          rw [this, hdsum]; push_cast; ring
      _ ≤ Real.sqrt (4 * (k * p)) := by
          apply Real.sqrt_le_sqrt; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hp0]
      _ = 2 * Real.sqrt (k * p) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have hlogFo : Real.log (Fo : ℝ) ≤ 2 * Real.sqrt (k * p) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · -- no edges: the only forest is ∅
      have : Fo ≤ 1 := by
        refine hFo_le.trans ?_
        subst hk; simp
      have : (Fo : ℝ) = 1 := by exact_mod_cast le_antisymm this hFo
      rw [this, Real.log_one]; positivity
    rcases Nat.eq_zero_or_pos p with hp | hp
    · have : Fo ≤ 1 := by
        refine hFo_le.trans ?_
        subst hp; simp
      have : (Fo : ℝ) = 1 := by exact_mod_cast le_antisymm this hFo
      rw [this, Real.log_one]; positivity
    calc Real.log (Fo : ℝ) ≤ Real.log (((k + p).choose p : ℕ) : ℝ) := by
          apply Real.log_le_log (by exact_mod_cast hFo)
          exact_mod_cast hFo_le
      _ ≤ 2 * Real.sqrt (k * p) := by
          exact MSTUB.log_choose_le p k hp hk
  have hlogBc : Real.log (Bc : ℝ) ≤ 4 * Real.sqrt (k * p) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · have : Bc = 1 := by simp [Bc, hk]
      rw [this]; simp; positivity
    rcases Nat.eq_zero_or_pos p with hp | hp
    · have : Bc = 1 := by simp [Bc, hp]
      rw [this]; simp; positivity
    calc Real.log (Bc : ℝ) ≤ 2 * Real.sqrt ((2 * p : ℕ) * k) := by
          have := MSTUB.log_choose_le k (2 * p) hk (by omega)
          simpa [Bc] using this
      _ ≤ 2 * Real.sqrt (4 * (k * p)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.sqrt_le_sqrt
          push_cast
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hp0]
      _ = 4 * Real.sqrt (k * p) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]; ring
  have hcast : ((Sp * Fo * Bc : ℕ) : ℝ) = (Sp : ℝ) * Fo * Bc := by push_cast; ring
  rw [hcast, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  nlinarith
