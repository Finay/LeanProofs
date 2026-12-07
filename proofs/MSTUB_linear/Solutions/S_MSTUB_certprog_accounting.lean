import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.Def_MSTUB_CertRun
import Definitions.Def_MSTUB_Rounds
open Classical

namespace MSTUB.AccAux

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

/-- Vertices that are the least element of their `S`-component. -/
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

theorem msfOf_card {n' k : ℕ} (ends' : Fin k → Fin n' × Fin n') (w' : Fin k → ℝ) :
    (MSTUB.msfOf ends' w').card ≤ n' := by
  unfold MSTUB.msfOf
  split
  · rename_i h
    exact forest_card ends' _ (Classical.choose_spec h).1.1
  · simp

variable {I : MSTUB.CertInst m}

theorem mergeMSF_eval_card (w : Fin m → ℝ) (M : Finset (Fin I.k)) :
    ((MSTUB.mergeMSF I M).eval w).card ≤ I.p := by
  simp only [MSTUB.mergeMSF, MSTUB.OTree.eval_bind, MSTUB.OTree.eval_callMSF,
    MSTUB.OTree.eval_leaf, Finset.card_map]
  exact msfOf_card _ _

theorem blockEnd_eval (batch : (Fin I.p → Option (Fin I.k)) → Finset (Fin I.k) →
      MSTUB.DTree m (Finset (Fin I.k) × Finset (Fin I.p) × (Fin I.p → Option (Fin I.k)) × Finset (Fin I.k)))
    (rescan : Finset (Fin I.k) → MSTUB.DTree m (Fin I.k → ℕ)) (s : MSTUB.CertState I)
    (w : Fin m → ℝ) :
    (MSTUB.blockEnd I batch rescan s).eval w =
      { F := (MSTUB.mergeMSF I (s.F ∪ ((batch s.σ s.Bt).eval w).1)).eval w
        R := s.R ∪ ((batch s.σ s.Bt).eval w).2.2.2
        pos := fun e => if e ∈ ((batch s.σ s.Bt).eval w).2.2.2 then
          (rescan ((batch s.σ s.Bt).eval w).2.2.2).eval w e else s.pos e
        P := s.P ∪ ((batch s.σ s.Bt).eval w).2.1
        σ := ((batch s.σ s.Bt).eval w).2.2.1
        Bt := ∅ } := by
  simp only [MSTUB.blockEnd, MSTUB.OTree.eval_bind, MSTUB.OTree.eval_ofDTree, MSTUB.OTree.eval_leaf]

section Run

variable {I : MSTUB.CertInst m} (Q : MSTUB.CertParams I) (w : Fin m → ℝ)

theorem st_succ_R (i : ℕ) : (Q.st w (i + 1)).R =
    (Q.mid w i).R ∪ (if (i + 1) % Q.t = 0 then (Q.batchOut w i).2.2.2 else ∅) := by
  rw [Q.st_succ]
  split
  · rw [blockEnd_eval]; rfl
  · simp

theorem st_succ_Bt (i : ℕ) : (Q.st w (i + 1)).Bt =
    (if (i + 1) % Q.t = 0 then ∅ else (Q.mid w i).Bt) := by
  rw [Q.st_succ]
  split
  · rw [blockEnd_eval]
  · rfl

theorem st_succ_P (i : ℕ) : (Q.st w (i + 1)).P =
    (Q.st w i).P ∪ (if (i + 1) % Q.t = 0 then (Q.batchOut w i).2.1 else ∅) := by
  rw [Q.st_succ]
  split
  · rw [blockEnd_eval, Q.mid_P]; rfl
  · simp [Q.mid_P]

theorem st_F_card (i : ℕ) : (Q.st w i).F.card ≤ I.p := by
  cases i with
  | zero => simp [Q.st_zero, MSTUB.CertState.init]
  | succ i =>
    rw [Q.st_succ]
    split
    · rw [blockEnd_eval]; exact mergeMSF_eval_card _ _
    · rw [Q.mid_F]; exact mergeMSF_eval_card _ _

theorem projSet_sub (i : ℕ) :
    MSTUB.projSet I (Q.st w i).σ (Q.st w i).P (Q.projX w i) ⊆ Q.rnd i :=
  (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

theorem childEmb_mem (i : ℕ) (j : Fin (Q.childI w i).k) :
    Q.childEmb w i j ∈ MSTUB.projSet I (Q.st w i).σ (Q.st w i).P (Q.projX w i) :=
  ((MSTUB.projSet I (Q.st w i).σ (Q.st w i).P (Q.projX w i)).equivFin.symm j).2

theorem childEmb_ρ (i : ℕ) (j : Fin (Q.childI w i).k) : Q.ρ (Q.childEmb w i j) = i := by
  have := projSet_sub Q w i (childEmb_mem Q w i j)
  simpa [MSTUB.CertParams.rnd] using this

theorem childI_k (i : ℕ) : (Q.childI w i).k =
    (MSTUB.projSet I (Q.st w i).σ (Q.st w i).P (Q.projX w i)).card := rfl

theorem childI_p (i : ℕ) : (Q.childI w i).p = (Q.st w i).P.card := rfl

theorem childI_record_len {d : ℕ} (hrec : ∀ e, (I.record e).length ≤ 2 * (d - 1))
    (hd : 1 ≤ d) (i : ℕ) (j : Fin (Q.childI w i).k) : ((Q.childI w i).record j).length ≤ 2 * d := by
  show (I.record (Q.childEmb w i j) ++ (((Q.st w i).σ (I.ends (Q.childEmb w i j)).1).toList ++
      ((Q.st w i).σ (I.ends (Q.childEmb w i j)).2).toList).map I.lab).length ≤ 2 * d
  have h1 := hrec (Q.childEmb w i j)
  have h2 : ((Q.st w i).σ (I.ends (Q.childEmb w i j)).1).toList.length ≤ 1 := by
    cases (Q.st w i).σ (I.ends (Q.childEmb w i j)).1 <;> simp
  have h3 : ((Q.st w i).σ (I.ends (Q.childEmb w i j)).2).toList.length ≤ 1 := by
    cases (Q.st w i).σ (I.ends (Q.childEmb w i j)).2 <;> simp
  simp only [List.length_append, List.length_map]
  omega

theorem mem_up_map {i : ℕ} {e : Fin I.k} (he : e ∈ (Q.up w i).map (Q.childEmb w i)) :
    Q.ρ e = i ∧ e ∈ MSTUB.projSet I (Q.st w i).σ (Q.st w i).P (Q.projX w i) := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 he
  exact ⟨childEmb_ρ Q w i j, childEmb_mem Q w i j⟩

theorem mem_newBt {i : ℕ} {e : Fin I.k}
    (he : e ∈ Q.rnd i \ MSTUB.projSet I (Q.st w i).σ (Q.st w i).P (Q.projX w i)) :
    Q.ρ e = i ∧ e ∉ MSTUB.projSet I (Q.st w i).σ (Q.st w i).P (Q.projX w i) := by
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 he
  exact ⟨by simpa [MSTUB.CertParams.rnd] using h1, h2⟩

theorem mid_inv (i : ℕ) (hR : ∀ e ∈ (Q.st w i).R, Q.ρ e < i) (hB : ∀ e ∈ (Q.st w i).Bt, Q.ρ e < i)
    (hD : Disjoint (Q.st w i).R (Q.st w i).Bt) :
    (∀ e ∈ (Q.mid w i).R, Q.ρ e < i + 1) ∧ (∀ e ∈ (Q.mid w i).Bt, Q.ρ e < i + 1) ∧
      Disjoint (Q.mid w i).R (Q.mid w i).Bt ∧ Disjoint (Q.st w i).R ((Q.up w i).map (Q.childEmb w i)) := by
    have mR : ∀ e ∈ (Q.mid w i).R, Q.ρ e < i + 1 := by
      intro e he
      rw [Q.mid_R] at he
      rcases Finset.mem_union.1 he with h | h
      · exact Nat.lt_succ_of_lt (hR e h)
      · rw [(mem_up_map Q w h).1]; omega
    have mB : ∀ e ∈ (Q.mid w i).Bt, Q.ρ e < i + 1 := by
      intro e he
      rw [Q.mid_Bt] at he
      rcases Finset.mem_union.1 he with h | h
      · exact Nat.lt_succ_of_lt (hB e h)
      · rw [(mem_newBt Q w h).1]; omega
    have mD : Disjoint (Q.mid w i).R (Q.mid w i).Bt := by
      rw [Q.mid_R, Q.mid_Bt, Finset.disjoint_left]
      intro e h1 h2
      rcases Finset.mem_union.1 h1 with h1 | h1 <;> rcases Finset.mem_union.1 h2 with h2 | h2
      · exact Finset.disjoint_left.1 hD h1 h2
      · have := hR e h1; have := (mem_newBt Q w h2).1; omega
      · have := hB e h2; have := (mem_up_map Q w h1).1; omega
      · exact (mem_newBt Q w h2).2 (mem_up_map Q w h1).2
    refine ⟨mR, mB, mD, Finset.disjoint_left.2 fun e h1 h2 => ?_⟩
    have := hR e h1; have := (mem_up_map Q w h2).1; omega

theorem inv (hfail : ∀ i, (Q.batchOut w i).2.2.2 ⊆ (Q.mid w i).Bt) (i : ℕ) :
    (∀ e ∈ (Q.st w i).R, Q.ρ e < i) ∧ (∀ e ∈ (Q.st w i).Bt, Q.ρ e < i) ∧
      Disjoint (Q.st w i).R (Q.st w i).Bt := by
  induction i with
  | zero => simp [Q.st_zero, MSTUB.CertState.init]
  | succ i ih =>
    obtain ⟨hR, hB, hD⟩ := ih
    obtain ⟨mR, mB, mD, -⟩ := mid_inv Q w i hR hB hD
    rw [st_succ_R, st_succ_Bt]
    split
    · refine ⟨fun e he => ?_, by simp, by simp⟩
      rcases Finset.mem_union.1 he with h | h
      · exact mR e h
      · exact mB e (hfail i h)
    · simp only [Finset.union_empty]
      exact ⟨mR, mB, mD⟩

theorem sum_inv (hfail : ∀ i, (Q.batchOut w i).2.2.2 ⊆ (Q.mid w i).Bt)
    (hfb : ∀ i, i < Q.t ^ 2 → ∀ j ∈ Q.up w i,
      (Q.childI w i).firstBad w j = I.firstBad w (Q.childEmb w i j)) :
    ∀ i, i ≤ Q.t ^ 2 →
    ∑ j ∈ Finset.range i, ∑ x ∈ Q.up w j, ((Q.childI w j).firstBad w x : ℕ) +
      ∑ j ∈ Finset.range i, (if (j + 1) % Q.t = 0 then
        ∑ e ∈ (Q.batchOut w j).2.2.2, I.firstBad w e else 0)
      ≤ ∑ e ∈ (Q.st w i).R, I.firstBad w e := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have ih := ih (by omega)
    obtain ⟨hR, hB, hD⟩ := inv Q w hfail i
    obtain ⟨-, -, mD, hD2⟩ := mid_inv Q w i hR hB hD
    have hup : ∑ x ∈ Q.up w i, ((Q.childI w i).firstBad w x : ℕ) =
        ∑ e ∈ (Q.up w i).map (Q.childEmb w i), I.firstBad w e := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl (hfb i (by omega))
    have hmid : ∑ e ∈ (Q.mid w i).R, I.firstBad w e =
        ∑ e ∈ (Q.st w i).R, I.firstBad w e +
          ∑ e ∈ (Q.up w i).map (Q.childEmb w i), I.firstBad w e := by
      rw [Q.mid_R, Finset.sum_union hD2]
    rw [st_succ_R, Finset.sum_range_succ, Finset.sum_range_succ]
    split
    · rw [Finset.sum_union (Finset.disjoint_of_subset_right (hfail i) mD), hmid, hup]
      omega
    · rw [Finset.union_empty, hmid, hup]
      omega

theorem card_inv : ∀ i,
    ∑ j ∈ Finset.range i, (Q.childI w j).k +
      ∑ j ∈ Finset.range i, (if (j + 1) % Q.t = 0 then (Q.mid w j).Bt.card else 0) +
      (Q.st w i).Bt.card ≤ ∑ j ∈ Finset.range i, (Q.rnd j).card := by
  intro i
  induction i with
  | zero => simp [Q.st_zero, MSTUB.CertState.init]
  | succ i ih =>
    have h1 : (Q.mid w i).Bt.card + (Q.childI w i).k ≤ (Q.st w i).Bt.card + (Q.rnd i).card := by
      rw [Q.mid_Bt, childI_k]
      have := Finset.card_union_le (Q.st w i).Bt
        (Q.rnd i \ MSTUB.projSet I (Q.st w i).σ (Q.st w i).P (Q.projX w i))
      have := Finset.card_sdiff_add_card_eq_card (projSet_sub Q w i)
      omega
    rw [st_succ_Bt, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    split
    · simp only [Finset.card_empty]; omega
    · omega

theorem P_inv {r : ℕ} (hP' : ∀ i, (Q.batchOut w i).2.1.card * r ≤ 2 * I.p) :
    ∀ i, (Q.st w i).P.card * r ≤ 2 * I.p * (i / Q.t) := by
  intro i
  induction i with
  | zero => simp [Q.st_zero, MSTUB.CertState.init]
  | succ i ih =>
    rw [st_succ_P, Nat.succ_div]
    have hdvd : Q.t ∣ i + 1 ↔ (i + 1) % Q.t = 0 := Nat.dvd_iff_mod_eq_zero
    split
    · rename_i h
      rw [if_pos (hdvd.2 h)]
      have := Finset.card_union_le (Q.st w i).P (Q.batchOut w i).2.1
      have := hP' i
      calc ((Q.st w i).P ∪ (Q.batchOut w i).2.1).card * r
          ≤ ((Q.st w i).P.card + (Q.batchOut w i).2.1.card) * r := Nat.mul_le_mul_right _ ‹_›
        _ ≤ 2 * I.p * (i / Q.t + 1) := by rw [add_mul, mul_add]; omega
    · rename_i h
      rw [if_neg (fun h' => h (hdvd.1 h')), Finset.union_empty, add_zero]
      exact ih

end Run

end MSTUB.AccAux

open MSTUB.AccAux in
theorem CGSol.S_MSTUB_certprog_accounting.solution {m : ℕ} (A : ℝ) (B g : ℕ → ℝ) (d r : ℕ)
    (I : MSTUB.CertInst m) (Q : MSTUB.CertParams I)
    (ht : 0 < Q.t) (hr : 2 * Q.t < r) (hk : 0 < I.k) (hd : 1 ≤ d)
    (hρ : ∀ e, Q.ρ e < Q.t ^ 2)
    (hrec : ∀ e, (I.record e).length ≤ 2 * (d - 1))
    (hbatch : ∀ (σ : Fin I.p → Option (Fin I.k)) (Bt : Finset (Fin I.k)) (w : Fin m → ℝ),
      Function.Injective w →
      let D := (Q.batch σ Bt).eval w |>.1
      let P' := (Q.batch σ Bt).eval w |>.2.1
      let σ' := (Q.batch σ Bt).eval w |>.2.2.1
      let fail := (Q.batch σ Bt).eval w |>.2.2.2
      D ⊆ Bt ∧ (∀ e ∈ D, I.Adm w e) ∧ D.card ≤ r ^ 2 * I.p ∧ P'.card * r ≤ 2 * I.p ∧
      fail ⊆ Bt ∧ (∀ e ∈ fail, ¬ I.Adm w e) ∧
      (∀ v s, σ' v = some s → σ v = some s ∨
        (s ∈ D ∧ ((I.ends s).1 = v ∨ (I.ends s).2 = v) ∧ MSTUB.other I.ends v s ∈ P')) ∧
      (∀ v s, σ v = some s → ∃ s', σ' v = some s' ∧ w (I.lab s') ≤ w (I.lab s)))
    (hrescan : ∀ (S : Finset (Fin I.k)) (w : Fin m → ℝ), Function.Injective w →
      (∀ e ∈ S, ¬ I.Adm w e) → ∀ e ∈ S, (Q.rescan S).eval w e = I.badPos w e)
    (hchild : ∀ I' : MSTUB.CertInst m, I'.p < I.p → (∀ e, (I'.record e).length ≤ 2 * d) →
      MSTUB.CertSpecP A B g (d + 1) I' (Q.child I'))
    (w : Fin m → ℝ) (hw : Function.Injective w) :
    let ends := (Finset.range (Q.t ^ 2)).filter (fun i => (i + 1) % Q.t = 0)
    (∑ i ∈ Finset.range (Q.t ^ 2), (Q.childI w i).k + ∑ i ∈ ends, (Q.mid w i).Bt.card ≤ I.k) ∧
    (∑ i ∈ Finset.range (Q.t ^ 2), ∑ j ∈ Q.up w i, ((Q.childI w i).firstBad w j : ℕ) +
        ∑ i ∈ ends, ∑ e ∈ (Q.batchOut w i).2.2.2, I.firstBad w e
      ≤ ∑ e ∈ (Q.st w (Q.t ^ 2)).R, I.firstBad w e) ∧
    (∀ i, i < Q.t ^ 2 → ∀ j ∈ Q.R2 w i, (Q.childI w i).firstBad w j ≤ 2 * d) ∧
    (∀ i, i < Q.t ^ 2 → (Q.mergeSet w i).card ≤ 2 * I.p + (Q.R2 w i).card) ∧
    (∀ i ∈ ends, ((Q.mid w i).F ∪ (Q.batchOut w i).1).card ≤ I.p + r ^ 2 * I.p) ∧
    (∀ i ∈ ends, (MSTUB.blockEnd I Q.batch Q.rescan (Q.mid w i)).cmps w =
        (Q.batch (Q.mid w i).σ (Q.mid w i).Bt).cost w +
          (Q.rescan (Q.batchOut w i).2.2.2).cost w) ∧
    (∀ i ∈ ends, (MSTUB.blockEnd I Q.batch Q.rescan (Q.mid w i)).oracleEdges w =
        ((Q.mid w i).F ∪ (Q.batchOut w i).1).card) ∧
    (∀ i, (MSTUB.roundStep I Q.ρ Q.est Q.child i (Q.st w i)).oracleEdges w =
        (Q.child (Q.childI w i)).oracleEdges w + (Q.mergeSet w i).card) := by
  intro ends
  have hfail : ∀ i, (Q.batchOut w i).2.2.2 ⊆ (Q.mid w i).Bt := fun i =>
    (hbatch (Q.mid w i).σ (Q.mid w i).Bt w hw).2.2.2.2.1
  have hP' : ∀ i, (Q.batchOut w i).2.1.card * r ≤ 2 * I.p := fun i =>
    (hbatch (Q.mid w i).σ (Q.mid w i).Bt w hw).2.2.2.1
  have hDc : ∀ i, (Q.batchOut w i).1.card ≤ r ^ 2 * I.p := fun i =>
    (hbatch (Q.mid w i).σ (Q.mid w i).Bt w hw).2.2.1
  have hp : 0 < I.p := Fin.pos (I.ends ⟨0, hk⟩).1
  have hchildP : ∀ i, i < Q.t ^ 2 → (Q.childI w i).p < I.p := by
    intro i hi
    rw [childI_p]
    have h1 := P_inv Q w hP' i
    have h2 : i / Q.t < Q.t := (Nat.div_lt_iff_lt_mul ht).2 (by rw [← pow_two]; exact hi)
    by_contra hc
    push_neg at hc
    have h3 : I.p * r ≤ (Q.st w i).P.card * r := Nat.mul_le_mul_right _ hc
    have h4 : 2 * I.p * (i / Q.t) ≤ 2 * I.p * (Q.t - 1) := Nat.mul_le_mul_left _ (by omega)
    have h5 : 2 * I.p * (Q.t - 1) < I.p * r := by
      have : 2 * (Q.t - 1) < r := by omega
      calc 2 * I.p * (Q.t - 1) = I.p * (2 * (Q.t - 1)) := by ring
        _ < I.p * r := Nat.mul_lt_mul_of_pos_left this hp
    omega
  have hS : ∀ i, i < Q.t ^ 2 → _ := fun i hi =>
    hchild (Q.childI w i) (hchildP i hi) (childI_record_len Q w hrec hd i) w hw
  have hfb : ∀ i, i < Q.t ^ 2 → ∀ j ∈ Q.up w i,
      (Q.childI w i).firstBad w j = I.firstBad w (Q.childEmb w i j) := by
    intro i hi j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_sdiff.1 hj
    have hpos := ((hS i hi).2.2.1 j hj1).2
    have hlt : (Q.childI w i).badPos w j < (I.record (Q.childEmb w i j)).length := by
      rw [← hpos]
      by_contra hc
      exact hj2 (Finset.mem_filter.2 ⟨hj1, not_lt.1 hc⟩)
    obtain ⟨L, hL⟩ : ∃ L, (Q.childI w i).record j = I.record (Q.childEmb w i j) ++ L := ⟨_, rfl⟩
    have el : (Q.childI w i).lab j = I.lab (Q.childEmb w i j) := rfl
    unfold MSTUB.CertInst.badPos at hlt
    unfold MSTUB.CertInst.firstBad
    rw [hL, el] at hlt ⊢
    rw [List.findIdx_append] at hlt ⊢
    split_ifs at hlt ⊢ <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := card_inv Q w (Q.t ^ 2)
    have h2 : ∑ j ∈ Finset.range (Q.t ^ 2), (Q.rnd j).card = I.k := by
      have := Finset.card_eq_sum_card_fiberwise (f := Q.ρ) (s := Finset.univ)
        (t := Finset.range (Q.t ^ 2)) (fun e _ => Finset.mem_range.2 (hρ e))
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact this.symm
    have h3 : ∑ i ∈ ends, (Q.mid w i).Bt.card = ∑ j ∈ Finset.range (Q.t ^ 2),
        (if (j + 1) % Q.t = 0 then (Q.mid w j).Bt.card else 0) := Finset.sum_filter _ _
    rw [h3]
    omega
  · have h1 := sum_inv Q w hfail hfb (Q.t ^ 2) le_rfl
    have h3 : ∑ i ∈ ends, ∑ e ∈ (Q.batchOut w i).2.2.2, I.firstBad w e =
        ∑ j ∈ Finset.range (Q.t ^ 2), (if (j + 1) % Q.t = 0 then
          ∑ e ∈ (Q.batchOut w j).2.2.2, I.firstBad w e else 0) := Finset.sum_filter _ _
    rw [h3]
    exact h1
  · intro i hi j hj
    have hj1 : j ∈ (Q.childOut w i).2.1 := (Finset.mem_filter.1 hj).1
    have hna := ((hS i hi).2.2.1 j hj1).1
    have hlen := childI_record_len Q w hrec hd i j
    have hex : ∃ s ∈ (Q.childI w i).record j,
        decide (w ((Q.childI w i).lab j) < w s) = true := by
      unfold MSTUB.CertInst.Adm at hna
      push_neg at hna
      obtain ⟨s, hs, hlt⟩ := hna
      exact ⟨s, hs, decide_eq_true hlt⟩
    have := List.findIdx_lt_length_of_exists hex
    unfold MSTUB.CertInst.firstBad
    omega
  · intro i hi
    have hF := forest_card _ _ (hS i hi).1
    have hcp : (Q.childI w i).p ≤ I.p := le_of_lt (hchildP i hi)
    have h1 := st_F_card Q w i
    unfold MSTUB.CertParams.mergeSet
    have := Finset.card_union_le ((Q.st w i).F ∪ (Q.childOut w i).1.map (Q.childEmb w i))
      ((Q.R2 w i).map (Q.childEmb w i))
    have := Finset.card_union_le (Q.st w i).F ((Q.childOut w i).1.map (Q.childEmb w i))
    rw [Finset.card_map] at *
    have : (Q.childOut w i).1.card ≤ (Q.childI w i).p := hF
    omega
  · intro i _
    have := Finset.card_union_le (Q.mid w i).F (Q.batchOut w i).1
    have h1 : (Q.mid w i).F.card ≤ I.p := by rw [Q.mid_F]; exact mergeMSF_eval_card _ _
    have := hDc i
    omega
  · intro i _
    simp only [MSTUB.blockEnd, MSTUB.OTree.cmps_bind, MSTUB.OTree.cmps_ofDTree,
      MSTUB.OTree.eval_ofDTree, MSTUB.mergeMSF, MSTUB.OTree.cmps_callMSF, MSTUB.OTree.eval_callMSF,
      MSTUB.OTree.cmps_leaf, MSTUB.OTree.eval_bind, add_zero]
    rfl
  · intro i _
    simp only [MSTUB.blockEnd, MSTUB.OTree.oracleEdges_bind, MSTUB.OTree.oracleEdges_ofDTree,
      MSTUB.OTree.eval_ofDTree, MSTUB.mergeMSF, MSTUB.OTree.oracleEdges_callMSF,
      MSTUB.OTree.eval_callMSF, MSTUB.OTree.oracleEdges_leaf, MSTUB.OTree.eval_bind, add_zero,
      zero_add]
    rfl
  · intro i
    unfold MSTUB.roundStep
    rw [MSTUB.OTree.oracleEdges_bind, MSTUB.OTree.eval_ofDTree, MSTUB.DTree.eval_relabel,
      MSTUB.OTree.oracleEdges_ofDTree]
    simp only [MSTUB.OTree.oracleEdges_bind, MSTUB.OTree.eval_bind, MSTUB.OTree.oracleEdges_leaf,
      MSTUB.mergeMSF, MSTUB.OTree.oracleEdges_callMSF, MSTUB.OTree.eval_callMSF, add_zero, zero_add,
      MSTUB.CertParams.mergeSet, MSTUB.CertParams.R2, MSTUB.CertParams.childOut,
      MSTUB.CertParams.childEmb, MSTUB.CertParams.childI, MSTUB.CertParams.projX,
      MSTUB.CertParams.estOut, MSTUB.CertParams.rnd]
    congr
