import Definitions.Def_MSTUB_OTreeMonad
import Definitions.Def_MSTUB_Boruvka
import Theorems.Thm_MSTUB_bseq_levels
import Theorems.Thm_MSTUB_bseq_pathmax
import Theorems.Thm_MSTUB_bseq_tree

open Classical

namespace MSTUB.BHPos

variable {n m : ℕ}

theorem adj_symm (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) {u v : Fin n} :
    MSTUB.Adj ends S u v → MSTUB.Adj ends S v u := by
  rintro ⟨e, he, h | h⟩
  · exact ⟨e, he, Or.inr h⟩
  · exact ⟨e, he, Or.inl h⟩

theorem conn_symm (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) {u v : Fin n}
    (h : MSTUB.Conn ends S u v) : MSTUB.Conn ends S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (adj_symm ends S hab) ih

theorem conn_trans (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) {u v x : Fin n}
    (h : MSTUB.Conn ends S u v) (h' : MSTUB.Conn ends S v x) : MSTUB.Conn ends S u x :=
  Relation.ReflTransGen.trans h h'

theorem conn_mono (ends : Fin m → Fin n × Fin n) {S S' : Finset (Fin m)} (hS : S ⊆ S')
    {u v : Fin n} (h : MSTUB.Conn ends S u v) : MSTUB.Conn ends S' u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨e, he, h⟩ := hab
    exact ih.tail ⟨e, hS he, h⟩

theorem conn_empty (ends : Fin m → Fin n × Fin n) {u v : Fin n}
    (h : MSTUB.Conn ends ∅ u v) : u = v := by
  induction h with
  | refl => rfl
  | tail _ hab ih =>
    obtain ⟨e, he, _⟩ := hab
    simp at he

/-- The sets of contracted edges, recomputed from the selections. -/
noncomputable def genS (sel : ℕ → Fin n → Option (Fin m)) : ℕ → Finset (Fin m)
  | 0 => ∅
  | j + 1 => genS sel j ∪ Finset.univ.filter (fun e => ∃ u, sel j u = some e)

theorem genS_mono (sel : ℕ → Fin n → Option (Fin m)) (j : ℕ) :
    genS sel j ⊆ genS sel (j + 1) := Finset.subset_union_left

theorem genS_bsel (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ) (F : Finset (Fin m)) (j : ℕ) :
    genS (fun j u => MSTUB.bsel ends w F j u) j = MSTUB.bseq ends w F j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [genS, MSTUB.bseq, MSTUB.bsel] at ih ⊢
    rw [ih]
    congr 1

/-- A representative of the `S`-component of `u`. -/
noncomputable def rep (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) (u : Fin n) : Fin n :=
  @Classical.epsilon (Fin n) ⟨u⟩ (fun x => MSTUB.Conn ends S u x)

theorem rep_conn (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) (u : Fin n) :
    MSTUB.Conn ends S u (rep ends S u) :=
  @Classical.epsilon_spec (Fin n) (fun x => MSTUB.Conn ends S u x) ⟨u, Relation.ReflTransGen.refl⟩

theorem rep_eq_iff (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) (u v : Fin n) :
    rep ends S u = rep ends S v ↔ MSTUB.Conn ends S u v := by
  constructor
  · intro h
    have h1 := rep_conn ends S u
    have h2 := rep_conn ends S v
    rw [h] at h1
    exact conn_trans ends S h1 (conn_symm ends S h2)
  · intro h
    have hp : (fun x => MSTUB.Conn ends S u x) = (fun x => MSTUB.Conn ends S v x) := by
      funext x
      exact propext ⟨fun hx => conn_trans ends S (conn_symm ends S h) hx,
        fun hx => conn_trans ends S h hx⟩
    unfold rep
    rw [hp]

/-- The id of the level-`j` node containing `u`. -/
noncomputable def node (ends : Fin m → Fin n × Fin n) (S : ℕ → Finset (Fin m)) (j : ℕ)
    (u : Fin n) : ℕ :=
  if j = 0 then (u : ℕ) else n + Nat.pair j (rep ends (S j) u)

noncomputable def par (ends : Fin m → Fin n × Fin n) (S : ℕ → Finset (Fin m)) (x : ℕ) : ℕ :=
  if h : x < n then node ends S 1 ⟨x, h⟩
  else if h2 : (Nat.unpair (x - n)).2 < n then
    node ends S ((Nat.unpair (x - n)).1 + 1) ⟨(Nat.unpair (x - n)).2, h2⟩
  else 0

noncomputable def lab (sel : ℕ → Fin n → Option (Fin m)) (e0 : Fin m) (x : ℕ) : Fin m :=
  if h : x < n then (sel 0 ⟨x, h⟩).getD e0
  else if h2 : (Nat.unpair (x - n)).2 < n then
    (sel (Nat.unpair (x - n)).1 ⟨(Nat.unpair (x - n)).2, h2⟩).getD e0
  else e0

theorem par_node (ends : Fin m → Fin n × Fin n) (S : ℕ → Finset (Fin m))
    (hmono : ∀ j, S j ⊆ S (j + 1)) (j : ℕ) (u : Fin n) :
    par ends S (node ends S j u) = node ends S (j + 1) u := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [node, par, u.isLt]
  · have hj0 : j ≠ 0 := by omega
    have hx : ¬ (n + Nat.pair j (rep ends (S j) u) < n) := by omega
    simp only [node, hj0, if_false, par, hx, dif_neg, not_false_eq_true,
      Nat.add_sub_cancel_left, Nat.unpair_pair, (rep ends (S j) u).isLt, dif_pos,
      Nat.add_one_ne_zero, Fin.eta]
    rw [(rep_eq_iff ends _ _ _).mpr
      (conn_mono ends (hmono j) (conn_symm ends _ (rep_conn ends (S j) u)))]

theorem iter_par (ends : Fin m → Fin n × Fin n) (S : ℕ → Finset (Fin m))
    (hmono : ∀ j, S j ⊆ S (j + 1)) (k : ℕ) (u : Fin n) :
    (par ends S)^[k] (u : ℕ) = node ends S k u := by
  induction k with
  | zero => simp [node]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, par_node ends S hmono]

theorem node_eq_iff (ends : Fin m → Fin n × Fin n) (S : ℕ → Finset (Fin m)) (hS0 : S 0 = ∅)
    (k : ℕ) (u v : Fin n) :
    node ends S k u = node ends S k v ↔ MSTUB.Conn ends (S k) u v := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [node, if_true, hS0]
    constructor
    · intro h
      rw [Fin.val_inj.mp h]
      exact Relation.ReflTransGen.refl
    · intro h
      rw [conn_empty ends h]
  · have hk0 : k ≠ 0 := by omega
    simp only [node, hk0, if_false]
    rw [← rep_eq_iff]
    constructor
    · intro h
      have h' := Nat.pair_eq_pair.mp (Nat.add_left_cancel h)
      exact Fin.val_inj.mp h'.2
    · intro h
      rw [h]

theorem lab_node (ends : Fin m → Fin n × Fin n) (S : ℕ → Finset (Fin m))
    (sel : ℕ → Fin n → Option (Fin m))
    (hsel : ∀ j u v, MSTUB.Conn ends (S j) u v → sel j u = sel j v)
    (e0 : Fin m) (j : ℕ) (u : Fin n) :
    lab sel e0 (node ends S j u) = (sel j u).getD e0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [node, lab, u.isLt]
  · have hj0 : j ≠ 0 := by omega
    have hx : ¬ (n + Nat.pair j (rep ends (S j) u) < n) := by omega
    simp only [node, hj0, if_false, lab, hx, dif_neg, not_false_eq_true,
      Nat.add_sub_cancel_left, Nat.unpair_pair, (rep ends (S j) u).isLt, dif_pos]
    rw [hsel j _ u (conn_symm ends _ (rep_conn ends (S j) u))]

theorem leaving_congr (ends : Fin m → Fin n × Fin n) (F S : Finset (Fin m)) (u v : Fin n)
    (h : MSTUB.Conn ends S u v) : MSTUB.leaving ends F S u = MSTUB.leaving ends F S v := by
  unfold MSTUB.leaving
  apply Finset.filter_congr
  intro e _
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, Or.inl (conn_trans ends S (conn_symm ends S h) h2)⟩
    · exact ⟨h1, Or.inr (conn_trans ends S (conn_symm ends S h) h2)⟩
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, Or.inl (conn_trans ends S h h2)⟩
    · exact ⟨h1, Or.inr (conn_trans ends S h h2)⟩

end MSTUB.BHPos

open MSTUB.BHPos in
theorem CGSol.S_MSTUB_boruvka_hierarchy_pos.solution :
    ∃ C : ℕ, ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n) (F : Finset (Fin m)),
      0 < m → MSTUB.IsForest ends F →
      ∃ T : MSTUB.DTree m ((ℕ → ℕ) × (ℕ → Fin m)),
        ∀ w : Fin m → ℝ, Function.Injective w →
          T.cost w ≤ C * n ∧
          (∀ h : ℕ, ((Finset.univ.filter (fun u : Fin n => ∃ v : Fin n,
              (T.eval w).1^[h] (u : ℕ) ≠ (T.eval w).1^[h] (v : ℕ) ∧
              ∃ k : ℕ, (T.eval w).1^[k] (u : ℕ) = (T.eval w).1^[k] (v : ℕ))).image
              (fun u : Fin n => (T.eval w).1^[h] (u : ℕ))).card * 2 ^ h ≤ n) ∧
          ∀ u v : Fin n,
            ((∀ k : ℕ, (T.eval w).1^[k] (u : ℕ) ≠ (T.eval w).1^[k] (v : ℕ)) →
              ∀ e, ¬ MSTUB.OnPath ends F u v e) ∧
            ∀ k : ℕ, (T.eval w).1^[k] (u : ℕ) = (T.eval w).1^[k] (v : ℕ) →
              (∀ j < k, (T.eval w).1^[j] (u : ℕ) ≠ (T.eval w).1^[j] (v : ℕ)) →
              ∀ e, ((MSTUB.OnPath ends F u v e ∧ ∀ f, MSTUB.OnPath ends F u v f → w f ≤ w e) ↔
                ((∃ j < k, e = (T.eval w).2 ((T.eval w).1^[j] (u : ℕ)) ∨
                    e = (T.eval w).2 ((T.eval w).1^[j] (v : ℕ))) ∧
                  ∀ j < k, w ((T.eval w).2 ((T.eval w).1^[j] (u : ℕ))) ≤ w e ∧
                    w ((T.eval w).2 ((T.eval w).1^[j] (v : ℕ))) ≤ w e)) := by
  obtain ⟨C, hC⟩ := MSTUB.bseq_tree
  refine ⟨C, fun n m ends F hm hF => ?_⟩
  obtain ⟨T, hT⟩ := hC n m ends F hF
  let e0 : Fin m := ⟨0, hm⟩
  refine ⟨T.bind (fun sel => MSTUB.DTree.leaf (par ends (genS sel), lab sel e0)), ?_⟩
  intro w hw
  obtain ⟨hcost, heval⟩ := hT w hw
  have hlev := MSTUB.bseq_levels ends w F
  obtain ⟨hsub, hsize, hfin⟩ := hlev
  have hS : genS (T.eval w) = MSTUB.bseq ends w F := by
    funext j
    rw [heval]
    exact genS_bsel ends w F j
  have hmono : ∀ j, MSTUB.bseq ends w F j ⊆ MSTUB.bseq ends w F (j + 1) :=
    fun j => Finset.subset_union_left
  have hS0 : MSTUB.bseq ends w F 0 = ∅ := rfl
  have hsel : ∀ j u v, MSTUB.Conn ends (MSTUB.bseq ends w F j) u v →
      MSTUB.bsel ends w F j u = MSTUB.bsel ends w F j v := by
    intro j u v h
    unfold MSTUB.bsel
    rw [leaving_congr ends F _ u v h]
  have hev : MSTUB.DTree.eval w
      (T.bind (fun sel => MSTUB.DTree.leaf (par ends (genS sel), lab sel e0))) =
      (par ends (MSTUB.bseq ends w F), lab (fun j u => MSTUB.bsel ends w F j u) e0) := by
    rw [MSTUB.DTree.eval_bind, MSTUB.DTree.eval_leaf, hS, heval]
  rw [hev]
  simp only [iter_par ends _ hmono]
  refine ⟨?_, ?_, ?_⟩
  · rw [MSTUB.DTree.cost_bind, MSTUB.DTree.cost_leaf]
    omega
  · intro h
    refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card
      (Finset.image_subset_image (fun u hu => ?_)))) (hsize h _ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      obtain ⟨v, hne, k, hk⟩ := hu
      refine ⟨v, fun hc => hne ((node_eq_iff ends _ hS0 h u v).mpr hc), ?_⟩
      exact conn_mono ends (hsub k) ((node_eq_iff ends _ hS0 k u v).mp hk)
    · exact node_eq_iff ends _ hS0 h
  · intro u v
    refine ⟨?_, ?_⟩
    · intro hne e hp
      exact hne n ((node_eq_iff ends _ hS0 n u v).mpr (hfin u v hp.2.1))
    · intro k hk hlt e
      simp only [lab_node ends _ _ hsel]
      exact MSTUB.bseq_pathmax ends w F hF hw u v k ((node_eq_iff ends _ hS0 k u v).mp hk)
        (fun j hj hc => hlt j hj ((node_eq_iff ends _ hS0 j u v).mpr hc)) e0 e
