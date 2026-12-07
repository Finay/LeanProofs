import Definitions.Def_MSTUB_OTreeMonad
import Definitions.Def_MSTUB_Boruvka
import Theorems.Thm_MSTUB_bseq_levels
import Theorems.Thm_MSTUB_forest_cross_count

open Classical

namespace MSTUB.BTreeAux

variable {n m : ℕ}

theorem adj_symm {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} {u v : Fin n} :
    MSTUB.Adj ends S u v → MSTUB.Adj ends S v u := by
  rintro ⟨e, he, h | h⟩
  · exact ⟨e, he, Or.inr h⟩
  · exact ⟨e, he, Or.inl h⟩

theorem conn_symm {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} {u v : Fin n}
    (h : MSTUB.Conn ends S u v) : MSTUB.Conn ends S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (adj_symm hab) ih

theorem conn_trans {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} {u v x : Fin n}
    (h : MSTUB.Conn ends S u v) (h' : MSTUB.Conn ends S v x) : MSTUB.Conn ends S u x :=
  Relation.ReflTransGen.trans h h'

theorem conn_mono {ends : Fin m → Fin n × Fin n} {S S' : Finset (Fin m)} (hS : S ⊆ S')
    {u v : Fin n} (h : MSTUB.Conn ends S u v) : MSTUB.Conn ends S' u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨e, he, h⟩ := hab
    exact ih.tail ⟨e, hS he, h⟩

theorem conn_edge {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} {e : Fin m} (he : e ∈ S) :
    MSTUB.Conn ends S (ends e).1 (ends e).2 :=
  Relation.ReflTransGen.single ⟨e, he, Or.inl rfl⟩

theorem lightest_mem (w : Fin m → ℝ) {A : Finset (Fin m)} {e : Fin m}
    (h : MSTUB.lightest w A = some e) : e ∈ A := by
  unfold MSTUB.lightest at h
  split_ifs at h with hA
  · cases h
    exact (Classical.choose_spec (A.exists_min_image w hA)).1

theorem lightest_min (w : Fin m → ℝ) {A : Finset (Fin m)} {e : Fin m}
    (h : MSTUB.lightest w A = some e) : ∀ f ∈ A, w e ≤ w f := by
  unfold MSTUB.lightest at h
  split_ifs at h with hA
  · cases h
    exact (Classical.choose_spec (A.exists_min_image w hA)).2

theorem lightest_some (w : Fin m → ℝ) (A : Finset (Fin m)) (hA : A.Nonempty) :
    ∃ e, MSTUB.lightest w A = some e := by
  unfold MSTUB.lightest
  rw [dif_pos hA]
  exact ⟨_, rfl⟩

theorem lightest_empty (w : Fin m → ℝ) : MSTUB.lightest w (∅ : Finset (Fin m)) = none := by
  unfold MSTUB.lightest
  simp

/-- A minimum (or `none` for the empty set). -/
def IsMinOpt (w : Fin m → ℝ) (A : Finset (Fin m)) (o : Option (Fin m)) : Prop :=
  (o = none ∧ A = ∅) ∨ (∃ e, o = some e ∧ e ∈ A ∧ ∀ f ∈ A, w e ≤ w f)

theorem lightest_eq (w : Fin m → ℝ) (hw : Function.Injective w) {A : Finset (Fin m)}
    {o : Option (Fin m)} (h : IsMinOpt w A o) : MSTUB.lightest w A = o := by
  rcases h with ⟨rfl, rfl⟩ | ⟨e, rfl, he, hmin⟩
  · exact lightest_empty w
  · obtain ⟨e', h'⟩ := lightest_some w A ⟨e, he⟩
    rw [h']
    congr 1
    exact hw (le_antisymm (lightest_min w h' e he) (hmin e' (lightest_mem w h')))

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
    exact conn_trans h1 (conn_symm h2)
  · intro h
    have hp : (fun x => MSTUB.Conn ends S u x) = (fun x => MSTUB.Conn ends S v x) := by
      funext x
      exact propext ⟨fun hx => conn_trans (conn_symm h) hx, fun hx => conn_trans h hx⟩
    unfold rep
    rw [hp]

/-- Offer edge `e` to the running minimum stored under key `k` (at most one comparison). -/
noncomputable def upd (b : Fin n → Option (Fin m)) (k : Fin n) (e : Fin m) :
    MSTUB.DTree m (Fin n → Option (Fin m)) :=
  match b k with
  | none => .leaf (Function.update b k (some e))
  | some f => .cmp e f (.leaf (Function.update b k (some e))) (.leaf b)

theorem upd_cost (w : Fin m → ℝ) (b : Fin n → Option (Fin m)) (k : Fin n) (e : Fin m) :
    (upd b k e).cost w ≤ 1 := by
  unfold upd
  split
  · simp
  · simp only [MSTUB.DTree.cost]
    split <;> simp

theorem upd_other (w : Fin m → ℝ) (b : Fin n → Option (Fin m)) (k k' : Fin n) (e : Fin m)
    (hk : k' ≠ k) : (upd b k e).eval w k' = b k' := by
  unfold upd
  split
  · simp [Function.update_of_ne hk]
  · simp only [MSTUB.DTree.eval]
    split <;> simp [Function.update_of_ne hk]

theorem upd_spec (w : Fin m → ℝ) (b : Fin n → Option (Fin m)) (k : Fin n) (e : Fin m)
    (A : Finset (Fin m)) (h : IsMinOpt w A (b k)) :
    IsMinOpt w (insert e A) ((upd b k e).eval w k) := by
  unfold upd
  split
  · next hb =>
    simp only [MSTUB.DTree.eval_leaf, Function.update_self]
    rcases h with ⟨_, rfl⟩ | ⟨f, hf, _⟩
    · right
      refine ⟨e, rfl, Finset.mem_insert_self _ _, ?_⟩
      intro f hf
      rw [Finset.mem_insert] at hf
      rcases hf with rfl | hf
      · exact le_rfl
      · simp at hf
    · rw [hb] at hf; cases hf
  · next f hb =>
    rw [hb] at h
    rcases h with ⟨h, _⟩ | ⟨f', hf', hfA, hmin⟩
    · cases h
    cases hf'
    simp only [MSTUB.DTree.eval]
    right
    split
    · next hlt =>
      refine ⟨e, by simp, Finset.mem_insert_self _ _, ?_⟩
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact le_rfl
      · exact le_trans hlt.le (hmin g hg)
    · next hge =>
      refine ⟨f, by simp [hb], Finset.mem_insert_of_mem hfA, ?_⟩
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact not_lt.mp hge
      · exact hmin g hg

/-- Offer edge `e` to both of its endpoint classes. -/
noncomputable def step (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m))
    (b : Fin n → Option (Fin m)) (e : Fin m) : MSTUB.DTree m (Fin n → Option (Fin m)) :=
  (upd b (rep ends S (ends e).1) e).bind (fun b' => upd b' (rep ends S (ends e).2) e)

noncomputable def scan (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) :
    List (Fin m) → (Fin n → Option (Fin m)) → MSTUB.DTree m (Fin n → Option (Fin m))
  | [], b => .leaf b
  | e :: l, b => (step ends S b e).bind (fun b' => scan ends S l b')

theorem scan_cost (w : Fin m → ℝ) (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m))
    (l : List (Fin m)) : ∀ b, (scan ends S l b).cost w ≤ 2 * l.length := by
  induction l with
  | nil => intro b; simp [scan]
  | cons e l ih =>
    intro b
    simp only [scan, step, MSTUB.DTree.cost_bind, MSTUB.DTree.eval_bind, List.length_cons]
    have h1 := upd_cost w b (rep ends S (ends e).1) e
    have h2 := upd_cost w ((upd b (rep ends S (ends e).1) e).eval w) (rep ends S (ends e).2) e
    have h3 := ih ((upd ((upd b (rep ends S (ends e).1) e).eval w)
      (rep ends S (ends e).2) e).eval w)
    omega

/-- Edges touching the class with key `c`. -/
def touch (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) (c : Fin n) (e : Fin m) : Prop :=
  rep ends S (ends e).1 = c ∨ rep ends S (ends e).2 = c

theorem scan_spec (w : Fin m → ℝ) (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m))
    (l : List (Fin m)) (hl : ∀ e ∈ l, rep ends S (ends e).1 ≠ rep ends S (ends e).2) :
    ∀ (A : Finset (Fin m)) (b : Fin n → Option (Fin m)),
      (∀ c, IsMinOpt w (A.filter (touch ends S c)) (b c)) →
      ∀ c, IsMinOpt w ((A ∪ l.toFinset).filter (touch ends S c)) ((scan ends S l b).eval w c) := by
  induction l with
  | nil =>
    intro A b hb c
    simpa [scan] using hb c
  | cons e l ih =>
    intro A b hb
    have hl' : ∀ e ∈ l, rep ends S (ends e).1 ≠ rep ends S (ends e).2 :=
      fun e' he' => hl e' (List.mem_cons_of_mem _ he')
    have hne := hl e List.mem_cons_self
    set k1 := rep ends S (ends e).1
    set k2 := rep ends S (ends e).2
    set b1 := (upd b k1 e).eval w
    set b2 := (upd b1 k2 e).eval w
    have hb2 : ∀ c, IsMinOpt w ((insert e A).filter (touch ends S c)) (b2 c) := by
      intro c
      by_cases hc2 : c = k2
      · subst hc2
        have hb1k2 : b1 k2 = b k2 := upd_other w b k1 k2 e (Ne.symm hne)
        have := upd_spec w b1 k2 e (A.filter (touch ends S k2)) (by rw [hb1k2]; exact hb k2)
        rw [Finset.filter_insert, if_pos (show touch ends S k2 e from Or.inr rfl)]
        exact this
      by_cases hc1 : c = k1
      · subst hc1
        have hb2k1 : b2 k1 = b1 k1 := upd_other w b1 k2 k1 e hne
        rw [hb2k1, Finset.filter_insert, if_pos (show touch ends S k1 e from Or.inl rfl)]
        exact upd_spec w b k1 e _ (hb k1)
      · have hb2c : b2 c = b c := by
          show (upd b1 k2 e).eval w c = b c
          rw [upd_other w b1 k2 c e hc2]
          show (upd b k1 e).eval w c = b c
          rw [upd_other w b k1 c e hc1]
        have hnt : ¬ touch ends S c e := by
          rintro (h | h)
          · exact hc1 h.symm
          · exact hc2 h.symm
        rw [hb2c, Finset.filter_insert, if_neg hnt]
        exact hb c
    have := ih hl' (insert e A) b2 hb2
    intro c
    simp only [scan, step, MSTUB.DTree.eval_bind]
    have hset : (A ∪ (e :: l).toFinset) = (insert e A ∪ l.toFinset) := by
      ext x; simp [or_left_comm]
    rw [hset]
    exact this c

/-- The cross edges of `S` inside `F`. -/
noncomputable def cross (ends : Fin m → Fin n × Fin n) (F S : Finset (Fin m)) : Finset (Fin m) :=
  F.filter (fun e => ¬ MSTUB.Conn ends S (ends e).1 (ends e).2)

/-- One Borůvka phase. -/
noncomputable def phase (ends : Fin m → Fin n × Fin n) (F S : Finset (Fin m)) :
    MSTUB.DTree m (Fin n → Option (Fin m)) :=
  (scan ends S (cross ends F S).toList (fun _ => none)).bind
    (fun b => .leaf (fun u => b (rep ends S u)))

theorem phase_cost (w : Fin m → ℝ) (ends : Fin m → Fin n × Fin n) (F S : Finset (Fin m)) :
    (phase ends F S).cost w ≤ 2 * (cross ends F S).card := by
  unfold phase
  rw [MSTUB.DTree.cost_bind, MSTUB.DTree.cost_leaf, add_zero]
  have := scan_cost w ends S (cross ends F S).toList (fun _ => none)
  rwa [Finset.length_toList] at this

theorem phase_eval (w : Fin m → ℝ) (hw : Function.Injective w) (ends : Fin m → Fin n × Fin n)
    (F S : Finset (Fin m)) :
    (phase ends F S).eval w = fun u => MSTUB.lightest w (MSTUB.leaving ends F S u) := by
  unfold phase
  rw [MSTUB.DTree.eval_bind, MSTUB.DTree.eval_leaf]
  funext u
  have hl : ∀ e ∈ (cross ends F S).toList, rep ends S (ends e).1 ≠ rep ends S (ends e).2 := by
    intro e he h
    rw [Finset.mem_toList] at he
    exact (Finset.mem_filter.mp he).2 ((rep_eq_iff ends S _ _).mp h)
  have h0 : ∀ c, IsMinOpt w ((∅ : Finset (Fin m)).filter (touch ends S c))
      ((fun _ => (none : Option (Fin m))) c) := fun c => Or.inl ⟨rfl, by simp⟩
  have := scan_spec w ends S _ hl ∅ _ h0 (rep ends S u)
  rw [← lightest_eq w hw this]
  congr 1
  ext e
  simp only [Finset.empty_union, Finset.mem_filter, List.mem_toFinset, Finset.mem_toList, cross,
    MSTUB.leaving, touch]
  rw [rep_eq_iff, rep_eq_iff]
  constructor
  · rintro ⟨⟨hF, hn⟩, h | h⟩
    · exact ⟨hF, hn, Or.inl (conn_symm h)⟩
    · exact ⟨hF, hn, Or.inr (conn_symm h)⟩
  · rintro ⟨hF, hn, h | h⟩
    · exact ⟨⟨hF, hn⟩, Or.inl (conn_symm h)⟩
    · exact ⟨⟨hF, hn⟩, Or.inr (conn_symm h)⟩

/-- `t` phases starting from the contracted set `S`. -/
noncomputable def go (ends : Fin m → Fin n × Fin n) (F : Finset (Fin m)) :
    ℕ → Finset (Fin m) → MSTUB.DTree m (ℕ → Fin n → Option (Fin m))
  | 0, _ => .leaf (fun _ _ => none)
  | t + 1, S => (phase ends F S).bind (fun sel =>
      (go ends F t (S ∪ Finset.univ.filter (fun e => ∃ u, sel u = some e))).bind
        (fun rest => .leaf (fun j => if j = 0 then sel else rest (j - 1))))

theorem bseq_succ (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ) (F : Finset (Fin m)) (j : ℕ) :
    MSTUB.bseq ends w F j ∪ Finset.univ.filter
      (fun e => ∃ u, MSTUB.lightest w (MSTUB.leaving ends F (MSTUB.bseq ends w F j) u) = some e)
      = MSTUB.bseq ends w F (j + 1) := by
  show _ = MSTUB.bseq ends w F j ∪ _
  congr 1

theorem go_eval (w : Fin m → ℝ) (hw : Function.Injective w) (ends : Fin m → Fin n × Fin n)
    (F : Finset (Fin m)) (t : ℕ) : ∀ j0 : ℕ,
    (go ends F t (MSTUB.bseq ends w F j0)).eval w =
      fun i u => if i < t then MSTUB.bsel ends w F (j0 + i) u else none := by
  induction t with
  | zero => intro j0; funext i u; simp [go]
  | succ t ih =>
    intro j0
    simp only [go, MSTUB.DTree.eval_bind, MSTUB.DTree.eval_leaf]
    rw [phase_eval w hw, bseq_succ, ih (j0 + 1)]
    funext i u
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [MSTUB.bsel]
    · have hi0 : i ≠ 0 := by omega
      simp only [hi0, if_false]
      have h1 : (i - 1 < t) ↔ (i < t + 1) := by omega
      have h2 : j0 + 1 + (i - 1) = j0 + i := by omega
      rw [h2]
      by_cases h : i < t + 1
      · rw [if_pos (h1.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (h1.mp h')), if_neg h]

theorem go_cost (w : Fin m → ℝ) (hw : Function.Injective w) (ends : Fin m → Fin n × Fin n)
    (F : Finset (Fin m)) (t : ℕ) : ∀ j0 : ℕ,
    (go ends F t (MSTUB.bseq ends w F j0)).cost w ≤
      ∑ i ∈ Finset.range t, 2 * (cross ends F (MSTUB.bseq ends w F (j0 + i))).card := by
  induction t with
  | zero => intro j0; simp [go]
  | succ t ih =>
    intro j0
    simp only [go, MSTUB.DTree.cost_bind, MSTUB.DTree.eval_bind, MSTUB.DTree.cost_leaf,
      add_zero]
    rw [phase_eval w hw, bseq_succ, Finset.sum_range_succ']
    have h1 := phase_cost w ends F (MSTUB.bseq ends w F j0)
    have h2 := ih (j0 + 1)
    have h3 : ∑ i ∈ Finset.range t, 2 * (cross ends F (MSTUB.bseq ends w F (j0 + 1 + i))).card =
        ∑ i ∈ Finset.range t, 2 * (cross ends F (MSTUB.bseq ends w F (j0 + (i + 1)))).card := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show j0 + 1 + i = j0 + (i + 1) by omega]
    rw [h3] at h2
    simp only [add_zero] at h1 ⊢
    omega

theorem bseq_mono (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ) (F : Finset (Fin m))
    {i j : ℕ} (hij : i ≤ j) : MSTUB.bseq ends w F i ⊆ MSTUB.bseq ends w F j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

theorem geom (n : ℕ) (a : ℕ → ℕ) (ha : ∀ i, a i * 2 ^ i ≤ n) (N : ℕ) :
    (∑ i ∈ Finset.range N, a i) * 2 ^ N + 2 * n ≤ 2 * n * 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have := ha N
    nlinarith

end MSTUB.BTreeAux

open MSTUB.BTreeAux in
theorem CGSol.S_MSTUB_bseq_tree.solution :
    ∃ C : ℕ, ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n) (F : Finset (Fin m)),
      MSTUB.IsForest ends F →
      ∃ T : MSTUB.DTree m (ℕ → Fin n → Option (Fin m)),
        ∀ w : Fin m → ℝ, Function.Injective w →
          T.cost w ≤ C * n ∧ T.eval w = fun j u => MSTUB.bsel ends w F j u := by
  refine ⟨4, fun n m ends F hF => ⟨go ends F n ∅, fun w hw => ?_⟩⟩
  have h0 : (∅ : Finset (Fin m)) = MSTUB.bseq ends w F 0 := rfl
  obtain ⟨hsub, hsize, hfin⟩ := MSTUB.bseq_levels ends w F
  constructor
  · rw [h0]
    refine le_trans (go_cost w hw ends F n 0) ?_
    -- each phase costs at most twice the number of active classes
    set a : ℕ → ℕ := fun i => ((Finset.univ.filter (fun u : Fin n => ∃ v : Fin n,
        ¬ MSTUB.Conn ends (MSTUB.bseq ends w F i) u v ∧ MSTUB.Conn ends F u v)).image
        (fun u => (rep ends (MSTUB.bseq ends w F i) u : ℕ))).card with ha
    have hg : ∀ i, ∀ u v : Fin n, (rep ends (MSTUB.bseq ends w F i) u : ℕ) =
        rep ends (MSTUB.bseq ends w F i) v ↔ MSTUB.Conn ends (MSTUB.bseq ends w F i) u v := by
      intro i u v
      rw [Fin.val_inj]
      exact rep_eq_iff ends _ u v
    have hcross : ∀ i, (cross ends F (MSTUB.bseq ends w F i)).card ≤ a i := fun i =>
      MSTUB.forest_cross_count ends F _ _ hF (hsub i) (hg i)
    have hai : ∀ i, a i * 2 ^ i ≤ n := fun i => hsize i _ (hg i)
    have hsum : ∑ i ∈ Finset.range n, 2 * (cross ends F (MSTUB.bseq ends w F (0 + i))).card ≤
        2 * ∑ i ∈ Finset.range n, a i := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [zero_add]
      exact Nat.mul_le_mul_left 2 (hcross i)
    have hg2 := geom n a hai n
    have hpos : 0 < 2 ^ n := by positivity
    have hle : ∑ i ∈ Finset.range n, a i ≤ 2 * n := by
      by_contra hc
      push Not at hc
      have : (2 * n + 1) * 2 ^ n ≤ (∑ i ∈ Finset.range n, a i) * 2 ^ n :=
        Nat.mul_le_mul_right _ hc
      nlinarith
    omega
  · rw [h0, go_eval w hw ends F n 0]
    funext i u
    simp only [zero_add]
    split
    · rfl
    · next hi =>
      -- after `n` phases nothing leaves any component
      symm
      unfold MSTUB.bsel
      have hemp : MSTUB.leaving ends F (MSTUB.bseq ends w F i) u = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro e he
        simp only [MSTUB.leaving, Finset.mem_filter] at he
        apply he.2.1
        exact conn_mono (bseq_mono ends w F (by omega)) (hfin _ _ (conn_edge he.1))
      rw [hemp, lightest_empty]
