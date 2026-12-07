import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.Def_MSTUB_OTreeMonad
import Theorems.Thm_MSTUB_cert_level
import Theorems.Thm_MSTUB_msf_threshold_conn

namespace MSTUB.CertSketch

open Classical

/-! ### A forest has at most `n` edges (after agent-1's helper in pref_patterns) -/

section forest

variable {n m : ℕ} (ends : Fin m → Fin n × Fin n)

theorem adj_symm {S : Finset (Fin m)} {u v : Fin n} (h : MSTUB.Adj ends S u v) :
    MSTUB.Adj ends S v u := by
  obtain ⟨e, he, h1 | h1⟩ := h
  · exact ⟨e, he, Or.inr h1⟩
  · exact ⟨e, he, Or.inl h1⟩

theorem conn_symm {S : Finset (Fin m)} {u v : Fin n} (h : MSTUB.Conn ends S u v) :
    MSTUB.Conn ends S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih => exact Relation.ReflTransGen.head (adj_symm ends hxy) ih

theorem conn_mono {A B : Finset (Fin m)} (hAB : A ⊆ B) {u v : Fin n}
    (h : MSTUB.Conn ends A u v) : MSTUB.Conn ends B u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih =>
    obtain ⟨e, he, h⟩ := hxy
    exact ih.tail ⟨e, hAB he, h⟩

theorem conn_edge {S : Finset (Fin m)} {e : Fin m} (he : e ∈ S) :
    MSTUB.Conn ends S (ends e).1 (ends e).2 :=
  Relation.ReflTransGen.single ⟨e, he, Or.inl rfl⟩

/-- Vertices that are the least element of their `S`-component. -/
noncomputable def minSet (S : Finset (Fin m)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => ∀ u, MSTUB.Conn ends S v u → v ≤ u)

theorem forest_card_add (F : Finset (Fin m)) :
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

theorem forest_card (F : Finset (Fin m)) (hF : MSTUB.IsForest ends F) : F.card ≤ n :=
  le_trans (Nat.le_add_right _ _) (forest_card_add ends F hF)

/-- Without isolated vertices, `n ≤ 2m`. -/
theorem card_le_two_mul (hiso : ∀ v : Fin n, ∃ e, (ends e).1 = v ∨ (ends e).2 = v) :
    n ≤ 2 * m := by
  have key : ∀ v : Fin n, ∃ p : Fin m × Bool,
      (if p.2 then (ends p.1).1 else (ends p.1).2) = v := by
    intro v
    obtain ⟨e, h | h⟩ := hiso v
    · exact ⟨(e, true), by simpa using h⟩
    · exact ⟨(e, false), by simpa using h⟩
  choose f hf using key
  have hinj : Function.Injective f := by
    intro u v huv
    rw [← hf u, ← hf v, huv]
  have := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at this
  omega

end forest

/-! ### The depth weights -/

theorem exp_third_le : Real.exp (1 / 3) ≤ 3 / 2 := by
  by_contra h
  replace h := not_le.mp h
  have h3 : (3 / 2 : ℝ) ^ 3 < Real.exp (1 / 3) ^ 3 :=
    pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  rw [← Real.exp_nat_mul] at h3
  have he := Real.exp_one_lt_d9
  norm_num at h3 he
  linarith

theorem pow_ratio (a : ℕ) (X : ℝ) (hX1 : 1 ≤ X) (hX : 3 * (a : ℝ) ≤ X) :
    (X + 1) ^ a ≤ 3 / 2 * X ^ a := by
  have hX0 : 0 < X := by linarith
  have h1 : X + 1 = X * (1 + 1 / X) := by field_simp
  rw [h1, mul_pow]
  have h2 : (1 + 1 / X) ^ a ≤ Real.exp (1 / X) ^ a := by
    apply pow_le_pow_left₀ (by positivity)
    have := Real.add_one_le_exp (1 / X)
    linarith
  rw [← Real.exp_nat_mul] at h2
  have h3 : Real.exp ((a : ℝ) * (1 / X)) ≤ Real.exp (1 / 3) := by
    apply Real.exp_le_exp.2
    rw [mul_one_div, div_le_div_iff₀ hX0 (by norm_num)]
    linarith
  have h4 := h2.trans (h3.trans exp_third_le)
  have hXa : 0 ≤ X ^ a := by positivity
  nlinarith

/-! ### All levels, by strong induction on the number of vertices -/

theorem all_levels {m : ℕ} (A : ℝ) (B g : ℕ → ℝ)
    (step : ∀ d : ℕ, 1 ≤ d → ∀ I : MSTUB.CertInst m, (∀ e, (I.record e).length ≤ 2 * (d - 1)) →
      (∀ I' : MSTUB.CertInst m, I'.p < I.p → (∀ e, (I'.record e).length ≤ 2 * d) →
        ∃ T' : MSTUB.OTree m (Finset (Fin I'.k) × Finset (Fin I'.k) × (Fin I'.k → ℕ)),
          MSTUB.CertSpecP A B g (d + 1) I' T') →
      ∃ T : MSTUB.OTree m (Finset (Fin I.k) × Finset (Fin I.k) × (Fin I.k → ℕ)),
        MSTUB.CertSpecP A B g d I T) :
    ∀ P : ℕ, ∀ d : ℕ, 1 ≤ d → ∀ I : MSTUB.CertInst m, I.p = P →
      (∀ e, (I.record e).length ≤ 2 * (d - 1)) →
      ∃ T : MSTUB.OTree m (Finset (Fin I.k) × Finset (Fin I.k) × (Fin I.k → ℕ)),
        MSTUB.CertSpecP A B g d I T := by
  intro P
  induction P using Nat.strong_induction_on with
  | _ P ih =>
    intro d hd I hI hrec
    refine step d hd I hrec (fun I' hlt hrec' => ?_)
    exact ih I'.p (hI ▸ hlt) (d + 1) (by omega) I' rfl (by simpa using hrec')

end MSTUB.CertSketch

open MSTUB.CertSketch in
theorem CGSol.S_MSTUB_certificate.solution :
    ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n),
      (∀ v : Fin n, ∃ e, (ends e).1 = v ∨ (ends e).2 = v) →
      ∃ T : MSTUB.OTree m (Finset (Fin m)),
        ∀ w : Fin m → ℝ, Function.Injective w →
          MSTUB.IsForest ends (T.eval w) ∧
          (T.cmps w : ℝ) ≤ Cε * m ∧
          (((T.eval w).card + (MSTUB.unsupported ends w (T.eval w)).card + T.oracleEdges w : ℕ) : ℝ)
            ≤ ε * m + Cε * Real.sqrt (n * m) := by
  intro ε hε
  obtain ⟨A, a, c, hA, hstep⟩ := MSTUB.cert_level
  -- parameters: γ ≥ 256/ε, g d = 128/(γ d), B d = 4cγ^a (d + 3a)^a
  set γ : ℕ := ⌈256 / ε⌉₊ + 1 with hγdef
  have hγ1 : 1 ≤ γ := by omega
  have hγpos : (0 : ℝ) < γ := by exact_mod_cast hγ1
  have hγε : 256 / ε ≤ (γ : ℝ) := by
    have := Nat.le_ceil (256 / ε)
    rw [hγdef]; push_cast; linarith
  set K : ℝ := 4 * c * (γ : ℝ) ^ a with hK
  have hK0 : 0 ≤ K := by positivity
  let B : ℕ → ℝ := fun d => K * ((d : ℝ) + 3 * a) ^ a
  let g : ℕ → ℝ := fun d => 128 / ((γ : ℝ) * d)
  have hB0 : ∀ d, 0 ≤ B d := fun d => by positivity
  have hg0 : ∀ d, 0 ≤ g d := fun d => by positivity
  have hBrec : ∀ d : ℕ, 1 ≤ d → (c : ℝ) * ((γ : ℝ) * d) ^ a + B (d + 1) / 2 ≤ B d := by
    intro d hd
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hX1 : (1 : ℝ) ≤ (d : ℝ) + 3 * a := by
      linarith [show (0:ℝ) ≤ 3 * a by positivity]
    have hr := pow_ratio a ((d : ℝ) + 3 * a) (by linarith [show (0:ℝ) ≤ 3 * a by positivity])
      (by linarith)
    have hdX : ((d : ℝ)) ^ a ≤ ((d : ℝ) + 3 * a) ^ a :=
      pow_le_pow_left₀ (by positivity) (by linarith [show (0:ℝ) ≤ 3 * a by positivity]) a
    simp only [B]
    push_cast
    rw [show (d : ℝ) + 1 + 3 * a = (d + 3 * a) + 1 by ring, mul_pow, hK]
    have hc : (0 : ℝ) ≤ c := by positivity
    have hγa : (0 : ℝ) ≤ (γ : ℝ) ^ a := by positivity
    have := mul_le_mul_of_nonneg_left hdX (mul_nonneg hc hγa)
    have := mul_le_mul_of_nonneg_left hr (mul_nonneg hc hγa)
    nlinarith
  have hgrec : ∀ d : ℕ, 1 ≤ d → 64 / ((γ : ℝ) * (d : ℝ) ^ 2) + g (d + 1) ≤ g d := by
    intro d hd
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    simp only [g]
    push_cast
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    have hγd : 0 ≤ (γ : ℝ) * d := by positivity
    have : (0:ℝ) ≤ (γ : ℝ) ^ 2 * d ^ 2 * (d - 1) := by
      have : (0:ℝ) ≤ d - 1 := by linarith
      positivity
    nlinarith [this]
  refine ⟨A + 6 * B 1 + g 1 + 2, ?_⟩
  intro n m ends hiso
  have hall := all_levels (m := m) A B g
    (fun d hd I hrec hch => hstep γ hγ1 B g hB0 hg0 hBrec hgrec m d hd I hrec hch)
  let I : MSTUB.CertInst m :=
    { p := n, k := m, ends := ends, lab := Function.Embedding.refl _, record := fun _ => [] }
  obtain ⟨T0, hT0⟩ := hall n 1 le_rfl I rfl (by intro e; simp [I])
  refine ⟨T0.bind (fun x => MSTUB.OTree.leaf x.1), ?_⟩
  intro w hw
  obtain ⟨hF, -, hR, hU, hC, hO⟩ := hT0 w hw
  have hR0 : (T0.eval w).2.1 = ∅ := by
    ext e
    simp only [Finset.notMem_empty, iff_false]
    intro he
    exact (hR e he).1 (by intro s hs; simp [I] at hs)
  simp only [MSTUB.OTree.eval_bind, MSTUB.OTree.cmps_bind, MSTUB.OTree.oracleEdges_bind,
    MSTUB.OTree.eval_leaf, MSTUB.OTree.cmps_leaf, MSTUB.OTree.oracleEdges_leaf, add_zero]
  rw [hR0] at hU hC
  simp only [Finset.sdiff_empty, Finset.sum_empty, mul_zero, add_zero] at hU hC
  change ((MSTUB.unsupported ends w (T0.eval w).1).card : ℝ) ≤ B 1 * I.size + g 1 * m at hU
  change (T0.cmps w : ℝ) ≤ A * m + B 1 * I.size + g 1 * m at hC
  change (T0.oracleEdges w : ℝ) ≤ B 1 * I.size + g 1 * m at hO
  have hFc : ((T0.eval w).1.card : ℝ) ≤ n := by exact_mod_cast forest_card ends _ hF
  have hnm : (n : ℝ) ≤ 2 * m := by exact_mod_cast card_le_two_mul ends hiso
  set s := Real.sqrt (n * m) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = n * m := Real.sq_sqrt (by positivity)
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hn2s : (n : ℝ) ≤ 2 * s := by nlinarith
  have hs2m : s ≤ 2 * m := by nlinarith
  have hsize : I.size = n + s := by
    simp only [MSTUB.CertInst.size, I, hs]
    rw [mul_comm]
  have hB1 := hB0 1
  have hg1 := hg0 1
  have hg1ε : 2 * g 1 ≤ ε := by
    simp only [g]
    push_cast
    rw [mul_one, ← mul_div_assoc, div_le_iff₀ hγpos]
    rw [div_le_iff₀ hε] at hγε
    linarith
  rw [hsize] at hU hC hO
  refine ⟨hF, ?_, ?_⟩
  · nlinarith
  · push_cast
    nlinarith
