import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Definitions.Def_E786_DisproofDefs

open E786

/-- Greedy realisation: if every pair of `l` has enough common witnesses, we can pick
witnesses so that the numbers `x'_j t_j` are distinct and avoid `F1`, and the numbers
`x_j t_j` are distinct and avoid `F2`. -/
lemma E786.greedy_aux (A : Finset ℕ) (N : ℕ) (hpos : ∀ a ∈ A, 0 < a) (F1 F2 : Finset ℕ) :
    ∀ l : List (ℕ × ℕ),
    (∀ e ∈ l, F1.card + F2.card + 2 * l.length ≤ (witnesses A N e.1 e.2).card) →
    ∃ P Q : Finset ℕ, P ⊆ A ∧ Q ⊆ A ∧ Disjoint P F1 ∧ Disjoint Q F2 ∧
      P.card = l.length ∧ Q.card = l.length ∧
      (∏ q ∈ Q, q) * (l.map Prod.snd).prod = (∏ p ∈ P, p) * (l.map Prod.fst).prod := by
  intro l
  induction l with
  | nil =>
    intro _
    exact ⟨∅, ∅, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | cons e l ih =>
    intro h
    obtain ⟨P', Q', hPA, hQA, hP1, hQ2, hPc, hQc, hprod⟩ := ih (fun e' he' =>
      le_trans (by simp only [List.length_cons]; omega) (h e' (List.mem_cons_of_mem _ he')))
    set W := witnesses A N e.1 e.2 with hWdef
    have hW : F1.card + F2.card + 2 * (l.length + 1) ≤ W.card := by
      simpa using h e (by simp)
    -- positivity of the pair entries
    obtain ⟨t0, ht0⟩ : W.Nonempty := Finset.card_pos.mp (by omega)
    simp only [hWdef, witnesses, Finset.mem_filter] at ht0
    have he1 : 0 < e.1 := by
      have := hpos _ ht0.2.1
      exact Nat.pos_of_ne_zero (fun h0 => by simp [h0] at this)
    have he2 : 0 < e.2 := by
      have := hpos _ ht0.2.2
      exact Nat.pos_of_ne_zero (fun h0 => by simp [h0] at this)
    set B1 := W.filter (fun t => e.2 * t ∈ F1 ∪ P')
    set B2 := W.filter (fun t => e.1 * t ∈ F2 ∪ Q')
    have hB1 : B1.card ≤ F1.card + l.length := by
      calc B1.card ≤ (F1 ∪ P').card := by
            apply Finset.card_le_card_of_injOn (fun t => e.2 * t)
            · intro t ht
              simp only [B1, Finset.coe_filter, Set.mem_ofPred_eq] at ht
              exact ht.2
            · intro a _ b _ hab
              exact Nat.eq_of_mul_eq_mul_left he2 hab
        _ ≤ F1.card + P'.card := Finset.card_union_le _ _
        _ = F1.card + l.length := by rw [hPc]
    have hB2 : B2.card ≤ F2.card + l.length := by
      calc B2.card ≤ (F2 ∪ Q').card := by
            apply Finset.card_le_card_of_injOn (fun t => e.1 * t)
            · intro t ht
              simp only [B2, Finset.coe_filter, Set.mem_ofPred_eq] at ht
              exact ht.2
            · intro a _ b _ hab
              exact Nat.eq_of_mul_eq_mul_left he1 hab
        _ ≤ F2.card + Q'.card := Finset.card_union_le _ _
        _ = F2.card + l.length := by rw [hQc]
    have hlt : (B1 ∪ B2).card < W.card :=
      lt_of_le_of_lt (Finset.card_union_le _ _) (by omega)
    obtain ⟨t, htW, htB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have htW' := htW
    simp only [hWdef, witnesses, Finset.mem_filter] at htW'
    have hn1 : e.2 * t ∉ F1 ∪ P' := by
      intro hc; apply htB; simp only [Finset.mem_union, B1, Finset.mem_filter]
      exact Or.inl ⟨htW, Finset.mem_union.mp hc⟩
    have hn2 : e.1 * t ∉ F2 ∪ Q' := by
      intro hc; apply htB; simp only [Finset.mem_union, B2, Finset.mem_filter]
      exact Or.inr ⟨htW, Finset.mem_union.mp hc⟩
    simp only [Finset.mem_union, not_or] at hn1 hn2
    refine ⟨insert (e.2 * t) P', insert (e.1 * t) Q', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.insert_subset htW'.2.2 hPA
    · exact Finset.insert_subset htW'.2.1 hQA
    · exact Finset.disjoint_insert_left.mpr ⟨hn1.1, hP1⟩
    · exact Finset.disjoint_insert_left.mpr ⟨hn2.1, hQ2⟩
    · rw [Finset.card_insert_of_notMem hn1.2, hPc]; simp
    · rw [Finset.card_insert_of_notMem hn2.2, hQc]; simp
    · rw [Finset.prod_insert hn1.2, Finset.prod_insert hn2.2]
      simp only [List.map_cons, List.prod_cons]
      calc e.1 * t * (∏ q ∈ Q', q) * (e.2 * (l.map Prod.snd).prod)
          = e.1 * e.2 * t * ((∏ q ∈ Q', q) * (l.map Prod.snd).prod) := by ring
        _ = e.1 * e.2 * t * ((∏ p ∈ P', p) * (l.map Prod.fst).prod) := by rw [hprod]
        _ = e.2 * t * (∏ p ∈ P', p) * (e.1 * (l.map Prod.fst).prod) := by ring

lemma E786.list_prod_div (l : List (ℕ × ℕ)) :
    (l.map fun e => (e.1 : ℚ) / e.2).prod =
      ((l.map Prod.fst).prod : ℚ) / ((l.map Prod.snd).prod : ℚ) := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul, ih]
    rw [mul_div_mul_comm]

theorem CGSol.S_E786_greedy_distinct.solution (A : Finset ℕ) (N a : ℕ) (ha : a ∈ A) (l : List (ℕ × ℕ))
    (hprod : (a : ℚ) = (l.map fun e => (e.1 : ℚ) / e.2).prod)
    (hT : ∀ e ∈ l, 2 * l.length + 1 ≤ (witnesses A N e.1 e.2).card) :
    ¬ E786.Admissible A := by
  intro hadm
  have hpos := hadm.1
  obtain ⟨P, Q, hPA, hQA, hP1, _, hPc, hQc, hpq⟩ :=
    E786.greedy_aux A N hpos {a} ∅ l (fun e he => by simpa [add_comm] using hT e he)
  -- all denominators are positive
  have hX' : (l.map Prod.snd).prod ≠ 0 := by
    rw [Ne, List.prod_eq_zero_iff]
    intro hm
    obtain ⟨e, he, he0⟩ := List.mem_map.mp hm
    have hc := hT e he
    obtain ⟨t0, ht0⟩ : (witnesses A N e.1 e.2).Nonempty := Finset.card_pos.mp (by omega)
    simp only [witnesses, Finset.mem_filter] at ht0
    have := hpos _ ht0.2.2
    simp [he0] at this
  have haP : a ∉ P := Finset.disjoint_singleton_right.mp hP1
  have key : a * (∏ p ∈ P, p) = ∏ q ∈ Q, q := by
    rw [E786.list_prod_div] at hprod
    have hX'Q : ((l.map Prod.snd).prod : ℚ) ≠ 0 := by exact_mod_cast hX'
    have h1 : (a : ℚ) * (l.map Prod.snd).prod = (l.map Prod.fst).prod := by
      rw [hprod]; field_simp
    have h2 : ((a * (∏ p ∈ P, p) : ℕ) : ℚ) * (l.map Prod.snd).prod =
        ((∏ q ∈ Q, q : ℕ) : ℚ) * (l.map Prod.snd).prod := by
      have hpq' : ((∏ q ∈ Q, q : ℕ) : ℚ) * ((l.map Prod.snd).prod : ℕ) =
          ((∏ p ∈ P, p : ℕ) : ℚ) * ((l.map Prod.fst).prod : ℕ) := by exact_mod_cast hpq
      push_cast at hpq' h1 ⊢
      rw [hpq', ← h1]; ring
    exact_mod_cast mul_right_cancel₀ hX'Q h2
  have hcard := hadm.2 (insert a P) Q (Finset.insert_subset ha hPA) hQA
    (by rw [Finset.prod_insert haP, key])
  rw [Finset.card_insert_of_notMem haP, hPc, hQc] at hcard
  omega
