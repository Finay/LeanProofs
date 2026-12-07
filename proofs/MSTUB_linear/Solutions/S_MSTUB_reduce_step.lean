import Definitions.Def_MSTUB_Defs
import Definitions.Def_MSTUB_OTreeMonad
import Definitions.Def_MSTUB_Relabel
import Definitions.Def_MSTUB_Contract
import Theorems.Thm_MSTUB_certificate
import Theorems.Thm_MSTUB_boruvka_phases
import Theorems.Thm_MSTUB_contract_msf
import Theorems.Thm_MSTUB_unsupported_tree
import Theorems.Thm_MSTUB_filter_msf
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Sort

namespace MSTUB.ReduceAux

/-- Enumerate a finset of edges, as an embedding (no proof terms in the index type). -/
noncomputable def enum {k : ℕ} (A : Finset (Fin k)) : Fin A.card ↪ Fin k :=
  A.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem enum_surj {k : ℕ} (A : Finset (Fin k)) (e : Fin k) (he : e ∈ A) : ∃ j, enum A j = e :=
  ⟨A.equivFin ⟨e, he⟩, by simp [enum]⟩

end MSTUB.ReduceAux

open MSTUB.ReduceAux in
open Classical in
theorem CGSol.S_MSTUB_reduce_step.solution : ∃ C : ℕ, ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n),
    ∃ T : MSTUB.OTree m (Finset (Fin m)), ∀ w : Fin m → ℝ, Function.Injective w →
      T.cmps w ≤ C * m ∧ 2 * T.oracleEdges w ≤ m ∧ MSTUB.IsMSF ends w (T.eval w) := by
  obtain ⟨CB, hB⟩ := MSTUB.boruvka_phases
  obtain ⟨Cε, hCε⟩ := MSTUB.certificate (1/8) (by norm_num)
  obtain ⟨CU, hU⟩ := MSTUB.unsupported_tree
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (128 * Cε ^ 2 / 9 : ℝ) ≤ 2 ^ k := by
    refine ⟨Nat.ceil (128 * Cε ^ 2 / 9), (Nat.le_ceil _).trans ?_⟩
    exact_mod_cast (Nat.lt_two_pow_self).le
  refine ⟨CB * (k + 1) + Nat.ceil Cε + 3 * CU, fun n m ends => ?_⟩
  obtain ⟨TB, hTB⟩ := hB k n m ends
  choose n' m' ends' idx hiso hcnt hmsf using
    fun S : Finset (Fin m) => MSTUB.contract_msf ends S
  choose Tc hTc using fun S : Finset (Fin m) => hCε (n' S) (m' S) (ends' S) (hiso S)
  have hU' : ∀ (S : Finset (Fin m)) (F : Finset (Fin (m' S))),
      ∃ T : MSTUB.DTree (m' S) (Finset (Fin (m' S))),
        MSTUB.IsForest (ends' S) F → ∀ w : Fin (m' S) → ℝ, Function.Injective w →
          T.cost w ≤ CU * (n' S + m' S) ∧ T.eval w = MSTUB.unsupported (ends' S) w F := by
    intro S F
    by_cases hF : MSTUB.IsForest (ends' S) F
    · obtain ⟨T, hT⟩ := hU (n' S) (m' S) (ends' S) F hF
      exact ⟨T, fun _ => hT⟩
    · exact ⟨.leaf ∅, fun h => absurd h hF⟩
  choose Tu hTu using hU'
  obtain ⟨rest, hrest⟩ : ∃ rest : Finset (Fin m) → MSTUB.OTree m (Finset (Fin m)),
      ∀ (S : Finset (Fin m)) (w : Fin m → ℝ), Function.Injective w →
        (∀ M, MSTUB.IsMSF ends w M → S ⊆ M) → MSTUB.activeCount ends S * 2 ^ k ≤ 2 * m →
        (rest S).cmps w ≤ (Nat.ceil Cε + 3 * CU) * m ∧ 2 * (rest S).oracleEdges w ≤ m ∧
          MSTUB.IsMSF ends w ((rest S).eval w) := by
    obtain ⟨fin, hfc, hfo, hfe⟩ : ∃ fin : (S : Finset (Fin m)) → Finset (Fin (m' S)) →
        MSTUB.OTree m (Finset (Fin m)),
        (∀ S A w, (fin S A).cmps w = 0) ∧ (∀ S A w, (fin S A).oracleEdges w = A.card) ∧
        (∀ S A w, (fin S A).eval w = S ∪ ((MSTUB.msfOf (fun j => ends' S (enum A j))
            ((w ∘ idx S) ∘ enum A)).map (enum A)).map (idx S)) := by
      refine ⟨fun S A => (MSTUB.OTree.callMSF (n' S) A.card (fun j => ends' S (enum A j))
          ((enum A).trans (idx S))).bind fun M => MSTUB.OTree.leaf (S ∪ (M.map (enum A)).map (idx S)),
        fun S A w => by simp, fun S A w => by simp, fun S A w => by simp; rfl⟩
    refine ⟨fun S =>
      ((Tc S).relabel (idx S)).bind fun F =>
        (MSTUB.OTree.ofDTree ((Tu S F).relabel (idx S))).bind fun U => fin S (F ∪ U),
      fun S w hw hBsub hBact => ?_⟩
    have hwi : Function.Injective (w ∘ idx S) := hw.comp (idx _).injective
    obtain ⟨hFfor, hFc, hFo⟩ := hTc S (w ∘ idx S) hwi
    obtain ⟨hUc, hUe⟩ := hTu S ((Tc S).eval (w ∘ idx S)) hFfor (w ∘ idx S) hwi
    simp only [MSTUB.OTree.eval_bind, MSTUB.OTree.eval_ofDTree, MSTUB.OTree.eval_relabel,
      MSTUB.DTree.eval_relabel, MSTUB.OTree.eval_callMSF, MSTUB.OTree.eval_leaf,
      MSTUB.OTree.cmps_bind, MSTUB.OTree.cmps_ofDTree, MSTUB.OTree.cmps_relabel,
      MSTUB.DTree.cost_relabel, MSTUB.OTree.cmps_callMSF, MSTUB.OTree.cmps_leaf,
      MSTUB.OTree.oracleEdges_bind, MSTUB.OTree.oracleEdges_ofDTree,
      MSTUB.OTree.oracleEdges_relabel, MSTUB.OTree.oracleEdges_callMSF,
      MSTUB.OTree.oracleEdges_leaf, hfc, hfo, hfe]
    generalize (Tc S).eval (w ∘ idx S) = F at hFfor hFo hUc hUe ⊢
    generalize (Tu S F).eval (w ∘ idx S) = U at hUc hUe ⊢
    subst hUe
    have hm' : m' S ≤ m := by simpa using Fintype.card_le_of_embedding (idx S)
    have hn2 : n' S * 2 ^ k ≤ 2 * m := le_trans (Nat.mul_le_mul_right _ (hcnt S)) hBact
    have hn' : n' S ≤ 2 * m := le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)) hn2
    refine ⟨?_, ?_, ?_⟩
    · -- comparisons
      have hc : (Tc S).cmps (w ∘ idx S) ≤ Nat.ceil Cε * m := by
        have h1 : ((Tc S).cmps (w ∘ idx S) : ℝ) ≤ Nat.ceil Cε * m := by
          calc ((Tc S).cmps (w ∘ idx S) : ℝ) ≤ Cε * m' S := hFc
            _ ≤ Nat.ceil Cε * m' S := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
            _ ≤ Nat.ceil Cε * m := mul_le_mul_of_nonneg_left (by exact_mod_cast hm') (by positivity)
        exact_mod_cast h1
      have hu : (Tu S F).cost (w ∘ idx S) ≤ 3 * CU * m := by
        calc _ ≤ CU * (n' S + m' S) := hUc
          _ ≤ CU * (3 * m) := Nat.mul_le_mul_left _ (by omega)
          _ = 3 * CU * m := by ring
      have : (Tc S).cmps (w ∘ idx S) + ((Tu S F).cost (w ∘ idx S) + (0 + 0))
          ≤ (Nat.ceil Cε + 3 * CU) * m := by nlinarith
      simpa using this
    · -- oracle edges
      have hA : (F ∪ MSTUB.unsupported (ends' S) (w ∘ idx S) F).card ≤
          F.card + (MSTUB.unsupported (ends' S) (w ∘ idx S) F).card := Finset.card_union_le _ _
      set O := (Tc S).oracleEdges (w ∘ idx S)
      set Uc := (MSTUB.unsupported (ends' S) (w ∘ idx S) F).card
      have hFo' : ((F.card + Uc + O : ℕ) : ℝ) ≤ 1 / 8 * (m' S : ℝ) +
          Cε * Real.sqrt ((n' S : ℝ) * (m' S : ℝ)) := hFo
      have hkey : Cε * Real.sqrt ((n' S : ℝ) * (m' S : ℝ)) ≤ 3 * m / 8 := by
        have hn2R : (n' S : ℝ) * 2 ^ k ≤ 2 * m := by exact_mod_cast hn2
        have hmR : (m' S : ℝ) ≤ m := by exact_mod_cast hm'
        have hsq : Cε ^ 2 * ((n' S : ℝ) * (m' S : ℝ)) ≤ (3 * m / 8) ^ 2 := by
          have h1 : 128 / 9 * (Cε ^ 2 * (n' S : ℝ)) ≤ 2 * m := by
            have := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) (n' S))
            nlinarith
          have h2 : Cε ^ 2 * (n' S : ℝ) ≤ 9 * m / 64 := by nlinarith
          have h3 : 0 ≤ Cε ^ 2 * (n' S : ℝ) := by positivity
          have h4 : (0 : ℝ) ≤ m' S := by positivity
          nlinarith [mul_le_mul h2 hmR h4 (by positivity : (0:ℝ) ≤ 9 * m / 64)]
        set s := Real.sqrt ((n' S : ℝ) * (m' S : ℝ))
        have hs0 : 0 ≤ s := Real.sqrt_nonneg _
        have hs2 : s ^ 2 = (n' S : ℝ) * (m' S : ℝ) := Real.sq_sqrt (by positivity)
        by_contra hcon
        push_neg at hcon
        have hm0 : (0 : ℝ) ≤ 3 * m / 8 := by positivity
        nlinarith [mul_self_le_mul_self hm0 hcon.le]
      have hmR : (m' S : ℝ) ≤ m := by exact_mod_cast hm'
      have : (2 * (O + (F ∪ MSTUB.unsupported (ends' S) (w ∘ idx S) F).card) : ℝ) ≤ m := by
        have hAR : ((F ∪ MSTUB.unsupported (ends' S) (w ∘ idx S) F).card : ℝ) ≤ F.card + Uc := by
          exact_mod_cast hA
        push_cast at hFo' ⊢
        nlinarith
      have : 2 * (O + (F ∪ MSTUB.unsupported (ends' S) (w ∘ idx S) F).card) ≤ m := by
        exact_mod_cast this
      simpa using this
    · -- correctness
      set A := F ∪ MSTUB.unsupported (ends' S) (w ∘ idx S) F
      have hidx : ∀ e, e ∈ F ∨ ¬ MSTUB.Supported (ends' S) (w ∘ idx S) F e →
          ∃ j, enum A j = e := by
        intro e he
        apply enum_surj
        rcases he with he | he
        · exact Finset.mem_union_left _ he
        · exact Finset.mem_union_right _ (by simp [MSTUB.unsupported, he])
      have h5 := MSTUB.filter_msf (ends' S) (w ∘ idx S) hwi F hFfor _ hidx
      exact hmsf S w hw hBsub _ h5
  refine ⟨(MSTUB.OTree.ofDTree TB).bind rest, fun w hw => ?_⟩
  obtain ⟨hBc, hBsub, hBact⟩ := hTB w hw
  obtain ⟨r1, r2, r3⟩ := hrest (TB.eval w) w hw hBsub hBact
  rw [MSTUB.OTree.cmps_bind, MSTUB.OTree.oracleEdges_bind, MSTUB.OTree.eval_bind,
    MSTUB.OTree.cmps_ofDTree, MSTUB.OTree.oracleEdges_ofDTree, MSTUB.OTree.eval_ofDTree]
  refine ⟨?_, by omega, r3⟩
  calc TB.cost w + (rest (TB.eval w)).cmps w ≤ CB * (k + 1) * m + (Nat.ceil Cε + 3 * CU) * m :=
        Nat.add_le_add hBc r1
    _ = (CB * (k + 1) + Nat.ceil Cε + 3 * CU) * m := by ring
