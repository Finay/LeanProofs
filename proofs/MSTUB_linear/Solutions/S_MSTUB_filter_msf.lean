import Definitions.Def_MSTUB_Defs
import Definitions.Def_MSTUB_Contract
import Theorems.Thm_MSTUB_sort_tree
import Theorems.Thm_MSTUB_kruskal_greedy
import Theorems.Thm_MSTUB_msf_of_supported
import Theorems.Thm_MSTUB_msf_threshold_conn

open Classical

namespace MSTUB.FilterAux

open MSTUB

theorem exists_msf {n m : ℕ} (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ)
    (hw : Function.Injective w) : ∃ S, IsMSF ends w S := by
  obtain ⟨C, hC⟩ := MSTUB.sort_tree
  obtain ⟨T, hT⟩ := hC m (Finset.univ : Finset (Fin m)).toList (Finset.nodup_toList _)
  obtain ⟨hperm, hsorted, -⟩ := hT w hw
  obtain ⟨kr, hkr⟩ := MSTUB.kruskal_greedy n m ends
  have h := hkr w (T.eval w) hsorted
    (fun e => Or.inl (hperm.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ e))))
  exact ⟨kr (T.eval w), MSTUB.msf_of_supported ends w _ h.1 h.2⟩

theorem msfOf_spec {n m : ℕ} (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ)
    (hw : Function.Injective w) : IsMSF ends w (msfOf ends w) := by
  have h := exists_msf ends w hw
  unfold msfOf
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem adj_map {n m k : ℕ} (ends : Fin m → Fin n × Fin n) (idx : Fin k ↪ Fin m)
    (B : Finset (Fin k)) : Adj ends (B.map idx) = Adj (fun j => ends (idx j)) B := by
  funext u v
  simp only [Adj, Finset.mem_map]
  apply propext
  constructor
  · rintro ⟨e, ⟨j, hj, rfl⟩, h⟩; exact ⟨j, hj, h⟩
  · rintro ⟨j, hj, h⟩; exact ⟨idx j, ⟨j, hj, rfl⟩, h⟩

theorem conn_map {n m k : ℕ} (ends : Fin m → Fin n × Fin n) (idx : Fin k ↪ Fin m)
    (B : Finset (Fin k)) : Conn ends (B.map idx) = Conn (fun j => ends (idx j)) B := by
  unfold Conn; rw [adj_map]

theorem conn_mono {n m : ℕ} (ends : Fin m → Fin n × Fin n) {A B : Finset (Fin m)}
    (h : A ⊆ B) {u v : Fin n} (huv : Conn ends A u v) : Conn ends B u v := by
  induction huv with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨e, he, hab⟩ := hab
    exact ih.tail ⟨e, h he, hab⟩

theorem conn_symm {n m : ℕ} (ends : Fin m → Fin n × Fin n) (A : Finset (Fin m)) {u v : Fin n}
    (h : Conn ends A u v) : Conn ends A v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨e, he, hab⟩ := hab
    exact Relation.ReflTransGen.head ⟨e, he, hab.symm⟩ ih

theorem conn_lift {n m : ℕ} (ends : Fin m → Fin n × Fin n) {A B : Finset (Fin m)}
    (hAB : ∀ f ∈ A, Conn ends B (ends f).1 (ends f).2) {u v : Fin n}
    (huv : Conn ends A u v) : Conn ends B u v := by
  induction huv with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨f, hf, hfe⟩ := hab
    refine ih.trans ?_
    rcases hfe with h | h
    · have := hAB f hf; rw [h] at this; exact this
    · have := hAB f hf; rw [h] at this; exact conn_symm ends B this

end MSTUB.FilterAux

open MSTUB.FilterAux in
theorem CGSol.S_MSTUB_filter_msf.solution {n m k : ℕ} (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ)
    (hw : Function.Injective w) (F : Finset (Fin m)) (hF : MSTUB.IsForest ends F)
    (idx : Fin k ↪ Fin m)
    (hidx : ∀ e, e ∈ F ∨ ¬ MSTUB.Supported ends w F e → ∃ j, idx j = e) :
    MSTUB.IsMSF ends w ((MSTUB.msfOf (fun j => ends (idx j)) (w ∘ idx)).map idx) := by
  have hwi : Function.Injective (w ∘ idx) := hw.comp idx.injective
  set M := MSTUB.msfOf (fun j => ends (idx j)) (w ∘ idx)
  have hM : MSTUB.IsMSF (fun j => ends (idx j)) (w ∘ idx) M := msfOf_spec _ _ hwi
  -- edges in the range of idx are supported by M.map idx
  have hrange : ∀ j, MSTUB.Supported ends w (M.map idx) (idx j) := by
    intro j
    have hc : MSTUB.Conn (fun j => ends (idx j))
        (Finset.univ.filter (fun i => (w ∘ idx) i ≤ w (idx j)))
        (ends (idx j)).1 (ends (idx j)).2 :=
      Relation.ReflTransGen.single ⟨j, by simp, Or.inl rfl⟩
    have := MSTUB.msf_threshold_conn _ _ hwi M hM (w (idx j)) _ _ hc
    unfold MSTUB.Supported
    rw [Finset.filter_map, conn_map]
    exact this
  apply MSTUB.msf_of_supported
  · -- forest
    intro e he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 he
    obtain ⟨h1, h2⟩ := hM.1.1 j hj
    refine ⟨h1, ?_⟩
    rw [← Finset.map_erase, conn_map]
    exact h2
  · -- every edge supported
    intro e
    by_cases hr : ∃ j, idx j = e
    · obtain ⟨j, rfl⟩ := hr; exact hrange j
    · have hsup : MSTUB.Supported ends w F e := by
        by_contra hns; exact hr (hidx e (Or.inr hns))
      unfold MSTUB.Supported at hsup ⊢
      refine conn_lift ends (fun f hf => ?_) hsup
      obtain ⟨hfF, hfw⟩ := Finset.mem_filter.1 hf
      obtain ⟨j, rfl⟩ := hidx f (Or.inl hfF)
      have := hrange j
      unfold MSTUB.Supported at this
      exact conn_mono ends (fun x hx => by
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2 ⟨hx1, le_trans hx2 hfw⟩) this
