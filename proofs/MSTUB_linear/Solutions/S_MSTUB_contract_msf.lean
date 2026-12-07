import Definitions.Def_MSTUB_Defs
import Definitions.Def_MSTUB_Contract
import Theorems.Thm_MSTUB_sort_tree
import Theorems.Thm_MSTUB_kruskal_greedy
import Theorems.Thm_MSTUB_msf_of_supported
import Theorems.Thm_MSTUB_msf_threshold_conn
import Theorems.Thm_MSTUB_msf_unique

open Classical

namespace MSTUB.ContractAux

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

theorem conn_edge {n m : ℕ} (ends : Fin m → Fin n × Fin n) {A : Finset (Fin m)} {e : Fin m}
    (he : e ∈ A) : Conn ends A (ends e).1 (ends e).2 :=
  Relation.ReflTransGen.single ⟨e, he, Or.inl rfl⟩

/-- Enumerate a finset of edges, as an embedding. -/
noncomputable def enum {k : ℕ} (A : Finset (Fin k)) : Fin A.card ↪ Fin k :=
  A.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem enum_mem {k : ℕ} (A : Finset (Fin k)) (j : Fin A.card) : enum A j ∈ A :=
  (A.equivFin.symm j).2

theorem enum_surj {k : ℕ} (A : Finset (Fin k)) (e : Fin k) (he : e ∈ A) : ∃ j, enum A j = e :=
  ⟨A.equivFin ⟨e, he⟩, by simp [enum]⟩

variable {n m : ℕ} (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m))

noncomputable def cls (v : Fin n) : Finset (Fin n) := Finset.univ.filter (Conn ends S v)

noncomputable def Vs : Finset (Fin n) :=
  (crossEdges ends S).biUnion (fun e => {(ends e).1, (ends e).2})

noncomputable def Cl : Finset (Finset (Fin n)) := (Vs ends S).image (cls ends S)

noncomputable def θ (v : Fin n) (h : cls ends S v ∈ Cl ends S) : Fin (Cl ends S).card :=
  (Cl ends S).equivFin ⟨cls ends S v, h⟩

theorem cls_eq_iff (u v : Fin n) : cls ends S u = cls ends S v ↔ Conn ends S u v := by
  constructor
  · intro h
    have : v ∈ cls ends S v := by simp [cls]; exact Relation.ReflTransGen.refl
    rw [← h] at this; simpa [cls] using this
  · intro h
    ext x; simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hux => (conn_symm ends S h).trans hux, fun hvx => h.trans hvx⟩

theorem θ_eq_iff (u v : Fin n) (hu : cls ends S u ∈ Cl ends S) (hv : cls ends S v ∈ Cl ends S) :
    θ ends S u hu = θ ends S v hv ↔ Conn ends S u v := by
  rw [← cls_eq_iff]
  unfold θ
  rw [(Cl ends S).equivFin.apply_eq_iff_eq, Subtype.mk.injEq]

theorem θ_congr {u v : Fin n} (huv : u = v) (hu : cls ends S u ∈ Cl ends S)
    (hv : cls ends S v ∈ Cl ends S) : θ ends S u hu = θ ends S v hv := by
  subst huv; rfl

theorem mem_Cl_of_cross {e : Fin m} (he : e ∈ MSTUB.crossEdges ends S) :
    cls ends S (ends e).1 ∈ Cl ends S ∧ cls ends S (ends e).2 ∈ Cl ends S := by
  constructor <;>
  exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨e, he, by simp⟩)

noncomputable abbrev X : Finset (Fin m) := crossEdges ends S

noncomputable def idx : Fin (X ends S).card ↪ Fin m := enum (X ends S)

noncomputable def ends' (j : Fin (X ends S).card) : Fin (Cl ends S).card × Fin (Cl ends S).card :=
  (θ ends S _ (mem_Cl_of_cross ends S (enum_mem _ j)).1,
   θ ends S _ (mem_Cl_of_cross ends S (enum_mem _ j)).2)

theorem cross_not_conn {e : Fin m} (he : e ∈ MSTUB.crossEdges ends S) :
    ¬ Conn ends S (ends e).1 (ends e).2 := by
  simpa [crossEdges] using he

/-- Lifting a connection in `G'` to `G`. -/
theorem lift (B : Finset (Fin (X ends S).card)) (u : Fin n) (hu : cls ends S u ∈ Cl ends S)
    (y : Fin (Cl ends S).card) (hxy : Conn (ends' ends S) B (θ ends S u hu) y) :
    ∀ v (hv : cls ends S v ∈ Cl ends S), θ ends S v hv = y →
      Conn ends (S ∪ B.map (idx ends S)) u v := by
  induction hxy with
  | refl =>
    intro v hv hvy
    exact conn_mono ends Finset.subset_union_left ((θ_eq_iff ends S u v hu hv).1 hvy.symm)
  | @tail z y _ hzy ih =>
    intro v hv hvy
    obtain ⟨j, hj, hjz⟩ := hzy
    have hX := enum_mem (X ends S) j
    obtain ⟨h1, h2⟩ := mem_Cl_of_cross ends S hX
    have hedge : Conn ends (S ∪ B.map (idx ends S)) (ends (idx ends S j)).1 (ends (idx ends S j)).2 :=
      conn_edge ends (Finset.mem_union_right _ (Finset.mem_map_of_mem _ hj))
    rcases hjz with h | h
    · simp only [ends', Prod.mk.injEq] at h
      have hA := ih _ h1 h.1
      have hB : Conn ends S (ends (idx ends S j)).2 v :=
        (θ_eq_iff ends S _ _ h2 hv).1 (h.2.trans hvy.symm)
      exact (hA.trans hedge).trans (conn_mono ends Finset.subset_union_left hB)
    · simp only [ends', Prod.mk.injEq] at h
      have hA := ih _ h2 h.2
      have hB : Conn ends S (ends (idx ends S j)).1 v :=
        (θ_eq_iff ends S _ _ h1 hv).1 (h.1.trans hvy.symm)
      exact (hA.trans (conn_symm ends _ hedge)).trans (conn_mono ends Finset.subset_union_left hB)

/-- Projecting a connection in `G` (starting at an active vertex) to `G'`. -/
theorem project (A : Finset (Fin m)) (u : Fin n) (hu : cls ends S u ∈ Cl ends S) (v : Fin n)
    (huv : Conn ends A u v) : ∃ hv : cls ends S v ∈ Cl ends S,
      Conn (ends' ends S) (Finset.univ.filter (fun j => idx ends S j ∈ A))
        (θ ends S u hu) (θ ends S v hv) := by
  induction huv with
  | refl => exact ⟨hu, Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨hb, hconn⟩ := ih
    obtain ⟨e, he, hec⟩ := hbc
    by_cases hX : e ∈ MSTUB.crossEdges ends S
    · obtain ⟨j, rfl⟩ := enum_surj _ e hX
      obtain ⟨h1, h2⟩ := mem_Cl_of_cross ends S hX
      have hjA : j ∈ Finset.univ.filter (fun j => idx ends S j ∈ A) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact he
      rcases hec with h | h
      · have hc2 : (ends (enum _ j)).2 = c := congrArg Prod.snd h
        have hc : cls ends S c ∈ Cl ends S := by rw [← hc2]; exact h2
        refine ⟨hc, hconn.tail ⟨j, hjA, Or.inl ?_⟩⟩
        simp only [ends', Prod.mk.injEq]
        exact ⟨θ_congr ends S (congrArg Prod.fst h) _ _, θ_congr ends S hc2 _ _⟩
      · have hc1 : (ends (enum _ j)).1 = c := congrArg Prod.fst h
        have hc : cls ends S c ∈ Cl ends S := by rw [← hc1]; exact h1
        refine ⟨hc, hconn.tail ⟨j, hjA, Or.inr ?_⟩⟩
        simp only [ends', Prod.mk.injEq]
        exact ⟨θ_congr ends S hc1 _ _, θ_congr ends S (congrArg Prod.snd h) _ _⟩
    · have hS : Conn ends S (ends e).1 (ends e).2 := by
        by_contra hc; exact hX (by simp [crossEdges, hc])
      have hbc' : Conn ends S b c := by
        rcases hec with h | h
        · rw [h] at hS; exact hS
        · rw [h] at hS; exact conn_symm ends S hS
      have hcl : cls ends S b = cls ends S c := (cls_eq_iff ends S b c).2 hbc'
      have hc : cls ends S c ∈ Cl ends S := hcl ▸ hb
      exact ⟨hc, by rwa [(θ_eq_iff ends S b c hb hc).2 hbc'] at hconn⟩

end MSTUB.ContractAux

open MSTUB.ContractAux in
theorem CGSol.S_MSTUB_contract_msf.solution {n m : ℕ} (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) :
    ∃ (n' m' : ℕ) (ends' : Fin m' → Fin n' × Fin n') (idx : Fin m' ↪ Fin m),
      (∀ v : Fin n', ∃ e, (ends' e).1 = v ∨ (ends' e).2 = v) ∧ n' ≤ MSTUB.activeCount ends S ∧
      ∀ w : Fin m → ℝ, Function.Injective w → (∀ M, MSTUB.IsMSF ends w M → S ⊆ M) →
        ∀ F', MSTUB.IsMSF ends' (w ∘ idx) F' → MSTUB.IsMSF ends w (S ∪ F'.map idx) := by
  refine ⟨(Cl ends S).card, (X ends S).card, MSTUB.ContractAux.ends' ends S,
    MSTUB.ContractAux.idx ends S, ?_, le_of_eq rfl, ?_⟩
  · -- no isolated vertices
    intro v
    set C := (Cl ends S).equivFin.symm v with hCdef
    obtain ⟨u, hu, hcu⟩ := Finset.mem_image.1 C.2
    obtain ⟨e, he, hue⟩ := Finset.mem_biUnion.1 hu
    obtain ⟨j, rfl⟩ := enum_surj _ e he
    refine ⟨j, ?_⟩
    have key : ∀ (x : Fin n) (hx : cls ends S x ∈ Cl ends S), x = u → θ ends S x hx = v := by
      intro x hx hxu; subst hxu
      unfold θ
      rw [show (⟨cls ends S x, hx⟩ : Cl ends S) = C from Subtype.ext hcu]
      simp [hCdef]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hue
    rcases hue with h | h
    · left; exact key _ _ h.symm
    · right; exact key _ _ h.symm
  · intro w hw hS F' hF'
    obtain ⟨M, hM⟩ := exists_msf ends w hw
    have hSM := hS M hM
    set M' : Finset (Fin (X ends S).card) :=
      Finset.univ.filter (fun j => idx ends S j ∈ M) with hM'def
    have hwi : Function.Injective (w ∘ idx ends S) := hw.comp (idx ends S).injective
    have hSnc : ∀ e ∈ S, e ∉ MSTUB.crossEdges ends S :=
      fun e he hX => cross_not_conn ends S hX (conn_edge ends he)
    have hM'for : MSTUB.IsForest (MSTUB.ContractAux.ends' ends S) M' := by
      intro j hj
      have hjM : idx ends S j ∈ M := (Finset.mem_filter.1 hj).2
      have hX : idx ends S j ∈ MSTUB.crossEdges ends S := enum_mem _ j
      obtain ⟨h1, h2⟩ := mem_Cl_of_cross ends S hX
      refine ⟨?_, ?_⟩
      · intro heq
        exact cross_not_conn ends S hX ((θ_eq_iff ends S _ _ h1 h2).1 heq)
      · intro hc
        have hl := lift ends S (M'.erase j) _ h1 _ hc _ h2 rfl
        have hsub : S ∪ (M'.erase j).map (idx ends S) ⊆ M.erase (idx ends S j) := by
          intro x hx
          rcases Finset.mem_union.1 hx with hx | hx
          · exact Finset.mem_erase.2 ⟨fun h => hSnc x hx (h ▸ hX), hSM hx⟩
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
            obtain ⟨hij, hiM'⟩ := Finset.mem_erase.1 hi
            exact Finset.mem_erase.2
              ⟨fun h => hij ((idx ends S).injective h), (Finset.mem_filter.1 hiM').2⟩
        exact (hM.1.1 _ hjM).2 (conn_mono ends hsub hl)
    have hM'sup : ∀ j, MSTUB.Supported (MSTUB.ContractAux.ends' ends S) (w ∘ idx ends S) M' j := by
      intro j
      have hX : idx ends S j ∈ MSTUB.crossEdges ends S := enum_mem _ j
      obtain ⟨h1, h2⟩ := mem_Cl_of_cross ends S hX
      have hc : MSTUB.Conn ends (Finset.univ.filter (fun e => w e ≤ w (idx ends S j)))
          (ends (idx ends S j)).1 (ends (idx ends S j)).2 := conn_edge ends (by simp)
      have hcM := MSTUB.msf_threshold_conn ends w hw M hM _ _ _ hc
      obtain ⟨hv, hp⟩ := project ends S _ _ h1 _ hcM
      unfold MSTUB.Supported
      have hfil : Finset.univ.filter
          (fun i => idx ends S i ∈ M.filter (fun e => w e ≤ w (idx ends S j))) =
          M'.filter (fun i => (w ∘ idx ends S) i ≤ (w ∘ idx ends S) j) := by
        ext i; simp [hM'def]
      rw [hfil] at hp
      exact hp
    have hM'msf : MSTUB.IsMSF (MSTUB.ContractAux.ends' ends S) (w ∘ idx ends S) M' :=
      MSTUB.msf_of_supported _ _ _ hM'for hM'sup
    have hFeq : F' = M' := MSTUB.msf_unique _ _ hwi _ _ hF' hM'msf
    subst hFeq
    have hEq : S ∪ M'.map (idx ends S) = M := by
      ext e; constructor
      · intro he
        rcases Finset.mem_union.1 he with he | he
        · exact hSM he
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 he; exact (Finset.mem_filter.1 hj).2
      · intro he
        by_cases heS : e ∈ S
        · exact Finset.mem_union_left _ heS
        · have hX : e ∈ MSTUB.crossEdges ends S := by
            by_contra hX
            have hc : MSTUB.Conn ends S (ends e).1 (ends e).2 := by
              by_contra hc; exact hX (by simp [MSTUB.crossEdges, hc])
            have hsub : S ⊆ M.erase e :=
              fun x hx => Finset.mem_erase.2 ⟨fun h => heS (h ▸ hx), hSM hx⟩
            exact (hM.1.1 e he).2 (conn_mono ends hsub hc)
          obtain ⟨j, rfl⟩ := enum_surj _ e hX
          exact Finset.mem_union_right _
            (Finset.mem_map.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩, rfl⟩)
    rw [hEq]; exact hM
