import Definitions.Def_MSTUB_Defs
import Definitions.Def_MSTUB_Contract
import Definitions.Def_MSTUB_OTreeMonad
import Theorems.Thm_MSTUB_komlos

open Classical

namespace MSTUB.UnsupAux

variable {n m : ℕ}

theorem adj_symm {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} {u v : Fin n}
    (h : MSTUB.Adj ends S u v) : MSTUB.Adj ends S v u := by
  obtain ⟨e, he, h1 | h1⟩ := h
  · exact ⟨e, he, Or.inr h1⟩
  · exact ⟨e, he, Or.inl h1⟩

theorem conn_symm {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} {u v : Fin n}
    (h : MSTUB.Conn ends S u v) : MSTUB.Conn ends S v u := by
  unfold MSTUB.Conn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.head (adj_symm hst) ih

theorem conn_mono {ends : Fin m → Fin n × Fin n} {S T : Finset (Fin m)} (hST : S ⊆ T)
    {u v : Fin n} (h : MSTUB.Conn ends S u v) : MSTUB.Conn ends T u v := by
  unfold MSTUB.Conn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨e, he, h1⟩ := hst
    exact Relation.ReflTransGen.tail ih ⟨e, hST he, h1⟩

theorem conn_trans {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} {u v x : Fin n}
    (h1 : MSTUB.Conn ends S u v) (h2 : MSTUB.Conn ends S v x) : MSTUB.Conn ends S u x :=
  Relation.ReflTransGen.trans h1 h2

theorem conn_insert {ends : Fin m → Fin n × Fin n} {R : Finset (Fin m)} {g : Fin m}
    {x y : Fin n} (h : MSTUB.Conn ends (insert g R) x y) :
    MSTUB.Conn ends R x y ∨
      (MSTUB.Conn ends R x (ends g).1 ∧ MSTUB.Conn ends R (ends g).2 y) ∨
      (MSTUB.Conn ends R x (ends g).2 ∧ MSTUB.Conn ends R (ends g).1 y) := by
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail z y _ hzy ih =>
    obtain ⟨e, he, hez⟩ := hzy
    rcases Finset.mem_insert.1 he with rfl | heR
    · rcases hez with h1 | h1
      · have hp : (ends e).1 = z := by rw [h1]
        have hq : (ends e).2 = y := by rw [h1]
        rw [hp, hq]
        rw [hp] at ih; rw [hq] at ih
        rcases ih with h | ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact Or.inr (Or.inl ⟨h, Relation.ReflTransGen.refl⟩)
        · exact Or.inl (conn_trans h2 (conn_symm h3))
        · exact Or.inl h2
      · have hp : (ends e).1 = y := by rw [h1]
        have hq : (ends e).2 = z := by rw [h1]
        rw [hp, hq]
        rw [hp] at ih; rw [hq] at ih
        rcases ih with h | ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact Or.inr (Or.inr ⟨h, Relation.ReflTransGen.refl⟩)
        · exact Or.inl h2
        · exact Or.inl (conn_trans h2 (conn_symm h3))
    · have hst : MSTUB.Conn ends R z y := Relation.ReflTransGen.single ⟨e, heR, hez⟩
      rcases ih with h | ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact Or.inl (conn_trans h hst)
      · exact Or.inr (Or.inl ⟨h2, conn_trans h3 hst⟩)
      · exact Or.inr (Or.inr ⟨h2, conn_trans h3 hst⟩)

/-- In a forest `F`, an edge `f` separating `a, b` inside a subset `X ⊆ F` (which
connects them) also separates them in `F`. -/
theorem sep_transfer {ends : Fin m → Fin n × Fin n} {F X : Finset (Fin m)} {f : Fin m}
    {a b : Fin n} (hF : MSTUB.IsForest ends F) (hXF : X ⊆ F) (hfX : f ∈ X)
    (hX : MSTUB.Conn ends X a b) (hXf : ¬ MSTUB.Conn ends (X.erase f) a b) :
    ¬ MSTUB.Conn ends (F.erase f) a b := by
  intro hc
  have hsub : X.erase f ⊆ F.erase f := Finset.erase_subset_erase f hXF
  rw [← Finset.insert_erase hfX] at hX
  rcases conn_insert hX with h | ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact hXf h
  · exact (hF f (hXF hfX)).2 (conn_trans (conn_symm (conn_mono hsub h2))
      (conn_trans hc (conn_symm (conn_mono hsub h3))))
  · exact (hF f (hXF hfX)).2 (conn_trans (conn_mono hsub h3)
      (conn_trans (conn_symm hc) (conn_mono hsub h2)))

/-- If `a, b` are connected in `X ⊆ F` but not using the light edges of `X`, some heavy
edge of `F` separates them in `F`. -/
theorem exists_heavy_sep {ends : Fin m → Fin n × Fin n} {F : Finset (Fin m)} {a b : Fin n}
    (hF : MSTUB.IsForest ends F) (light : Fin m → Prop) :
    ∀ X : Finset (Fin m), X ⊆ F → MSTUB.Conn ends X a b →
      ¬ MSTUB.Conn ends (X.filter light) a b →
      ∃ f ∈ F, ¬ light f ∧ ¬ MSTUB.Conn ends (F.erase f) a b := by
  intro X
  induction X using Finset.strongInduction with
  | H X ih =>
    intro hXF hX hXl
    have hg : ∃ g ∈ X, ¬ light g := by
      by_contra hno
      push_neg at hno
      rw [Finset.filter_true_of_mem hno] at hXl
      exact hXl hX
    obtain ⟨g, hgX, hgl⟩ := hg
    by_cases hc : MSTUB.Conn ends (X.erase g) a b
    · refine ih (X.erase g) (Finset.erase_ssubset hgX)
        ((Finset.erase_subset g X).trans hXF) hc (fun h => hXl ?_)
      exact conn_mono (Finset.filter_subset_filter _ (Finset.erase_subset g X)) h
    · exact ⟨g, hXF hgX, hgl, sep_transfer hF hXF hgX hX hc⟩

/-- The test deciding whether edge `i` is unsupported, given the path maximum `r i`. -/
def Unsup (ends : Fin m → Fin n × Fin n) (F : Finset (Fin m)) (w : Fin m → ℝ)
    (r : Fin m → Option (Fin m)) (i : Fin m) : Prop :=
  ¬ MSTUB.Conn ends F (ends i).1 (ends i).2 ∨ ∃ e, r i = some e ∧ w i < w e

/-- One edge: no comparison if `F` does not connect its ends (it is unsupported) or the
path is empty; otherwise compare it with the path maximum. -/
noncomputable def step (ends : Fin m → Fin n × Fin n) (F : Finset (Fin m))
    (r : Fin m → Option (Fin m)) (i : Fin m) (S : Finset (Fin m)) : MSTUB.DTree m (Finset (Fin m)) :=
  if MSTUB.Conn ends F (ends i).1 (ends i).2 then
    match r i with
    | none => .leaf S
    | some e => .cmp i e (.leaf (insert i S)) (.leaf S)
  else .leaf (insert i S)

noncomputable def go (ends : Fin m → Fin n × Fin n) (F : Finset (Fin m))
    (r : Fin m → Option (Fin m)) : List (Fin m) → MSTUB.DTree m (Finset (Fin m))
  | [] => .leaf ∅
  | i :: l => (go ends F r l).bind (step ends F r i)

theorem step_spec (ends : Fin m → Fin n × Fin n) (F : Finset (Fin m)) (w : Fin m → ℝ)
    (r : Fin m → Option (Fin m)) (i : Fin m) (S : Finset (Fin m)) :
    (step ends F r i S).eval w = (if Unsup ends F w r i then insert i S else S) ∧
    (step ends F r i S).cost w ≤ 1 := by
  unfold step Unsup
  by_cases hc : MSTUB.Conn ends F (ends i).1 (ends i).2
  · rw [if_pos hc]
    cases hri : r i with
    | none =>
      simp [MSTUB.DTree.eval, MSTUB.DTree.cost, hc]
    | some e =>
      by_cases hlt : w i < w e
      · simp [MSTUB.DTree.eval, MSTUB.DTree.cost, hc, hlt]
      · simp [MSTUB.DTree.eval, MSTUB.DTree.cost, hc, hlt]
  · rw [if_neg hc]
    simp [MSTUB.DTree.eval, MSTUB.DTree.cost, hc]

theorem go_spec (ends : Fin m → Fin n × Fin n) (F : Finset (Fin m)) (w : Fin m → ℝ)
    (r : Fin m → Option (Fin m)) (l : List (Fin m)) :
    (go ends F r l).eval w = l.toFinset.filter (Unsup ends F w r) ∧
    (go ends F r l).cost w ≤ l.length := by
  induction l with
  | nil => simp [go, MSTUB.DTree.eval, MSTUB.DTree.cost]
  | cons i l ih =>
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨hs1, hs2⟩ := step_spec ends F w r i ((go ends F r l).eval w)
    refine ⟨?_, ?_⟩
    · rw [go, MSTUB.DTree.eval_bind, hs1, ih1, List.toFinset_cons, Finset.filter_insert]
    · simp only [go, MSTUB.DTree.cost_bind, List.length_cons]
      omega

/-- The per-edge characterisation of `U(F)` from the path maximum. -/
theorem unsup_iff {ends : Fin m → Fin n × Fin n} {F : Finset (Fin m)} (hF : MSTUB.IsForest ends F)
    (w : Fin m → ℝ) (i : Fin m) (ri : Option (Fin m))
    (hnone : ri = none ↔ ∀ e, ¬ MSTUB.OnPath ends F (ends i).1 (ends i).2 e)
    (hsome : ∀ e, ri = some e → MSTUB.OnPath ends F (ends i).1 (ends i).2 e ∧
      ∀ f, MSTUB.OnPath ends F (ends i).1 (ends i).2 f → w f ≤ w e) :
    ¬ MSTUB.Supported ends w F i ↔
      (¬ MSTUB.Conn ends F (ends i).1 (ends i).2 ∨ ∃ e, ri = some e ∧ w i < w e) := by
  unfold MSTUB.Supported
  constructor
  · intro hns
    by_cases hc : MSTUB.Conn ends F (ends i).1 (ends i).2
    · right
      obtain ⟨f, hfF, hfl, hsep⟩ := exists_heavy_sep hF (fun f => w f ≤ w i) F
        (Finset.Subset.refl F) hc hns
      have hfon : MSTUB.OnPath ends F (ends i).1 (ends i).2 f := ⟨hfF, hc, hsep⟩
      cases hri : ri with
      | none => exact absurd hfon ((hnone.1 hri) f)
      | some e =>
        refine ⟨e, rfl, ?_⟩
        have := (hsome e hri).2 f hfon
        push_neg at hfl
        linarith
    · left; exact hc
  · rintro (hc | ⟨e, hre, hlt⟩) hs
    · exact hc (conn_mono (Finset.filter_subset _ F) hs)
    · obtain ⟨⟨heF, -, hsep⟩, -⟩ := hsome e hre
      apply hsep
      refine conn_mono ?_ hs
      intro f hf
      rw [Finset.mem_filter] at hf
      refine Finset.mem_erase.2 ⟨?_, hf.1⟩
      rintro rfl
      linarith [hf.2]

end MSTUB.UnsupAux

open MSTUB.UnsupAux in
theorem CGSol.S_MSTUB_unsupported_tree.solution : ∃ C : ℕ, ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n)
    (F : Finset (Fin m)), MSTUB.IsForest ends F →
    ∃ T : MSTUB.DTree m (Finset (Fin m)), ∀ w : Fin m → ℝ, Function.Injective w →
      T.cost w ≤ C * (n + m) ∧ T.eval w = MSTUB.unsupported ends w F := by
  obtain ⟨C, hC⟩ := MSTUB.komlos
  refine ⟨C + 1, ?_⟩
  intro n m ends F hF
  obtain ⟨K, hK⟩ := hC n m m ends F hF ends
  refine ⟨K.bind (fun r => go ends F r (List.finRange m)), ?_⟩
  intro w hw
  obtain ⟨hcost, hspec⟩ := hK w hw
  obtain ⟨g1, g2⟩ := go_spec ends F w (K.eval w) (List.finRange m)
  refine ⟨?_, ?_⟩
  · rw [MSTUB.DTree.cost_bind]
    rw [List.length_finRange] at g2
    nlinarith
  · rw [MSTUB.DTree.eval_bind, g1]
    ext i
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_finRange, true_and,
      MSTUB.unsupported, Finset.mem_univ]
    exact ((unsup_iff hF w i (K.eval w i) (hspec i).1 (hspec i).2)).symm
