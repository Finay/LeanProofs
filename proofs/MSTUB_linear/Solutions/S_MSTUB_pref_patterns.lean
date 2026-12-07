import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Sym.Card
import Definitions.Def_MSTUB_Pref

namespace MSTUB.PrefAux

open Classical

/-! ### Connectivity helpers -/

section conn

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

theorem conn_insert {B : Finset (Fin m)} {f : Fin m} {u v : Fin n}
    (h : MSTUB.Conn ends (insert f B) u v) :
    MSTUB.Conn ends B u v ∨
      ((MSTUB.Conn ends B u (ends f).1 ∨ MSTUB.Conn ends B u (ends f).2) ∧
        (MSTUB.Conn ends B (ends f).1 v ∨ MSTUB.Conn ends B (ends f).2 v)) := by
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail x y _ hxy ih =>
    obtain ⟨g, hg, hxy'⟩ := hxy
    rcases Finset.mem_insert.1 hg with hf | hB
    · rw [hf] at hxy'
      have key : (x = (ends f).1 ∧ y = (ends f).2) ∨ (x = (ends f).2 ∧ y = (ends f).1) := by
        rcases hxy' with h1 | h1
        · left; simp [h1]
        · right; simp [h1]
      have hy : MSTUB.Conn ends B (ends f).1 y ∨ MSTUB.Conn ends B (ends f).2 y := by
        rcases key with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr Relation.ReflTransGen.refl
        · exact Or.inl Relation.ReflTransGen.refl
      right
      refine ⟨?_, hy⟩
      rcases ih with hx | ⟨hu, _⟩
      · rcases key with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl hx
        · exact Or.inr hx
      · exact hu
    · have hadj : MSTUB.Adj ends B x y := ⟨g, hB, hxy'⟩
      rcases ih with hx | ⟨hu, hx⟩
      · exact Or.inl (hx.tail hadj)
      · exact Or.inr ⟨hu, hx.imp (fun h => h.tail hadj) (fun h => h.tail hadj)⟩

/-! ### A forest has at most `n` edges -/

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
    -- the least vertex of a component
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

/-! ### Minimal connecting sets in a forest -/

theorem exists_minimal {F : Finset (Fin m)} {u v : Fin n} (h : MSTUB.Conn ends F u v) :
    ∃ P ⊆ F, MSTUB.Conn ends P u v ∧ ∀ f ∈ P, ¬ MSTUB.Conn ends (P.erase f) u v := by
  obtain ⟨P, hP, hmin⟩ := Finset.exists_min_image
    (F.powerset.filter (fun P => MSTUB.Conn ends P u v)) Finset.card
    ⟨F, by rw [Finset.mem_filter, Finset.mem_powerset]; exact ⟨subset_refl _, h⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hP
  refine ⟨P, hP.1, hP.2, fun f hf hc => ?_⟩
  have h1 := hmin (P.erase f) (by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨(Finset.erase_subset f P).trans hP.1, hc⟩)
  have h2 := Finset.card_erase_lt_of_mem hf
  omega

theorem sep_of_minimal {F P : Finset (Fin m)} (hF : MSTUB.IsForest ends F) (hPF : P ⊆ F)
    {u v : Fin n} (hP : MSTUB.Conn ends P u v)
    (hmin : ∀ f ∈ P, ¬ MSTUB.Conn ends (P.erase f) u v) :
    ∀ f ∈ P, ¬ MSTUB.Conn ends (F.erase f) u v := by
  intro f hf hc
  have hsub : P.erase f ⊆ F.erase f := Finset.erase_subset_erase f hPF
  have hbr := (hF f (hPF hf)).2
  rcases conn_insert ends (B := P.erase f) (f := f) (by rw [Finset.insert_erase hf]; exact hP)
    with h0 | ⟨h1 | h1, h2 | h2⟩
  · exact hmin f hf h0
  · exact hmin f hf (h1.trans h2)
  · exact hbr (((conn_symm ends (conn_mono ends hsub h1)).trans hc).trans
      (conn_symm ends (conn_mono ends hsub h2)))
  · exact hbr (((conn_mono ends hsub h2).trans (conn_symm ends hc)).trans (conn_mono ends hsub h1))
  · exact hmin f hf (h1.trans h2)

theorem threshold_iff {F P : Finset (Fin m)} (hF : MSTUB.IsForest ends F) (hPF : P ⊆ F)
    {u v : Fin n} (hP : MSTUB.Conn ends P u v)
    (hmin : ∀ f ∈ P, ¬ MSTUB.Conn ends (P.erase f) u v) (w : Fin m → ℝ) (t : ℝ) :
    MSTUB.Conn ends (F.filter (fun f => w f ≤ t)) u v ↔ ∀ f ∈ P, w f ≤ t := by
  constructor
  · intro hc f hf
    by_contra hlt
    apply sep_of_minimal ends hF hPF hP hmin f hf
    refine conn_mono ends ?_ hc
    intro g hg
    rw [Finset.mem_filter] at hg
    refine Finset.mem_erase.2 ⟨fun hgf => hlt (hgf ▸ hg.2), hg.1⟩
  · intro hall
    refine conn_mono ends ?_ hP
    intro g hg
    exact Finset.mem_filter.2 ⟨hPF hg, hall g hg⟩

end conn

/-! ### Counting maxima patterns (Fredman), for general index and ground types -/

theorem core {ι β : Type} [Fintype ι] (S : ι → Finset β) (x1 x2 : ι → β) (f1 : β → ℝ)
    (hf1 : Function.Injective f1) (h1 : ∀ i, x1 i ∈ S i ∧ ∀ j ∈ S i, f1 j ≤ f1 (x1 i))
    (h2 : ∀ i, x2 i ∈ S i)
    (hc : ∀ v, (Finset.univ.filter (fun i => v = x1 i)).card =
      (Finset.univ.filter (fun i => v = x2 i)).card) : x1 = x2 := by
  by_contra hne
  have hD : (Finset.univ.filter (fun i => x1 i ≠ x2 i)).Nonempty := by
    by_contra hD
    apply hne
    funext i
    by_contra hi
    exact hD ⟨i, by simp [hi]⟩
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image _ (fun i => f1 (x1 i)) hD
  set v := x1 i0 with hv
  have split : ∀ x : ι → β, (Finset.univ.filter (fun i => v = x i)).card =
      (Finset.univ.filter (fun i => v = x i ∧ x1 i = x2 i)).card +
      (Finset.univ.filter (fun i => v = x i ∧ ¬ x1 i = x2 i)).card := by
    intro x
    rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun i => v = x i))
      (fun i => x1 i = x2 i), Finset.filter_filter, Finset.filter_filter]
  have hsame : Finset.univ.filter (fun i => v = x1 i ∧ x1 i = x2 i) =
      Finset.univ.filter (fun i => v = x2 i ∧ x1 i = x2 i) := by
    apply Finset.filter_congr
    intro i _
    constructor
    · rintro ⟨a, b⟩; exact ⟨b ▸ a, b⟩
    · rintro ⟨a, b⟩; exact ⟨b ▸ a, b⟩
  have heq : (Finset.univ.filter (fun i => v = x1 i ∧ ¬ x1 i = x2 i)).card =
      (Finset.univ.filter (fun i => v = x2 i ∧ ¬ x1 i = x2 i)).card := by
    have a := split x1
    have b := split x2
    rw [hsame] at a
    have := hc v
    omega
  have hpos : 0 < (Finset.univ.filter (fun i => v = x1 i ∧ ¬ x1 i = x2 i)).card := by
    apply Finset.card_pos.2
    exact ⟨i0, by simpa [hv] using (Finset.mem_filter.1 hi0).2⟩
  rw [heq] at hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.1 hpos
  rw [Finset.mem_filter] at hj
  obtain ⟨_, hvj, hdj⟩ := hj
  have hle : f1 (x2 j) ≤ f1 (x1 j) := (h1 j).2 _ (h2 j)
  have hne' : f1 (x2 j) ≠ f1 (x1 j) := fun h => hdj (hf1 h).symm
  have hlt : f1 v < f1 (x1 j) := by rw [hvj]; exact lt_of_le_of_ne hle hne'
  have := hmax j (by simp [hdj])
  linarith

theorem pattern_count {ι β : Type} [Fintype ι] [Fintype β] (S : ι → Finset β) :
    {x : ι → β | ∃ f : β → ℝ, Function.Injective f ∧
        ∀ i, x i ∈ S i ∧ ∀ j ∈ S i, f j ≤ f (x i)}.ncard
      ≤ (Fintype.card β + Fintype.card ι - 1).choose (Fintype.card ι) := by
  let F : (ι → β) → Sym β (Fintype.card ι) := fun x =>
    ⟨Multiset.map x (Finset.univ : Finset ι).val, by simp⟩
  have hinj : Set.InjOn F {x : ι → β | ∃ f : β → ℝ, Function.Injective f ∧
        ∀ i, x i ∈ S i ∧ ∀ j ∈ S i, f j ≤ f (x i)} := by
    rintro x1 ⟨f1, hf1, h1⟩ x2 ⟨f2, hf2, h2⟩ hF
    have hm : Multiset.map x1 (Finset.univ : Finset ι).val =
        Multiset.map x2 (Finset.univ : Finset ι).val := congrArg Subtype.val hF
    apply core S x1 x2 f1 hf1 h1 (fun i => (h2 i).1)
    intro v
    have := congrArg (Multiset.count v) hm
    rw [Multiset.count_map, Multiset.count_map] at this
    exact this
  calc _ ≤ (Set.univ : Set (Sym β (Fintype.card ι))).ncard :=
        Set.ncard_le_ncard_of_injOn F (fun _ _ => Set.mem_univ _) hinj
    _ = Fintype.card (Sym β (Fintype.card ι)) := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    _ = _ := Sym.card_sym_eq_choose _

end MSTUB.PrefAux

open MSTUB.PrefAux in
theorem CGSol.S_MSTUB_pref_patterns.solution {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (σ : Fin n → Option (Fin m)) (hσ : MSTUB.IsSpokes ends σ)
    (F : Finset (Fin m)) (hF : MSTUB.IsForest ends F) (A : Finset (Fin m)) :
    {a : A → Bool | ∃ w : Fin m → ℝ, Function.Injective w ∧
        ∀ e : A, a e = MSTUB.pref ends w σ F e}.ncard
      ≤ (2 * n + A.card).choose A.card := by
  classical
  -- variable edges: both spokes present, distinct portals, endpoints connected in `F`
  let Var : Fin m → Prop := fun e => ∃ a b, σ (ends e).1 = some a ∧ σ (ends e).2 = some b ∧
    MSTUB.other ends (ends e).1 a ≠ MSTUB.other ends (ends e).2 b ∧
    MSTUB.Conn ends F (ends e).1 (ends e).2
  let sa : Fin m → Fin m := fun e => (σ (ends e).1).getD e
  let sb : Fin m → Fin m := fun e => (σ (ends e).2).getD e
  let P : Fin m → Finset (Fin m) := fun e =>
    if h : MSTUB.Conn ends F (ends e).1 (ends e).2 then Classical.choose (exists_minimal ends h)
    else ∅
  have hP : ∀ e, MSTUB.Conn ends F (ends e).1 (ends e).2 →
      P e ⊆ F ∧ MSTUB.Conn ends (P e) (ends e).1 (ends e).2 ∧
        ∀ f ∈ P e, ¬ MSTUB.Conn ends ((P e).erase f) (ends e).1 (ends e).2 := by
    intro e h
    have := Classical.choose_spec (exists_minimal ends h)
    simp only [P, dif_pos h]
    exact ⟨this.1, this.2.1, this.2.2⟩
  let G : Finset (Fin m) := F ∪ Finset.univ.biUnion (fun v => (σ v).toFinset)
  let β := {g // g ∈ G}
  let ι := {e : A // Var e.1}
  have hsaG : ∀ e, Var e → σ (ends e).1 = some (sa e) ∧ σ (ends e).2 = some (sb e) := by
    rintro e ⟨a, b, ha, hb, _⟩
    simp [sa, sb, ha, hb]
  let T : Fin m → Finset (Fin m) := fun e => insert (sa e) (insert (sb e) (P e))
  have hTG : ∀ e, Var e → ∀ g ∈ T e, g ∈ G := by
    intro e he g hg
    obtain ⟨h1, h2⟩ := hsaG e he
    have hc : MSTUB.Conn ends F (ends e).1 (ends e).2 := he.choose_spec.choose_spec.2.2.2
    simp only [T, Finset.mem_insert] at hg
    simp only [G, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    rcases hg with rfl | rfl | hg
    · exact Or.inr ⟨(ends e).1, by rw [h1]; simp⟩
    · exact Or.inr ⟨(ends e).2, by rw [h2]; simp⟩
    · exact Or.inl ((hP e hc).1 hg)
  let S : ι → Finset β := fun i => (T i.1.1).subtype (· ∈ G)
  have hSne : ∀ i, (S i).Nonempty := fun i =>
    ⟨⟨sa i.1.1, hTG _ i.2 _ (by simp [T])⟩, Finset.mem_subtype.2 (Finset.mem_insert_self _ _)⟩
  let X := {x : ι → β | ∃ f : β → ℝ, Function.Injective f ∧
        ∀ i, x i ∈ S i ∧ ∀ j ∈ S i, f j ≤ f (x i)}
  let c : Fin m → Bool := fun e => decide (¬ ∃ a b, σ (ends e).1 = some a ∧
    σ (ends e).2 = some b ∧ MSTUB.other ends (ends e).1 a ≠ MSTUB.other ends (ends e).2 b)
  let Ψ : (ι → β) → (A → Bool) := fun x e =>
    if h : Var e.1 then decide ((x ⟨e, h⟩).1 = sa e.1 ∨ (x ⟨e, h⟩).1 = sb e.1) else c e.1
  have hsubset : {a : A → Bool | ∃ w : Fin m → ℝ, Function.Injective w ∧
      ∀ e : A, a e = MSTUB.pref ends w σ F e} ⊆ Ψ '' X := by
    rintro a ⟨w, hw, ha⟩
    let xw : ι → β := fun i => Classical.choose
      (Finset.exists_max_image (S i) (fun g => w g.1) (hSne i))
    have hxw : ∀ i, xw i ∈ S i ∧ ∀ j ∈ S i, w j.1 ≤ w (xw i).1 := fun i =>
      Classical.choose_spec (Finset.exists_max_image (S i) (fun g => w g.1) (hSne i))
    refine ⟨xw, ⟨fun g => w g.1, fun g g' h => Subtype.ext (hw h), hxw⟩, ?_⟩
    funext e
    rw [ha e]
    simp only [Ψ]
    split_ifs with hv
    · -- variable edge
      obtain ⟨h1, h2⟩ := hsaG e.1 hv
      have hv0 := hv
      obtain ⟨a0, b0, ha0, hb0, hport, hc⟩ := hv0
      rw [h1] at ha0; rw [h2] at hb0
      injection ha0 with ha0; injection hb0 with hb0
      subst ha0; subst hb0
      obtain ⟨hPF, hPc, hPmin⟩ := hP e.1 hc
      unfold MSTUB.pref MSTUB.PrefFind
      rw [eq_comm, decide_eq_decide]
      simp only [h1, h2]
      rw [threshold_iff ends hF hPF hPc hPmin w]
      have hx := hxw ⟨e, hv⟩
      set x := xw ⟨e, hv⟩
      have hxT : x.1 ∈ T e.1 := (Finset.mem_subtype.1 hx.1)
      have hall : ∀ g ∈ T e.1, w g ≤ w x.1 := fun g hg =>
        hx.2 ⟨g, hTG _ hv g hg⟩ (Finset.mem_subtype.2 hg)
      have hxs : x.1 = sa e.1 ∨ x.1 = sb e.1 ∨ x.1 ∈ P e.1 := by simpa [T] using hxT
      constructor
      · rintro (h | hle)
        · exact absurd h hport
        · exact hxs.elim Or.inl (fun h => h.elim Or.inr (fun hxp => by
            have hwx := hle _ hxp
            have hsa := hall (sa e.1) (by simp [T])
            have hsb := hall (sb e.1) (by simp [T])
            rcases le_total (w (sa e.1)) (w (sb e.1)) with hab | hab
            · rw [max_eq_right hab] at hwx
              exact Or.inr (hw (le_antisymm hwx hsb))
            · rw [max_eq_left hab] at hwx
              exact Or.inl (hw (le_antisymm hwx hsa))))
      · intro hxab
        right
        intro f hf
        have := hall f (by simp [T, hf])
        rcases hxab with hxa | hxb
        · rw [hxa] at this; exact le_trans this (le_max_left _ _)
        · rw [hxb] at this; exact le_trans this (le_max_right _ _)
    · -- constant edge
      simp only [c]
      unfold MSTUB.pref MSTUB.PrefFind
      rw [eq_comm, decide_eq_decide]
      cases hu : σ (ends e.1).1 with
      | none => simp
      | some a0 =>
        cases hv' : σ (ends e.1).2 with
        | none => simp
        | some b0 =>
          try simp only []
          constructor
          · rintro (h | h) ⟨a1, b1, ha1, hb1, hp⟩
            · injection ha1 with ha1; injection hb1 with hb1; subst ha1; subst hb1
              exact hp h
            · injection ha1 with ha1; injection hb1 with hb1; subst ha1; subst hb1
              exact hv ⟨a0, b0, hu, hv', hp, conn_mono ends (Finset.filter_subset _ _) h⟩
          · intro h
            by_contra hp
            exact h ⟨a0, b0, rfl, rfl, fun heq => hp (Or.inl heq)⟩
  have hX : X.ncard ≤ (Fintype.card β + Fintype.card ι - 1).choose (Fintype.card ι) :=
    pattern_count S
  have hβ : Fintype.card β ≤ 2 * n := by
    have : Fintype.card β = G.card := Fintype.card_coe G
    rw [this]
    calc G.card ≤ F.card + (Finset.univ.biUnion (fun v => (σ v).toFinset)).card :=
          Finset.card_union_le _ _
      _ ≤ n + n := by
          gcongr
          · exact forest_card ends F hF
          · calc _ ≤ ∑ v : Fin n, ((σ v).toFinset).card := Finset.card_biUnion_le
              _ ≤ ∑ _v : Fin n, 1 := by
                  apply Finset.sum_le_sum
                  intro v _
                  cases σ v <;> simp
              _ = n := by simp
      _ = 2 * n := by ring
  have hι : Fintype.card ι ≤ A.card := by
    calc Fintype.card ι ≤ Fintype.card A := Fintype.card_subtype_le _
      _ = A.card := Fintype.card_coe A
  calc _ ≤ (Ψ '' X).ncard := Set.ncard_le_ncard hsubset
    _ ≤ X.ncard := Set.ncard_image_le
    _ ≤ _ := hX
    _ ≤ (2 * n + Fintype.card ι).choose (Fintype.card ι) :=
        Nat.choose_le_choose _ (by omega)
    _ = (2 * n + Fintype.card ι).choose (2 * n) := Nat.choose_symm_add.symm
    _ ≤ (2 * n + A.card).choose (2 * n) := Nat.choose_le_choose _ (by omega)
    _ = (2 * n + A.card).choose A.card := Nat.choose_symm_add
