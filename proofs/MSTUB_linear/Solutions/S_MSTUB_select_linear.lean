import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Definitions.Def_MSTUB_Defs
import Theorems.Thm_MSTUB_sort_tree

open Classical

namespace MSTUB.SelAux

variable {m : ℕ}

/-! ### Decision-tree combinators -/

def bind {α β : Type} : MSTUB.DTree m α → (α → MSTUB.DTree m β) → MSTUB.DTree m β
  | .leaf a, f => f a
  | .cmp i j l g, f => .cmp i j (bind l f) (bind g f)

theorem eval_bind {α β : Type} (w : Fin m → ℝ) (f : α → MSTUB.DTree m β) :
    ∀ t : MSTUB.DTree m α, (bind t f).eval w = (f (t.eval w)).eval w
  | .leaf a => rfl
  | .cmp i j l g => by
      simp only [bind, MSTUB.DTree.eval]
      split_ifs
      · exact eval_bind w f l
      · exact eval_bind w f g

theorem cost_bind {α β : Type} (w : Fin m → ℝ) (f : α → MSTUB.DTree m β) :
    ∀ t : MSTUB.DTree m α, (bind t f).cost w = t.cost w + (f (t.eval w)).cost w
  | .leaf a => by simp [bind, MSTUB.DTree.cost, MSTUB.DTree.eval]
  | .cmp i j l g => by
      simp only [bind, MSTUB.DTree.cost, MSTUB.DTree.eval]
      split_ifs
      · rw [cost_bind w f l]; omega
      · rw [cost_bind w f g]; omega

/-- Run a list of trees one after another, collecting outputs. -/
def seqL {α : Type} : List (MSTUB.DTree m α) → MSTUB.DTree m (List α)
  | [] => .leaf []
  | t :: ts => bind t (fun a => bind (seqL ts) (fun as => .leaf (a :: as)))

theorem eval_seqL {α : Type} (w : Fin m → ℝ) :
    ∀ ts : List (MSTUB.DTree m α), (seqL ts).eval w = ts.map (fun t => t.eval w)
  | [] => rfl
  | t :: ts => by
      simp only [seqL, eval_bind, MSTUB.DTree.eval, List.map_cons, eval_seqL w ts]

theorem cost_seqL {α : Type} (w : Fin m → ℝ) :
    ∀ ts : List (MSTUB.DTree m α), (seqL ts).cost w = (ts.map (fun t => t.cost w)).sum
  | [] => rfl
  | t :: ts => by
      simp only [seqL, cost_bind, MSTUB.DTree.cost, List.map_cons, List.sum_cons,
        cost_seqL w ts]
      omega

/-- Maximum by a left-to-right scan. -/
def maxT (cur : Fin m) : List (Fin m) → MSTUB.DTree m (Fin m)
  | [] => .leaf cur
  | x :: xs => .cmp cur x (maxT x xs) (maxT cur xs)

theorem maxT_spec (w : Fin m → ℝ) :
    ∀ (l : List (Fin m)) (cur : Fin m),
      (maxT cur l).eval w ∈ cur :: l ∧ (∀ y ∈ cur :: l, w y ≤ w ((maxT cur l).eval w)) ∧
        (maxT cur l).cost w = l.length
  | [], cur => by
      simp [maxT, MSTUB.DTree.eval, MSTUB.DTree.cost]
  | x :: xs, cur => by
      obtain ⟨h1, h2, h3⟩ := maxT_spec w xs x
      obtain ⟨g1, g2, g3⟩ := maxT_spec w xs cur
      simp only [maxT, MSTUB.DTree.eval, MSTUB.DTree.cost]
      split_ifs with hlt
      · refine ⟨List.mem_cons_of_mem _ h1, ?_, by simp [h3]⟩
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact le_trans hlt.le (h2 x List.mem_cons_self)
        · exact h2 y hy
      · refine ⟨?_, ?_, by simp [g3]⟩
        · rcases List.mem_cons.1 g1 with h | h
          · rw [h]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact g2 y List.mem_cons_self
          rcases List.mem_cons.1 hy with rfl | hy
          · exact le_trans (not_lt.1 hlt) (g2 cur List.mem_cons_self)
          · exact g2 y (List.mem_cons_of_mem _ hy)

/-- Keep the elements strictly lighter than `p`. -/
def filT (p : Fin m) : List (Fin m) → MSTUB.DTree m (List (Fin m))
  | [] => .leaf []
  | x :: xs => .cmp x p (bind (filT p xs) (fun r => .leaf (x :: r))) (filT p xs)

theorem filT_spec (w : Fin m → ℝ) (p : Fin m) :
    ∀ l : List (Fin m), (filT p l).eval w = l.filter (fun x => decide (w x < w p)) ∧
      (filT p l).cost w = l.length
  | [] => by simp [filT, MSTUB.DTree.eval, MSTUB.DTree.cost]
  | x :: xs => by
      obtain ⟨h1, h2⟩ := filT_spec w p xs
      simp only [filT, MSTUB.DTree.eval, MSTUB.DTree.cost]
      split_ifs with hlt
      · rw [eval_bind, cost_bind]
        simp [MSTUB.DTree.eval, MSTUB.DTree.cost, h1, h2, List.filter_cons, hlt]
      · simp [h1, h2, List.filter_cons, hlt]

/-! ### Groups of five -/

def chunks {α : Type} : List α → List (List α)
  | a :: b :: c :: d :: e :: rest => [a, b, c, d, e] :: chunks rest
  | _ => []

theorem chunks_spec {α : Type} :
    ∀ l : List α, (∀ g ∈ chunks l, g.length = 5) ∧ (chunks l).length = l.length / 5 ∧
      (chunks l).flatten.Sublist l
  | a :: b :: c :: d :: e :: rest => by
      obtain ⟨h1, h2, h3⟩ := chunks_spec rest
      refine ⟨?_, ?_, ?_⟩
      · intro g hg
        simp only [chunks, List.mem_cons] at hg
        rcases hg with rfl | hg
        · rfl
        · exact h1 g hg
      · simp only [chunks, List.length_cons, h2]
        omega
      · simp only [chunks, List.flatten_cons]
        exact (h3.cons_cons _).cons_cons _ |>.cons_cons _ |>.cons_cons _ |>.cons_cons _
  | [] => by simp [chunks]
  | [_] => by simp [chunks]
  | [_, _] => by simp [chunks]
  | [_, _, _] => by simp [chunks]
  | [_, _, _, _] => by simp [chunks]

/-- Counting through groups: if every group satisfying `Q` has at least three
`P`-elements, the flattened list has at least `3 * #(Q-groups)` of them. -/
theorem count_groups {α : Type} (P : α → Bool) (Q : List α → Bool) :
    ∀ gs : List (List α), (∀ g ∈ gs, Q g → 3 ≤ (g.filter P).length) →
      3 * (gs.filter Q).length ≤ (gs.flatten.filter P).length
  | [], _ => by simp
  | g :: gs, h => by
      have ih := count_groups P Q gs (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
      simp only [List.flatten_cons, List.filter_append, List.length_append, List.filter_cons]
      split_ifs with hq
      · have := h g List.mem_cons_self hq
        simp only [List.length_cons]
        omega
      · omega

/-- Maximum of a list, `e0` for the empty list. -/
def maxL (e0 : Fin m) : List (Fin m) → MSTUB.DTree m (Fin m)
  | [] => .leaf e0
  | x :: xs => maxT x xs

theorem maxL_spec (w : Fin m → ℝ) (e0 : Fin m) (L : List (Fin m)) (hL : L ≠ []) :
    (maxL e0 L).eval w ∈ L ∧ (∀ y ∈ L, w y ≤ w ((maxL e0 L).eval w)) ∧
      (maxL e0 L).cost w ≤ L.length := by
  cases L with
  | nil => exact absurd rfl hL
  | cons x xs =>
    obtain ⟨h1, h2, h3⟩ := maxT_spec w xs x
    refine ⟨h1, h2, ?_⟩
    simp only [maxL, h3, List.length_cons]
    omega

/-- The specification of a selection output. -/
def SelOK (w : Fin m → ℝ) (E : Finset (Fin m)) (k : ℕ) (B : Finset (Fin m)) : Prop :=
  B ⊆ E ∧ B.card = k ∧ ∀ i ∈ B, ∀ j ∈ E, j ∉ B → w i < w j

/-- Median of a sorted list of five. -/
theorem median_five (w : Fin m → ℝ) (g s : List (Fin m)) (e0 : Fin m) (hlen : g.length = 5)
    (hP : s.Perm g) (hs : s.Pairwise (fun a b => w a < w b)) :
    s.getD 2 e0 ∈ g ∧ 3 ≤ (g.filter (fun y => decide (w y ≤ w (s.getD 2 e0)))).length ∧
      3 ≤ (g.filter (fun y => decide (w (s.getD 2 e0) ≤ w y))).length := by
  have hsl : s.length = 5 := hP.length_eq.trans hlen
  obtain ⟨a, b, c, d, e, rfl⟩ : ∃ a b c d e, s = [a, b, c, d, e] := by
    match s, hsl with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  simp only [List.pairwise_cons, List.mem_cons, List.mem_singleton, forall_eq_or_imp,
    forall_eq, List.not_mem_nil, List.Pairwise.nil, IsEmpty.forall_iff, implies_true,
    and_true] at hs
  obtain ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde⟩ := hs
  have hc : [a, b, c, d, e].getD 2 e0 = c := rfl
  rw [hc]
  refine ⟨hP.subset (by simp), ?_, ?_⟩
  · rw [← (hP.filter _).length_eq]
    simp [List.filter_cons, hac.le, hbc.le, not_le.2 hcd, not_le.2 hce]
  · rw [← (hP.filter _).length_eq]
    simp [List.filter_cons, not_le.2 hac, not_le.2 hbc, hcd.le, hce.le]

/-- The cost recurrence closes: `c₅ r + K r + r + ℓ + K s ≤ K ℓ`. -/
theorem arith_step (c5 Cs K ℓ s : ℕ) (hK : K = 100 * (c5 + Cs + 1)) (hℓ : 64 ≤ ℓ)
    (hs : 10 * s ≤ 7 * ℓ + 30) :
    ℓ / 5 * c5 + (K * (ℓ / 5) + (ℓ / 5 + (ℓ + K * s))) ≤ K * ℓ := by
  have e4 : 30 * K + 2 * (c5 * ℓ) + 12 * ℓ ≤ K * ℓ := by
    have e5 := Nat.mul_le_mul_left c5 hℓ
    have e6 := Nat.mul_le_mul_left Cs hℓ
    subst hK; nlinarith
  set r := ℓ / 5 with hr
  have hr5 : 5 * r ≤ ℓ := by omega
  have e1 : 10 * (r * c5) ≤ 2 * (c5 * ℓ) := by nlinarith
  have e2 : 10 * (K * r) ≤ 2 * (K * ℓ) := by nlinarith
  have e3 : 10 * (K * s) ≤ 7 * (K * ℓ) + 30 * K := by nlinarith
  omega

end MSTUB.SelAux

open MSTUB.SelAux in
theorem CGSol.S_MSTUB_select_linear.solution : ∃ C : ℕ, ∀ (m : ℕ) (E : Finset (Fin m)) (k : ℕ), k ≤ E.card →
    ∃ T : MSTUB.DTree m (Finset (Fin m)), ∀ w : Fin m → ℝ, Function.Injective w →
      T.cost w ≤ C * E.card ∧ T.eval w ⊆ E ∧ (T.eval w).card = k ∧
      ∀ i ∈ T.eval w, ∀ j ∈ E, j ∉ T.eval w → w i < w j := by
  obtain ⟨Cs, hC⟩ := MSTUB.sort_tree
  set c5 := Cs * 5 * (Nat.log 2 5 + 1) with hc5
  set K := 100 * (c5 + Cs + 1) with hK
  refine ⟨K, fun m => ?_⟩
  -- a sorting tree for every list (a dummy leaf for lists that are not `Nodup`)
  let S : List (Fin m) → MSTUB.DTree m (List (Fin m)) := fun L =>
    if h : L.Nodup then Classical.choose (hC m L h) else .leaf L
  have hS : ∀ L, L.Nodup → ∀ w : Fin m → ℝ, Function.Injective w →
      List.Perm ((S L).eval w) L ∧ ((S L).eval w).Pairwise (fun a b => w a < w b) ∧
      (S L).cost w ≤ Cs * L.length * (Nat.log 2 L.length + 1) := by
    intro L hL w hw
    simp only [S, dif_pos hL]
    exact Classical.choose_spec (hC m L hL) w hw
  suffices hmain : ∀ ℓ : ℕ, ∀ E : Finset (Fin m), E.card = ℓ → ∀ k ≤ ℓ,
      ∃ T : MSTUB.DTree m (Finset (Fin m)), ∀ w : Fin m → ℝ, Function.Injective w →
        T.cost w ≤ K * ℓ ∧ SelOK w E k (T.eval w) by
    intro E k hk
    obtain ⟨T, hT⟩ := hmain E.card E rfl k hk
    exact ⟨T, fun w hw => ⟨(hT w hw).1, (hT w hw).2⟩⟩
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ IH =>
  intro E hE k hk
  set l := E.toList with hl
  have hlnd : l.Nodup := Finset.nodup_toList E
  have hllen : l.length = ℓ := by rw [hl, Finset.length_toList, hE]
  have hlE : ∀ x, x ∈ l ↔ x ∈ E := fun x => Finset.mem_toList
  by_cases hsmall : ℓ < 64
  · -- base case: sort and take a prefix
    refine ⟨bind (S l) (fun s => .leaf (s.take k).toFinset), fun w hw => ?_⟩
    obtain ⟨hP, hso, hc⟩ := hS l hlnd w hw
    rw [cost_bind, eval_bind]
    set s := (S l).eval w with hsdef
    have hsnd : s.Nodup := hP.nodup_iff.2 hlnd
    have hslen : s.length = ℓ := hP.length_eq.trans hllen
    simp only [MSTUB.DTree.cost, MSTUB.DTree.eval, add_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hlog : Nat.log 2 ℓ ≤ 5 := by
        rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
        · simp [h0]
        · have := Nat.log_lt_of_lt_pow (b := 2) (by omega) (show ℓ < 2 ^ 6 by omega)
          omega
      rw [hllen] at hc
      calc (S l).cost w ≤ Cs * ℓ * (Nat.log 2 ℓ + 1) := hc
        _ ≤ Cs * ℓ * 6 := Nat.mul_le_mul_left _ (by omega)
        _ ≤ K * ℓ := by rw [hK]; nlinarith
    · intro x hx
      rw [List.mem_toFinset] at hx
      exact (hlE x).1 (hP.subset (List.mem_of_mem_take hx))
    · rw [List.toFinset_card_of_nodup (hsnd.sublist (List.take_sublist k s)), List.length_take]
      omega
    · intro i hi j hj hjn
      rw [List.mem_toFinset] at hi hjn
      have hjs : j ∈ s := hP.symm.subset ((hlE j).2 hj)
      rw [← List.take_append_drop k s] at hjs hso
      rcases List.mem_append.1 hjs with h | h
      · exact absurd h hjn
      · exact (List.pairwise_append.1 hso).2.2 i hi j h
  · -- recursive case: median of medians
    push_neg at hsmall
    have hEne : E.Nonempty := by
      rw [← Finset.card_pos, hE]; omega
    obtain ⟨e0, -⟩ := hEne
    -- selection trees for smaller instances
    let sel : Finset (Fin m) → ℕ → MSTUB.DTree m (Finset (Fin m)) := fun X j =>
      if h : X.card < ℓ ∧ j ≤ X.card then Classical.choose (IH X.card h.1 X rfl j h.2)
      else .leaf ∅
    have hsel : ∀ X j, X.card < ℓ → j ≤ X.card → ∀ w : Fin m → ℝ, Function.Injective w →
        (sel X j).cost w ≤ K * X.card ∧ SelOK w X j ((sel X j).eval w) := by
      intro X j h1 h2 w hw
      have h : X.card < ℓ ∧ j ≤ X.card := ⟨h1, h2⟩
      simp only [sel, dif_pos h]
      exact Classical.choose_spec (IH X.card h.1 X rfl j h.2) w hw
    let medT : List (Fin m) → MSTUB.DTree m (Fin m) := fun g =>
      bind (S g) (fun s => .leaf (s.getD 2 e0))
    set gs := chunks l with hgs
    obtain ⟨hg5, hgslen, hgsub⟩ := chunks_spec l
    rw [← hgs] at hg5 hgslen hgsub
    let rest : List (Fin m) → MSTUB.DTree m (Finset (Fin m)) := fun meds =>
      bind (sel meds.toFinset ((meds.toFinset.card + 1) / 2)) (fun A =>
        bind (maxL e0 A.toList) (fun p =>
          bind (filT p l) (fun lt =>
            if k ≤ lt.toFinset.card then sel lt.toFinset k
            else bind (sel (E \ lt.toFinset) (k - lt.toFinset.card))
              (fun B => .leaf (lt.toFinset ∪ B)))))
    refine ⟨bind (seqL (gs.map medT)) rest, fun w hw => ?_⟩
    have hflat : gs.flatten.Nodup := hlnd.sublist hgsub
    have hgnd : ∀ g ∈ gs, g.Nodup := fun g hg => (List.nodup_flatten.1 hflat).1 g hg
    have hgdisj := (List.nodup_flatten.1 hflat).2
    have hgE : ∀ g ∈ gs, ∀ x ∈ g, x ∈ E := fun g hg x hx =>
      (hlE x).1 (hgsub.subset (List.mem_flatten.2 ⟨g, hg, hx⟩))
    have hmedev : ∀ g, (medT g).eval w = ((S g).eval w).getD 2 e0 := fun g => by
      simp only [medT, eval_bind]; rfl
    have hmedcost : ∀ g ∈ gs, (medT g).cost w ≤ c5 := by
      intro g hg
      simp only [medT, cost_bind, MSTUB.DTree.cost, add_zero]
      have := (hS g (hgnd g hg) w hw).2.2
      rw [hg5 g hg] at this
      exact this
    have hmedspec : ∀ g ∈ gs, (medT g).eval w ∈ g ∧
        3 ≤ (g.filter (fun y => decide (w y ≤ w ((medT g).eval w)))).length ∧
        3 ≤ (g.filter (fun y => decide (w ((medT g).eval w) ≤ w y))).length := by
      intro g hg
      obtain ⟨hP, hso, -⟩ := hS g (hgnd g hg) w hw
      rw [hmedev]
      exact median_five w g _ e0 (hg5 g hg) hP hso
    rw [cost_bind, eval_bind]
    have hmeds : (seqL (gs.map medT)).eval w = gs.map (fun g => (medT g).eval w) := by
      rw [eval_seqL, List.map_map]; rfl
    have hcm : (seqL (gs.map medT)).cost w ≤ gs.length * c5 := by
      rw [cost_seqL, List.map_map]
      have := List.sum_le_card_nsmul (List.map ((fun t => t.cost w) ∘ medT) gs) c5 (by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
        exact hmedcost g hg)
      simpa using this
    rw [hmeds]
    set meds := gs.map (fun g => (medT g).eval w) with hmedsdef
    have hmednd : meds.Nodup := by
      show List.Pairwise (· ≠ ·) meds
      rw [hmedsdef, List.pairwise_map]
      refine hgdisj.imp_of_mem (fun {g g'} hg hg' hd heq => ?_)
      have h2 : (medT g).eval w ∈ g' := by rw [heq]; exact (hmedspec g' hg').1
      exact hd (hmedspec g hg).1 h2
    set M := meds.toFinset with hMdef
    have hMcard : M.card = ℓ / 5 := by
      rw [hMdef, List.toFinset_card_of_nodup hmednd, hmedsdef, List.length_map, hgslen, hllen]
    have hME : M ⊆ E := by
      intro x hx
      rw [hMdef, List.mem_toFinset, hmedsdef, List.mem_map] at hx
      obtain ⟨g, hg, rfl⟩ := hx
      exact hgE g hg _ (hmedspec g hg).1
    simp only [rest]
    rw [← hMdef, cost_bind, eval_bind]
    obtain ⟨hAc, hAM, hAcard, hAlight⟩ :=
      hsel M ((M.card + 1) / 2) (by omega) (by omega) w hw
    have hAc' : (sel M ((M.card + 1) / 2)).cost w ≤ K * (ℓ / 5) := by
      rw [← hMcard]; exact hAc
    rw [hgslen, hllen] at hcm
    set A := (sel M ((M.card + 1) / 2)).eval w with hAdef
    have hAne : A.toList ≠ [] := by
      intro h
      have := congrArg List.length h
      rw [Finset.length_toList] at this
      simp only [List.length_nil] at this
      omega
    obtain ⟨hpA, hpmax, hpc⟩ := maxL_spec w e0 A.toList hAne
    rw [cost_bind, eval_bind]
    set p := (maxL e0 A.toList).eval w with hpdef
    rw [Finset.mem_toList] at hpA
    have hpmax' : ∀ y ∈ A, w y ≤ w p := fun y hy => hpmax y (Finset.mem_toList.2 hy)
    rw [Finset.length_toList] at hpc
    obtain ⟨hfe, hfc⟩ := filT_spec w p l
    rw [cost_bind, eval_bind, hfe, hfc, hllen]
    set L := (l.filter (fun x => decide (w x < w p))).toFinset with hLset
    have hLdef : L = E.filter (fun x => w x < w p) := by
      ext x; simp [L, hlE]
    have hpE : p ∈ E := hME (hAM hpA)
    -- counting below the pivot
    have hcnt1 : 3 * A.card ≤ (E.filter (fun x => w x ≤ w p)).card := by
      have h1 := count_groups (fun x => decide (w x ≤ w p))
        (fun g => decide (w ((medT g).eval w) ≤ w p)) gs (by
          intro g hg hq
          simp only [decide_eq_true_eq] at hq
          refine le_trans (hmedspec g hg).2.1 ?_
          rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
          apply List.countP_mono_left
          intro x _ hx
          simp only [decide_eq_true_eq] at hx ⊢
          linarith)
      have h2 : (gs.filter (fun g => decide (w ((medT g).eval w) ≤ w p))).length =
          (meds.filter (fun y => decide (w y ≤ w p))).length := by
        rw [hmedsdef, List.filter_map, List.length_map]; rfl
      have h3 : A.card ≤ (meds.filter (fun y => decide (w y ≤ w p))).length := by
        calc A.card ≤ (meds.filter (fun y => decide (w y ≤ w p))).toFinset.card := by
              apply Finset.card_le_card
              intro y hy
              rw [List.mem_toFinset, List.mem_filter]
              exact ⟨List.mem_toFinset.1 (hAM hy), by simpa using hpmax' y hy⟩
          _ ≤ _ := List.toFinset_card_le _
      have h4 : (gs.flatten.filter (fun x => decide (w x ≤ w p))).length ≤
          (E.filter (fun x => w x ≤ w p)).card := by
        rw [← List.toFinset_card_of_nodup (hflat.sublist (List.filter_sublist))]
        apply Finset.card_le_card
        intro x hx
        rw [List.mem_toFinset, List.mem_filter] at hx
        rw [Finset.mem_filter]
        exact ⟨(hlE x).1 (hgsub.subset hx.1), by simpa using hx.2⟩
      omega
    -- counting above the pivot
    have hcnt2 : 3 * (M.card - A.card + 1) ≤ (E.filter (fun x => w p ≤ w x)).card := by
      have h1 := count_groups (fun x => decide (w p ≤ w x))
        (fun g => decide (w p ≤ w ((medT g).eval w))) gs (by
          intro g hg hq
          simp only [decide_eq_true_eq] at hq
          refine le_trans (hmedspec g hg).2.2 ?_
          rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
          apply List.countP_mono_left
          intro x _ hx
          simp only [decide_eq_true_eq] at hx ⊢
          linarith)
      have h2 : (gs.filter (fun g => decide (w p ≤ w ((medT g).eval w)))).length =
          (meds.filter (fun y => decide (w p ≤ w y))).length := by
        rw [hmedsdef, List.filter_map, List.length_map]; rfl
      have h3 : M.card - A.card + 1 ≤ (meds.filter (fun y => decide (w p ≤ w y))).length := by
        calc M.card - A.card + 1 = (insert p (M \ A)).card := by
              rw [Finset.card_insert_of_notMem (by simp [hpA]), Finset.card_sdiff_of_subset hAM]
          _ ≤ (meds.filter (fun y => decide (w p ≤ w y))).toFinset.card := by
              apply Finset.card_le_card
              intro y hy
              rw [List.mem_toFinset, List.mem_filter]
              rcases Finset.mem_insert.1 hy with rfl | hy
              · exact ⟨List.mem_toFinset.1 (hAM hpA), by simp⟩
              · obtain ⟨hyM, hyA⟩ := Finset.mem_sdiff.1 hy
                exact ⟨List.mem_toFinset.1 hyM,
                  by simpa using (hAlight p hpA y hyM hyA).le⟩
          _ ≤ _ := List.toFinset_card_le _
      have h4 : (gs.flatten.filter (fun x => decide (w p ≤ w x))).length ≤
          (E.filter (fun x => w p ≤ w x)).card := by
        rw [← List.toFinset_card_of_nodup (hflat.sublist (List.filter_sublist))]
        apply Finset.card_le_card
        intro x hx
        rw [List.mem_toFinset, List.mem_filter] at hx
        rw [Finset.mem_filter]
        exact ⟨(hlE x).1 (hgsub.subset hx.1), by simpa using hx.2⟩
      omega
    have hsplit : L.card + (E.filter (fun x => w p ≤ w x)).card = ℓ := by
      rw [hLdef, ← hE, show E.filter (fun x => w p ≤ w x) = E.filter (fun x => ¬ w x < w p) by
        ext x; simp [not_lt]]
      exact Finset.card_filter_add_card_filter_not _
    have hle1 : (E.filter (fun x => w x ≤ w p)).card = L.card + 1 := by
      rw [hLdef]
      have : E.filter (fun x => w x ≤ w p) = insert p (E.filter (fun x => w x < w p)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hx, hxp⟩
          rcases hxp.lt_or_eq with h | h
          · exact Or.inr ⟨hx, h⟩
          · exact Or.inl (hw h)
        · rintro (rfl | ⟨hx, h⟩)
          · exact ⟨hpE, le_refl _⟩
          · exact ⟨hx, h.le⟩
      rw [this, Finset.card_insert_of_notMem (by simp)]
    have hLE : L ⊆ E := by rw [hLdef]; exact Finset.filter_subset _ _
    have hLlight : ∀ x ∈ L, w x < w p := by
      intro x hx; rw [hLdef, Finset.mem_filter] at hx; exact hx.2
    have hnotL : ∀ x ∈ E, x ∉ L → w p ≤ w x := by
      intro x hx hxL
      rw [hLdef, Finset.mem_filter] at hxL
      push_neg at hxL
      exact hxL hx
    -- numerics: both sides are at most `7ℓ/10 + 3`, and the lower side is nonempty
    have ha1 : 1 ≤ L.card := by omega
    have h10a : 10 * L.card ≤ 7 * ℓ + 30 := by omega
    have h10b : 10 * (ℓ - L.card) ≤ 7 * ℓ + 30 := by omega
    have hgsl : gs.length = ℓ / 5 := by rw [hgslen, hllen]
    have harith : ∀ s : ℕ, 10 * s ≤ 7 * ℓ + 30 →
        ℓ / 5 * c5 + (K * (ℓ / 5) + (ℓ / 5 + (ℓ + K * s))) ≤ K * ℓ := by
      intro s hs
      exact arith_step c5 Cs K ℓ s hK hsmall hs
    by_cases hka : k ≤ L.card
    · simp only [if_pos hka]
      obtain ⟨hBc, hBL, hBcard, hBl⟩ := hsel L k (by omega) hka w hw
      refine ⟨?_, fun x hx => hLE (hBL hx), hBcard, ?_⟩
      · have := harith L.card h10a
        have hA' : A.card ≤ ℓ / 5 := by omega
        omega
      · intro i hi j hj hjn
        by_cases hjL : j ∈ L
        · exact hBl i hi j hjL hjn
        · exact lt_of_lt_of_le (hLlight i (hBL hi)) (hnotL j hj hjL)
    · simp only [if_neg hka]
      rw [cost_bind, eval_bind]
      simp only [MSTUB.DTree.cost, MSTUB.DTree.eval, add_zero]
      have hGcard : (E \ L).card = ℓ - L.card := by
        rw [Finset.card_sdiff_of_subset hLE, hE]
      obtain ⟨hBc, hBG, hBcard, hBl⟩ :=
        hsel (E \ L) (k - L.card) (by omega) (by omega) w hw
      set B := (sel (E \ L) (k - L.card)).eval w with hBdef
      refine ⟨?_, ?_, ?_, ?_⟩
      · have := harith (ℓ - L.card) h10b
        have hA' : A.card ≤ ℓ / 5 := by omega
        rw [hGcard] at hBc
        omega
      · intro x hx
        rcases Finset.mem_union.1 hx with h | h
        · exact hLE h
        · exact (Finset.mem_sdiff.1 (hBG h)).1
      · rw [Finset.card_union_of_disjoint]
        · omega
        · rw [Finset.disjoint_left]
          intro x hxL hxB
          exact (Finset.mem_sdiff.1 (hBG hxB)).2 hxL
      · intro i hi j hj hjn
        rw [Finset.mem_union, not_or] at hjn
        have hjG : j ∈ E \ L := Finset.mem_sdiff.2 ⟨hj, hjn.1⟩
        rcases Finset.mem_union.1 hi with h | h
        · exact lt_of_lt_of_le (hLlight i h) (hnotL j hj hjn.1)
        · exact hBl i h j hjG hjn.2
