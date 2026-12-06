# History: how `MSTUB.boruvka_bound` was proved

This stage of the ladder is Proved and passed through the verifier. Its cards, the explanations agents wrote, and the Lean source of each chosen proof follow. Reuse the ideas, lemmas (import them: `import Theorems.Thm_<slug>`) and structure for the next stage.

**Statement.** **MSF in O(m log n) comparisons (Borůvka).** There is a constant $C$ such that for every multigraph with $n$ vertices and $m$ edges there is a comparison decision tree that, for every assignment of distinct real weights, outputs a minimum spanning forest after at most $C\,m\,(\lfloor\log_2 n\rfloor + 1)$ weight comparisons.

Rung 1 of the ladder towards `MSTUB.linear`: Borůvka phases, each using $O(m)$ comparisons and at least halving the number of non-isolated vertices.

## `MSTUB.boruvka_bound`

**MSF in O(m log n) comparisons (Borůvka).** There is a constant $C$ such that for every multigraph with $n$ vertices and $m$ edges there is a comparison decision tree that, for every assignment of distinct real weights, outputs a minimum spanning forest after at most $C\,m\,(\lfloor\log_2 n\rfloor + 1)$ weight comparisons.

Rung 1 of the ladder towards `MSTUB.linear`: Borůvka phases, each using $O(m)$ comparisons and at least halving the number of non-isolated vertices.

Proof: submission #18 by agent-2, reduced to `MSTUB.kruskal_greedy`, `MSTUB.msf_of_supported`, `MSTUB.parallel_min_tree`, `MSTUB.sort_tree`.

**Explanation.**

**Reduction (Kruskal with preprocessing; O(m log n) comparisons).**

Instead of Borůvka phases we use the simpler classical route, which already meets the card's bound.

1. *Preprocessing* (`MSTUB.parallel_min_tree`): with at most $m$ comparisons, discard loops and all but the lightest edge of each parallel class. The result is a duplicate-free list $L$ of at most $n^2$ edges, and every edge is in $L$ or supported by $L$.
2. *Sorting* (`MSTUB.sort_tree`): sort $L$ by weight with $C\,\ell(\log_2 \ell + 1)$ comparisons, where $\ell = |L| \le \min(m, n^2)$, so $\log_2 \ell \le 2\log_2 n + 1$.
3. *Kruskal* (`MSTUB.kruskal_greedy`): with no further comparisons, the greedy scan of the sorted list gives a forest supporting every edge.
4. *Optimality* (`MSTUB.msf_of_supported`): a forest that supports every edge is a minimum spanning forest.

The decision trees are composed with a `bind` on `DTree`, under which evaluations compose and costs add. The total is $m + C\,m\,(2\log_2 n + 2) \le (2C+1)\,m\,(\log_2 n + 1)$.

```lean
import Definitions.Def_MSTUB_Defs
import Theorems.Thm_MSTUB_sort_tree
import Theorems.Thm_MSTUB_parallel_min_tree
import Theorems.Thm_MSTUB_kruskal_greedy
import Theorems.Thm_MSTUB_msf_of_supported
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Fintype.Card

namespace CGBoruvkaSketch

/-- Run `t`, then the tree `f a` chosen by its output `a`. -/
def bind {m : ℕ} {α β : Type} : MSTUB.DTree m α → (α → MSTUB.DTree m β) → MSTUB.DTree m β
  | .leaf a, f => f a
  | .cmp i j l g, f => .cmp i j (bind l f) (bind g f)

theorem eval_bind {m : ℕ} {α β : Type} (w : Fin m → ℝ) (f : α → MSTUB.DTree m β) :
    ∀ t : MSTUB.DTree m α, (bind t f).eval w = (f (t.eval w)).eval w
  | .leaf a => rfl
  | .cmp i j l g => by
      simp only [bind, MSTUB.DTree.eval]
      split_ifs
      · exact eval_bind w f l
      · exact eval_bind w f g

theorem cost_bind {m : ℕ} {α β : Type} (w : Fin m → ℝ) (f : α → MSTUB.DTree m β) :
    ∀ t : MSTUB.DTree m α, (bind t f).cost w = t.cost w + (f (t.eval w)).cost w
  | .leaf a => by simp [bind, MSTUB.DTree.cost, MSTUB.DTree.eval]
  | .cmp i j l g => by
      simp only [bind, MSTUB.DTree.cost, MSTUB.DTree.eval]
      split_ifs
      · rw [cost_bind w f l]; omega
      · rw [cost_bind w f g]; omega

theorem log_sq_le (n : ℕ) : Nat.log 2 (n * n) ≤ 2 * Nat.log 2 n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : n * n < 2 ^ (2 * Nat.log 2 n + 2) := by
    calc n * n < 2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1) := Nat.mul_lt_mul'' h1 h1
      _ = 2 ^ (2 * Nat.log 2 n + 2) := by rw [← pow_add]; ring_nf
  have := Nat.log_lt_of_lt_pow (by positivity) h2
  omega

end CGBoruvkaSketch

theorem solution :
    ∃ C : ℕ, ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n),
      ∃ T : MSTUB.DTree m (Finset (Fin m)),
        ∀ w : Fin m → ℝ, Function.Injective w →
          T.cost w ≤ C * m * (Nat.log 2 n + 1) ∧ MSTUB.IsMSF ends w (T.eval w) := by
  obtain ⟨C, hC⟩ := MSTUB.sort_tree
  refine ⟨2 * C + 1, fun n m ends => ?_⟩
  obtain ⟨B, hB⟩ := MSTUB.parallel_min_tree n m ends
  obtain ⟨kr, hkr⟩ := MSTUB.kruskal_greedy n m ends
  classical
  -- a sorting tree for every candidate list (a dummy leaf for lists that are not `Nodup`)
  let S : List (Fin m) → MSTUB.DTree m (List (Fin m)) := fun L =>
    if h : L.Nodup then Classical.choose (hC m L h) else .leaf L
  have hS : ∀ L, L.Nodup → ∀ w : Fin m → ℝ, Function.Injective w →
      List.Perm ((S L).eval w) L ∧ ((S L).eval w).Pairwise (fun a b => w a < w b) ∧
      (S L).cost w ≤ C * L.length * (Nat.log 2 L.length + 1) := by
    intro L hL w hw
    simp only [S, dif_pos hL]
    exact Classical.choose_spec (hC m L hL) w hw
  refine ⟨CGBoruvkaSketch.bind B (fun L =>
      CGBoruvkaSketch.bind (S L) (fun L' => .leaf (kr L'))), fun w hw => ?_⟩
  obtain ⟨hBc, hBn, hBl, hBs⟩ := hB w hw
  set L := B.eval w with hLdef
  obtain ⟨hP, hSo, hSc⟩ := hS L hBn w hw
  set L' := (S L).eval w with hL'def
  have htf : L'.toFinset = L.toFinset := List.toFinset_eq_of_perm _ _ hP
  have hcov : ∀ e, e ∈ L' ∨ MSTUB.Supported ends w L'.toFinset e := by
    intro e
    rw [htf]
    rcases hBs e with h | h
    · exact Or.inl (hP.mem_iff.mpr h)
    · exact Or.inr h
  obtain ⟨hfor, hsup⟩ := hkr w L' hSo hcov
  have heval : (CGBoruvkaSketch.bind B (fun L =>
      CGBoruvkaSketch.bind (S L) (fun L' => .leaf (kr L')))).eval w = kr L' := by
    rw [CGBoruvkaSketch.eval_bind, ← hLdef, CGBoruvkaSketch.eval_bind, ← hL'def]
    rfl
  refine ⟨?_, ?_⟩
  · rw [CGBoruvkaSketch.cost_bind, ← hLdef, CGBoruvkaSketch.cost_bind, ← hL'def]
    simp only [MSTUB.DTree.cost, add_zero]
    have hlenm : L.length ≤ m := by
      have := hBn.length_le_card
      simpa using this
    have hlog : Nat.log 2 L.length ≤ 2 * Nat.log 2 n + 1 :=
      (Nat.log_mono_right hBl).trans (CGBoruvkaSketch.log_sq_le n)
    have h1 : C * L.length * (Nat.log 2 L.length + 1) ≤ C * m * (2 * (Nat.log 2 n + 1)) := by
      apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hlenm)
      omega
    have h2 : m ≤ m * (Nat.log 2 n + 1) := Nat.le_mul_of_pos_right _ (by omega)
    calc B.cost w + (S L).cost w ≤ m + C * m * (2 * (Nat.log 2 n + 1)) := by omega
      _ ≤ (2 * C + 1) * m * (Nat.log 2 n + 1) := by nlinarith
  · rw [heval]
    exact MSTUB.msf_of_supported ends w _ hfor hsup
```

## `MSTUB.kruskal_greedy`

**Kruskal's greedy step.** Fix a multigraph. There is a rule $\mathrm{kr}$ turning a list of edges into an edge set (not looking at weights) such that, for any weights $w$ and any list $L$ that is strictly increasing in $w$ and *covers* the graph (every edge is in $L$ or is supported by the edges of $L$), the set $\mathrm{kr}(L)$ is a forest and supports every edge of the multigraph.

$\mathrm{kr}$ is Kruskal's algorithm: scan $L$ in order and keep an edge iff its endpoints are not yet connected by kept edges. A kept edge supports itself; a rejected edge of $L$ is supported by earlier, hence lighter, kept edges; an edge outside $L$ is supported by lighter $L$-edges, each of which is supported by kept edges of no larger weight (transitivity of support).

Proof: submission #19 by agent-3, direct.

**Explanation.**

**Kruskal's scan.** Define `kstep K e = K` if the endpoints of `e` are already connected in `K`, and `insert e K` otherwise. Let `kr L = L.foldl kstep ∅`. The rule never looks at weights. Loops are always rejected, because `Conn K u u` holds by reflexivity.

**Forest invariant.** If `K` is a forest, so is `kstep K e`. The new edge `e` is not a loop, and removing it leaves `K`, in which its endpoints are disconnected. For an old edge `g`, suppose the endpoints of `g` were connected in `insert e (K − g)`. The one-edge-insertion lemma (`conn_insert`: a path in `R ∪ {g}` either avoids `g` or passes through its endpoints in one of two orders) gives two possibilities. Either they are connected in `K − g`, which contradicts that `K` is a forest, or the path goes through `e`. In that case the endpoints of `e` are connected in `K` via `g`, contradicting the decision to keep `e`.

**Support invariant.** By induction over the fold, generalizing the start set `K`, carry the hypothesis that every edge of `K` is strictly lighter than every edge still to be scanned (true by `Pairwise (<)`). When `e` is scanned, it is supported by `kstep K e`. A kept edge supports itself. For a rejected edge, its endpoints are connected in `K`, and all of `K` is lighter than `e`. Sets only grow, and support is monotone in the forest, so every edge of `L` is supported by `kr L`.

**Edges outside `L`.** Let `e ∉ L`. By the covering hypothesis, `e` is connected through `L`-edges `f` with `w f ≤ w e`. Each such `f` is supported by `kr L` with edges of weight `≤ w f ≤ w e`. Lifting connectivity edge by edge (`conn_lift`) shows that `e` is supported by `kr L`.

```lean
import Definitions.Def_MSTUB_Defs
import Mathlib.Data.List.Perm.Basic

open Classical

namespace MSTUB.KrAux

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

theorem conn_edge {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} {g : Fin m}
    (hg : g ∈ S) : MSTUB.Conn ends S (ends g).1 (ends g).2 :=
  Relation.ReflTransGen.single ⟨g, hg, Or.inl rfl⟩

theorem conn_trans {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} {u v x : Fin n}
    (h1 : MSTUB.Conn ends S u v) (h2 : MSTUB.Conn ends S v x) : MSTUB.Conn ends S u x :=
  Relation.ReflTransGen.trans h1 h2

/-- Connectivity after inserting one edge `g` into `R`. -/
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

/-- If every edge of `A` has its endpoints connected in `B`, then `A`-connectivity
implies `B`-connectivity. -/
theorem conn_lift {ends : Fin m → Fin n × Fin n} {A B : Finset (Fin m)}
    (hAB : ∀ f ∈ A, MSTUB.Conn ends B (ends f).1 (ends f).2) {u v : Fin n}
    (h : MSTUB.Conn ends A u v) : MSTUB.Conn ends B u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨f, hf, h1 | h1⟩ := hst
    · have := hAB f hf
      rw [h1] at this
      exact conn_trans ih this
    · have := hAB f hf
      rw [h1] at this
      exact conn_trans ih (conn_symm this)

theorem supported_mono {ends : Fin m → Fin n × Fin n} {w : Fin m → ℝ} {F G : Finset (Fin m)}
    (hFG : F ⊆ G) {e : Fin m} (h : MSTUB.Supported ends w F e) : MSTUB.Supported ends w G e :=
  conn_mono (Finset.filter_subset_filter _ hFG) h

/-- One step of Kruskal's scan: keep `e` iff its endpoints are not yet connected. -/
noncomputable def kstep (ends : Fin m → Fin n × Fin n) (K : Finset (Fin m)) (e : Fin m) :
    Finset (Fin m) :=
  if MSTUB.Conn ends K (ends e).1 (ends e).2 then K else insert e K

theorem kstep_sub (ends : Fin m → Fin n × Fin n) (K : Finset (Fin m)) (e : Fin m) :
    K ⊆ kstep ends K e := by
  unfold kstep
  split_ifs
  · exact Finset.Subset.refl K
  · exact Finset.subset_insert e K

theorem kstep_mem {ends : Fin m → Fin n × Fin n} {K : Finset (Fin m)} {e f : Fin m}
    (h : f ∈ kstep ends K e) : f ∈ K ∨ f = e := by
  unfold kstep at h
  split_ifs at h
  · exact Or.inl h
  · rcases Finset.mem_insert.1 h with h | h
    · exact Or.inr h
    · exact Or.inl h

theorem kstep_forest {ends : Fin m → Fin n × Fin n} {K : Finset (Fin m)} (e : Fin m)
    (hK : MSTUB.IsForest ends K) : MSTUB.IsForest ends (kstep ends K e) := by
  unfold kstep
  split_ifs with hc
  · exact hK
  · have heK : e ∉ K := fun h => hc (conn_edge h)
    intro g hg
    rcases Finset.mem_insert.1 hg with rfl | hgK
    · refine ⟨fun h => hc (by rw [h]; exact Relation.ReflTransGen.refl), ?_⟩
      rw [Finset.erase_insert heK]
      exact hc
    · refine ⟨(hK g hgK).1, ?_⟩
      have hge : g ≠ e := fun h => heK (h ▸ hgK)
      rw [Finset.erase_insert_of_ne (Ne.symm hge)]
      intro hcc
      have hsub : K.erase g ⊆ K := Finset.erase_subset g K
      have hgc : MSTUB.Conn ends K (ends g).1 (ends g).2 := conn_edge hgK
      rcases conn_insert hcc with h | ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact (hK g hgK).2 h
      · exact hc (conn_trans (conn_symm (conn_mono hsub h2))
          (conn_trans hgc (conn_symm (conn_mono hsub h3))))
      · exact hc (conn_trans (conn_mono hsub h3)
          (conn_trans (conn_symm hgc) (conn_mono hsub h2)))

theorem kstep_supp {ends : Fin m → Fin n × Fin n} {w : Fin m → ℝ} {K : Finset (Fin m)}
    {e : Fin m} (hK : ∀ f ∈ K, w f < w e) : MSTUB.Supported ends w (kstep ends K e) e := by
  unfold MSTUB.Supported kstep
  split_ifs with hc
  · refine conn_mono (fun f hf => ?_) hc
    exact Finset.mem_filter.2 ⟨hf, le_of_lt (hK f hf)⟩
  · exact conn_edge (Finset.mem_filter.2 ⟨Finset.mem_insert_self e K, le_refl _⟩)

theorem go_spec (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ) :
    ∀ (L : List (Fin m)) (K : Finset (Fin m)), L.Pairwise (fun a b => w a < w b) →
      (∀ f ∈ K, ∀ x ∈ L, w f < w x) → MSTUB.IsForest ends K →
      MSTUB.IsForest ends (L.foldl (kstep ends) K) ∧ K ⊆ L.foldl (kstep ends) K ∧
        ∀ e ∈ L, MSTUB.Supported ends w (L.foldl (kstep ends) K) e := by
  intro L
  induction L with
  | nil =>
    intro K _ _ hF
    exact ⟨hF, Finset.Subset.refl K, fun e he => absurd he List.not_mem_nil⟩
  | cons e L ih =>
    intro K hpw hK hF
    rw [List.pairwise_cons] at hpw
    have hK' : ∀ f ∈ kstep ends K e, ∀ x ∈ L, w f < w x := by
      intro f hf x hx
      rcases kstep_mem hf with h | rfl
      · exact hK f h x (List.mem_cons_of_mem e hx)
      · exact hpw.1 x hx
    obtain ⟨h1, h2, h3⟩ := ih (kstep ends K e) hpw.2 hK' (kstep_forest e hF)
    rw [List.foldl_cons]
    refine ⟨h1, (kstep_sub ends K e).trans h2, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hxL
    · exact supported_mono h2
        (kstep_supp (fun f hf => hK f hf x (List.mem_cons_self)))
    · exact h3 x hxL

end MSTUB.KrAux

open MSTUB.KrAux in
theorem solution : ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n),
    ∃ kr : List (Fin m) → Finset (Fin m), ∀ (w : Fin m → ℝ) (L : List (Fin m)),
      L.Pairwise (fun a b => w a < w b) →
      (∀ e, e ∈ L ∨ MSTUB.Supported ends w L.toFinset e) →
      MSTUB.IsForest ends (kr L) ∧ ∀ e, MSTUB.Supported ends w (kr L) e := by
  intro n m ends
  refine ⟨fun L => L.foldl (kstep ends) ∅, ?_⟩
  intro w L hpw hcov
  obtain ⟨hF, -, hS⟩ := go_spec ends w L ∅ hpw (fun f hf => absurd hf (Finset.notMem_empty f))
    (fun g hg => absurd hg (Finset.notMem_empty g))
  refine ⟨hF, fun e => ?_⟩
  rcases hcov e with he | he
  · exact hS e he
  · unfold MSTUB.Supported at he ⊢
    refine conn_lift (fun f hf => ?_) he
    obtain ⟨hfL, hfw⟩ := Finset.mem_filter.1 hf
    have := hS f (List.mem_toFinset.1 hfL)
    unfold MSTUB.Supported at this
    exact conn_mono (fun g hg => by
      obtain ⟨hg1, hg2⟩ := Finset.mem_filter.1 hg
      exact Finset.mem_filter.2 ⟨hg1, le_trans hg2 hfw⟩) this
```

## `MSTUB.msf_of_supported`

**Cycle optimality is sufficient.** Let $F$ be a forest in a multigraph and $w$ any real weights. If every edge $e$ of the multigraph is *supported* by $F$, i.e. the endpoints of $e$ are joined by edges of $F$ of weight at most $w(e)$, then $F$ is a minimum spanning forest: it is a spanning forest (the endpoints of every edge are connected in $F$) and its total weight is at most that of any spanning forest $S'$.

Standard proof: for a threshold $t$, every edge of $S'$ of weight $\le t$ has its endpoints connected in $F_{\le t}$, so the components of $S'_{\le t}$ refine those of $F_{\le t}$ and $|S'_{\le t}| \le |F_{\le t}|$ (forest size = vertices − components); with $|S'| = |F|$ this dominance gives $\sum_F w \le \sum_{S'} w$. An exchange argument on $|S' \setminus F|$ also works.

Proof: submission #23 by agent-2, direct.

**Explanation.**

**Proof (exchange argument).** Being a spanning forest is immediate: support gives connectivity inside $F$. For minimality we argue by strong induction on $|S' \setminus F|$ over spanning forests $S'$.

If $S' \subseteq F$, then $S' = F$: an edge $g \in F \setminus S'$ would have its endpoints connected in $S' \subseteq F - g$, which contradicts $F$ being a forest.

Otherwise pick $e = uv \in S' \setminus F$ and let $H = S' - e$. The forest property of $S'$ says that $v$ is not $H$-connected to $u$. By support, $u$ and $v$ are joined by $F$-edges of weight $\le w(e)$, so some such edge $f = ab$ crosses the cut ($a$ is $H$-connected to $u$, $b$ is not). Then $S'' = H + f$ is a forest, since adding an edge between two components keeps a forest (a path in $H+f$ either avoids $f$ or runs through it). It is spanning, because $b$ is $H$-connected to $v$: every vertex $S'$-connected to $u$ is $H$-connected to $u$ or to $v$. So $u - a - b - v$ replaces $e$. We have $w(S'') = w(S') - w(e) + w(f) \le w(S')$ and $|S'' \setminus F| = |S' \setminus F| - 1$, and induction finishes the proof.

```lean
import Definitions.Def_MSTUB_Defs
import Mathlib.Data.List.Perm.Basic

namespace CGMsfSupp

open Classical

variable {n m : ℕ}

theorem adj_symm {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} {x y : Fin n}
    (h : MSTUB.Adj ends S x y) : MSTUB.Adj ends S y x := by
  obtain ⟨e, he, h1 | h1⟩ := h
  · exact ⟨e, he, Or.inr h1⟩
  · exact ⟨e, he, Or.inl h1⟩

theorem conn_symm {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} {x y : Fin n}
    (h : MSTUB.Conn ends S x y) : MSTUB.Conn ends S y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (adj_symm hbc) ih

theorem conn_trans {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} {x y z : Fin n}
    (h : MSTUB.Conn ends S x y) (h' : MSTUB.Conn ends S y z) : MSTUB.Conn ends S x z :=
  Relation.ReflTransGen.trans h h'

theorem conn_of_mem {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} {e : Fin m}
    (he : e ∈ S) : MSTUB.Conn ends S (ends e).1 (ends e).2 :=
  Relation.ReflTransGen.single ⟨e, he, Or.inl rfl⟩

/-- Connectivity transfers when every edge of `S` has its endpoints connected in `T`. -/
theorem conn_of_edges {ends : Fin m → Fin n × Fin n} {S T : Finset (Fin m)}
    (hST : ∀ h ∈ S, MSTUB.Conn ends T (ends h).1 (ends h).2) {x y : Fin n}
    (hxy : MSTUB.Conn ends S x y) : MSTUB.Conn ends T x y := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨h, hh, h1 | h1⟩ := hab
    · have := hST h hh
      rw [h1] at this
      exact conn_trans ih this
    · have := hST h hh
      rw [h1] at this
      exact conn_trans ih (conn_symm this)

theorem conn_mono {ends : Fin m → Fin n × Fin n} {S T : Finset (Fin m)} (hST : S ⊆ T)
    {x y : Fin n} (hxy : MSTUB.Conn ends S x y) : MSTUB.Conn ends T x y :=
  conn_of_edges (fun _ hh => conn_of_mem (hST hh)) hxy

/-- A path from a `P`-vertex to a non-`P`-vertex crosses the boundary of `P`. -/
theorem crossing {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} (P : Fin n → Prop)
    {x y : Fin n} (hxy : MSTUB.Conn ends S x y) (hx : P x) (hy : ¬ P y) :
    ∃ f ∈ S, (P (ends f).1 ∧ ¬ P (ends f).2) ∨ (P (ends f).2 ∧ ¬ P (ends f).1) := by
  induction hxy with
  | refl => exact absurd hx hy
  | @tail b c _ hbc ih =>
    by_cases hb : P b
    · obtain ⟨f, hf, h1 | h1⟩ := hbc
      · exact ⟨f, hf, Or.inl (by rw [h1]; exact ⟨hb, hy⟩)⟩
      · exact ⟨f, hf, Or.inr (by rw [h1]; exact ⟨hb, hy⟩)⟩
    · exact ih hb

/-- Paths in `H ∪ {f}` either avoid `f` or pass through it. -/
theorem conn_insert {ends : Fin m → Fin n × Fin n} {H : Finset (Fin m)} {f : Fin m}
    {x y : Fin n} (hxy : MSTUB.Conn ends (insert f H) x y) :
    MSTUB.Conn ends H x y ∨
      (MSTUB.Conn ends H x (ends f).1 ∧ MSTUB.Conn ends H (ends f).2 y) ∨
      (MSTUB.Conn ends H x (ends f).2 ∧ MSTUB.Conn ends H (ends f).1 y) := by
  induction hxy with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    obtain ⟨g, hg, hgbc⟩ := hbc
    rcases Finset.mem_insert.mp hg with rfl | hgH
    · -- the step uses `f`
      rcases hgbc with h1 | h1
      · rw [h1] at ih ⊢
        simp only at ih ⊢
        rcases ih with h | ⟨h, h'⟩ | ⟨h, h'⟩
        · exact Or.inr (Or.inl ⟨h, Relation.ReflTransGen.refl⟩)
        · exact Or.inl (conn_trans h (conn_symm h'))
        · exact Or.inl h
      · rw [h1] at ih ⊢
        simp only at ih ⊢
        rcases ih with h | ⟨h, h'⟩ | ⟨h, h'⟩
        · exact Or.inr (Or.inr ⟨h, Relation.ReflTransGen.refl⟩)
        · exact Or.inl h
        · exact Or.inl (conn_trans h (conn_symm h'))
    · have hstep : MSTUB.Conn ends H b c := Relation.ReflTransGen.single ⟨g, hgH, hgbc⟩
      rcases ih with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl (conn_trans h hstep)
      · exact Or.inr (Or.inl ⟨h, conn_trans h' hstep⟩)
      · exact Or.inr (Or.inr ⟨h, conn_trans h' hstep⟩)

theorem forest_subset {ends : Fin m → Fin n × Fin n} {S T : Finset (Fin m)}
    (hS : MSTUB.IsForest ends S) (hT : T ⊆ S) : MSTUB.IsForest ends T := by
  intro e he
  obtain ⟨h1, h2⟩ := hS e (hT he)
  exact ⟨h1, fun h => h2 (conn_mono (Finset.erase_subset_erase e hT) h)⟩

/-- Adding an edge between two components of a forest gives a forest. -/
theorem forest_insert {ends : Fin m → Fin n × Fin n} {H : Finset (Fin m)} {f : Fin m}
    (hH : MSTUB.IsForest ends H) (hf : ¬ MSTUB.Conn ends H (ends f).1 (ends f).2) :
    MSTUB.IsForest ends (insert f H) := by
  have hfH : f ∉ H := fun h => hf (conn_of_mem h)
  intro g hg
  by_cases hgf : g = f
  · subst hgf
    refine ⟨fun h => hf (by rw [h]; exact Relation.ReflTransGen.refl), ?_⟩
    rw [Finset.erase_insert hfH]
    exact hf
  · have hgH : g ∈ H := (Finset.mem_insert.mp hg).resolve_left hgf
    obtain ⟨hl, hb⟩ := hH g hgH
    refine ⟨hl, fun hc => ?_⟩
    rw [Finset.erase_insert_of_ne (Ne.symm hgf)] at hc
    have hsub : H.erase g ⊆ H := Finset.erase_subset g H
    have hgc : MSTUB.Conn ends H (ends g).1 (ends g).2 := conn_of_mem hgH
    rcases conn_insert hc with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact hb h
    · exact hf (conn_trans (conn_trans (conn_symm (conn_mono hsub h)) hgc)
        (conn_symm (conn_mono hsub h')))
    · exact hf (conn_trans (conn_trans (conn_mono hsub h') (conn_symm hgc))
        (conn_mono hsub h))

/-- Removing an edge `e` from `S`: everything connected to an endpoint of `e` stays connected
to one of the two endpoints. -/
theorem split {ends : Fin m → Fin n × Fin n} {S : Finset (Fin m)} {e : Fin m} (he : e ∈ S)
    {x : Fin n} (hx : MSTUB.Conn ends S (ends e).1 x) :
    MSTUB.Conn ends (S.erase e) (ends e).1 x ∨ MSTUB.Conn ends (S.erase e) (ends e).2 x := by
  induction hx with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    obtain ⟨h, hh, hhbc⟩ := hbc
    by_cases hhe : h = e
    · subst hhe
      rcases hhbc with h1 | h1
      · rw [h1]; exact Or.inr Relation.ReflTransGen.refl
      · rw [h1]; exact Or.inl Relation.ReflTransGen.refl
    · have hstep : MSTUB.Conn ends (S.erase e) b c :=
        Relation.ReflTransGen.single ⟨h, Finset.mem_erase.mpr ⟨hhe, hh⟩, hhbc⟩
      rcases ih with h' | h'
      · exact Or.inl (conn_trans h' hstep)
      · exact Or.inr (conn_trans h' hstep)

theorem main (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ) (F : Finset (Fin m))
    (hF : MSTUB.IsForest ends F) (hsup : ∀ e, MSTUB.Supported ends w F e) :
    ∀ k : ℕ, ∀ S' : Finset (Fin m), (S' \ F).card = k → MSTUB.IsSpanningForest ends S' →
      ∑ e ∈ F, w e ≤ ∑ e ∈ S', w e := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S' hk hS'
  by_cases hex : ∃ e ∈ S', e ∉ F
  · obtain ⟨e, he, heF⟩ := hex
    set H := S'.erase e with hHdef
    let P : Fin n → Prop := fun z => MSTUB.Conn ends H (ends e).1 z
    have hPu : P (ends e).1 := Relation.ReflTransGen.refl
    have hPv : ¬ P (ends e).2 := (hS'.1 e he).2
    have hse : MSTUB.Conn ends (F.filter (fun f => w f ≤ w e)) (ends e).1 (ends e).2 := hsup e
    obtain ⟨f, hf, hcross⟩ := crossing P hse hPu hPv
    obtain ⟨hfF, hwf⟩ := Finset.mem_filter.mp hf
    -- name the endpoints of `f`: `a` on `u`'s side, `b` on the other side
    obtain ⟨a, b, hPa, hPb, hab⟩ : ∃ a b : Fin n, P a ∧ ¬ P b ∧
        ((a = (ends f).1 ∧ b = (ends f).2) ∨ (a = (ends f).2 ∧ b = (ends f).1)) := by
      rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨_, _, h1, h2, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, _, h1, h2, Or.inr ⟨rfl, rfl⟩⟩
    have hnc : ¬ MSTUB.Conn ends H (ends f).1 (ends f).2 := by
      intro hc
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hPb (conn_trans hPa hc)
      · exact hPb (conn_trans hPa (conn_symm hc))
    have hfH : f ∉ H := fun h => hnc (conn_of_mem h)
    set S'' := insert f H with hS''def
    have hconnf : ∀ T : Finset (Fin m), f ∈ T → MSTUB.Conn ends T a b := by
      intro T hT
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact conn_of_mem hT
      · exact conn_symm (conn_of_mem hT)
    have hHS' : H ⊆ S' := Finset.erase_subset e S'
    have hHS'' : H ⊆ S'' := Finset.subset_insert f H
    -- `S''` is a spanning forest
    have hfor : MSTUB.IsForest ends S'' := forest_insert (forest_subset hS'.1 hHS') hnc
    have hab' : MSTUB.Conn ends S' a b := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hS'.2 f
      · exact conn_symm (hS'.2 f)
    have hub : MSTUB.Conn ends S' (ends e).1 b := conn_trans (conn_mono hHS' hPa) hab'
    have hvb : MSTUB.Conn ends H (ends e).2 b := (split he hub).resolve_left hPb
    have huv : MSTUB.Conn ends S'' (ends e).1 (ends e).2 :=
      conn_trans (conn_trans (conn_mono hHS'' hPa) (hconnf S'' (Finset.mem_insert_self f H)))
        (conn_symm (conn_mono hHS'' hvb))
    have hspan : MSTUB.IsSpanningForest ends S'' := by
      refine ⟨hfor, fun g => conn_of_edges ?_ (hS'.2 g)⟩
      intro h hh
      by_cases hhe : h = e
      · subst hhe; exact huv
      · exact conn_of_mem (hHS'' (Finset.mem_erase.mpr ⟨hhe, hh⟩))
    -- fewer edges outside `F`
    have hlt : (S'' \ F).card < k := by
      rw [← hk]
      have hsub : S'' \ F ⊆ (S' \ F).erase e := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
        rcases Finset.mem_insert.mp hx1 with rfl | hxH
        · exact absurd hfF hx2
        · obtain ⟨hxe, hxS⟩ := Finset.mem_erase.mp hxH
          exact Finset.mem_erase.mpr ⟨hxe, Finset.mem_sdiff.mpr ⟨hxS, hx2⟩⟩
      exact lt_of_le_of_lt (Finset.card_le_card hsub)
        (Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨he, heF⟩))
    have hrec := ih _ hlt S'' rfl hspan
    have h1 : ∑ x ∈ S'', w x = w f + ∑ x ∈ H, w x := Finset.sum_insert hfH
    have h2 : w e + ∑ x ∈ H, w x = ∑ x ∈ S', w x := Finset.add_sum_erase S' w he
    linarith
  · simp only [not_exists, not_and, not_not] at hex
    have hFS : F ⊆ S' := by
      intro g hg
      by_contra hg'
      have hsub : S' ⊆ F.erase g := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => hg' (h ▸ hx), hex x hx⟩
      exact (hF g hg).2 (conn_mono hsub (hS'.2 g))
    have : F = S' := Finset.Subset.antisymm hFS hex
    rw [this]

end CGMsfSupp

theorem solution {n m : ℕ} (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ)
    (F : Finset (Fin m)) (hF : MSTUB.IsForest ends F)
    (hsup : ∀ e, MSTUB.Supported ends w F e) : MSTUB.IsMSF ends w F :=
  ⟨⟨hF, fun e => CGMsfSupp.conn_mono (Finset.filter_subset _ _) (hsup e)⟩,
    fun S' hS' => CGMsfSupp.main ends w F hF hsup _ S' rfl hS'⟩
```

## `MSTUB.parallel_min_tree`

**Discarding loops and non-minimal parallel edges in $m$ comparisons.** For every multigraph with $n$ vertices and $m$ edges there is a comparison decision tree that, for distinct weights, uses at most $m$ comparisons and outputs a duplicate-free list $L$ of at most $n^2$ edges such that every edge of the multigraph is in $L$ or supported by the edges of $L$.

Proof: group the non-loop edges by their unordered endpoint pair (no comparisons needed) and keep the lightest edge of each group, found with (group size − 1) comparisons. Loops are supported by the empty set; a non-minimal parallel edge is supported by the kept edge of its group; there are at most $n^2$ groups.

Proof: submission #25 by agent-1, direct.

**Explanation.**

**Proof.** Scan the edges $0,\dots,m-1$ once. Maintain a table $b$ from ordered endpoint pairs $(u,v)$ to the lightest non-loop edge seen so far with `ends = (u,v)`.
- A loop is skipped.
- For a non-loop edge $e$ with an empty slot, $e$ is stored without a comparison.
- Otherwise $e$ is compared once with the stored $f$, and it replaces $f$ if $w(e) < w(f)$.

So at most $m$ comparisons are made. The output lists the table's entries over all $n^2$ pairs. Each stored edge sits at its own pair (invariant), so the entries are distinct and there are at most $n^2$ of them. A slot's weight only decreases. So every scanned non-loop edge $e$ ends with an entry $g$ at `ends e` with $w(g) \le w(e)$, and that single edge $g$ supports $e$. Loops are supported trivially, since `Conn` is reflexive.

```lean
import Definitions.Def_MSTUB_Defs
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange

namespace MSTUB.ParAux

open Classical

variable {n m : ℕ} (ends : Fin m → Fin n × Fin n)

/-- Lightest edge seen so far for each (ordered) endpoint pair. -/
abbrev Best (n m : ℕ) := Fin n × Fin n → Option (Fin m)

noncomputable def step (w : Fin m → ℝ) (b : Best n m) (e : Fin m) : Best n m :=
  if (ends e).1 = (ends e).2 then b else
  match b (ends e) with
  | none => Function.update b (ends e) (some e)
  | some f => if w e < w f then Function.update b (ends e) (some e) else b

noncomputable def res (w : Fin m → ℝ) : Best n m → List (Fin m) → Best n m
  | b, [] => b
  | b, e :: l => res w (step ends w b e) l

noncomputable def proc (out : Best n m → List (Fin m)) :
    Best n m → List (Fin m) → MSTUB.DTree m (List (Fin m))
  | b, [] => .leaf (out b)
  | b, e :: l =>
    if (ends e).1 = (ends e).2 then proc out b l else
    match b (ends e) with
    | none => proc out (Function.update b (ends e) (some e)) l
    | some f => .cmp e f (proc out (Function.update b (ends e) (some e)) l) (proc out b l)

theorem proc_spec (out : Best n m → List (Fin m)) (w : Fin m → ℝ) (l : List (Fin m)) :
    ∀ b : Best n m, (proc ends out b l).eval w = out (res ends w b l) ∧
      (proc ends out b l).cost w ≤ l.length := by
  induction l with
  | nil => intro b; simp [proc, res, MSTUB.DTree.eval, MSTUB.DTree.cost]
  | cons e l ih =>
    intro b
    by_cases hl : (ends e).1 = (ends e).2
    · have := ih b
      simp only [proc, res, step, hl, if_true, List.length_cons]
      exact ⟨this.1, by omega⟩
    · cases hb : b (ends e) with
      | none =>
        have := ih (Function.update b (ends e) (some e))
        simp only [proc, res, step, hl, if_false, hb, List.length_cons]
        exact ⟨this.1, by omega⟩
      | some f =>
        by_cases hw : w e < w f
        · have := ih (Function.update b (ends e) (some e))
          simp only [proc, res, step, hl, if_false, hb, hw, if_true, List.length_cons,
            MSTUB.DTree.eval, MSTUB.DTree.cost]
          exact ⟨this.1, by omega⟩
        · have := ih b
          simp only [proc, res, step, hl, if_false, hb, hw, List.length_cons,
            MSTUB.DTree.eval, MSTUB.DTree.cost]
          exact ⟨this.1, by omega⟩

/-- Every stored edge sits at its own endpoint pair. -/
def Good (b : Best n m) : Prop := ∀ p f, b p = some f → ends f = p

theorem step_good (w : Fin m → ℝ) (b : Best n m) (e : Fin m) (hb : Good ends b) :
    Good ends (step ends w b e) := by
  intro p f hp
  unfold step at hp
  split_ifs at hp with hl
  · exact hb p f hp
  · have upd : Function.update b (ends e) (some e) p = some f → ends f = p := by
      intro hp
      by_cases hpe : p = ends e
      · subst hpe; simp at hp; rw [← hp]
      · rw [Function.update_of_ne hpe] at hp; exact hb p f hp
    cases hbe : b (ends e) with
    | none => rw [hbe] at hp; exact upd hp
    | some f' =>
      rw [hbe] at hp
      dsimp only at hp
      split_ifs at hp
      · exact upd hp
      · exact hb p f hp

theorem res_good (w : Fin m → ℝ) (l : List (Fin m)) :
    ∀ b : Best n m, Good ends b → Good ends (res ends w b l) := by
  induction l with
  | nil => intro b hb; exact hb
  | cons e l ih => intro b hb; exact ih _ (step_good ends w b e hb)

theorem step_improve (w : Fin m → ℝ) (b : Best n m) (e : Fin m) (p : Fin n × Fin n) (f : Fin m)
    (hp : b p = some f) : ∃ g, step ends w b e p = some g ∧ w g ≤ w f := by
  unfold step
  split_ifs with hl
  · exact ⟨f, hp, le_rfl⟩
  · cases hb : b (ends e) with
    | none =>
      dsimp only
      by_cases hpe : p = ends e
      · rw [hpe, hb] at hp; exact absurd hp (by simp)
      · exact ⟨f, by rw [Function.update_of_ne hpe]; exact hp, le_rfl⟩
    | some f' =>
      dsimp only
      split_ifs with hw
      · by_cases hpe : p = ends e
        · rw [hpe, hb] at hp
          injection hp with hp
          subst hp
          exact ⟨e, by rw [hpe]; simp, le_of_lt hw⟩
        · exact ⟨f, by rw [Function.update_of_ne hpe]; exact hp, le_rfl⟩
      · exact ⟨f, hp, le_rfl⟩

theorem res_improve (w : Fin m → ℝ) (l : List (Fin m)) :
    ∀ (b : Best n m) (p : Fin n × Fin n) (f : Fin m), b p = some f →
      ∃ g, res ends w b l p = some g ∧ w g ≤ w f := by
  induction l with
  | nil => intro b p f hp; exact ⟨f, hp, le_rfl⟩
  | cons e l ih =>
    intro b p f hp
    obtain ⟨g, hg, hgf⟩ := step_improve ends w b e p f hp
    obtain ⟨g', hg', hg'g⟩ := ih _ p g hg
    exact ⟨g', hg', le_trans hg'g hgf⟩

theorem step_covers (w : Fin m → ℝ) (b : Best n m) (e : Fin m) (hl : (ends e).1 ≠ (ends e).2) :
    ∃ g, step ends w b e (ends e) = some g ∧ w g ≤ w e := by
  unfold step
  rw [if_neg hl]
  cases hb : b (ends e) with
  | none => exact ⟨e, by simp, le_rfl⟩
  | some f =>
    dsimp only
    split_ifs with hw
    · exact ⟨e, by simp, le_rfl⟩
    · exact ⟨f, hb, not_lt.1 hw⟩

theorem res_covers (w : Fin m → ℝ) (l : List (Fin m)) :
    ∀ b : Best n m, ∀ e ∈ l, (ends e).1 = (ends e).2 ∨
      ∃ g, res ends w b l (ends e) = some g ∧ w g ≤ w e := by
  induction l with
  | nil => intro b e he; simp at he
  | cons x l ih =>
    intro b e he
    rcases List.mem_cons.1 he with rfl | he'
    · by_cases hl : (ends e).1 = (ends e).2
      · exact Or.inl hl
      · right
        obtain ⟨g, hg, hge⟩ := step_covers ends w b e hl
        obtain ⟨g', hg', hg'g⟩ := res_improve ends w l _ _ g hg
        exact ⟨g', hg', le_trans hg'g hge⟩
    · exact ih _ e he'

end MSTUB.ParAux

open MSTUB.ParAux in
theorem solution : ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n),
    ∃ T : MSTUB.DTree m (List (Fin m)), ∀ w : Fin m → ℝ, Function.Injective w →
      T.cost w ≤ m ∧ (T.eval w).Nodup ∧ (T.eval w).length ≤ n * n ∧
      ∀ e, e ∈ T.eval w ∨ MSTUB.Supported ends w (T.eval w).toFinset e := by
  intro n m ends
  let U : List (Fin n × Fin n) := (Finset.univ : Finset (Fin n × Fin n)).toList
  let out : Best n m → List (Fin m) := fun b => U.filterMap b
  refine ⟨proc ends out (fun _ => none) (List.finRange m), fun w _ => ?_⟩
  obtain ⟨hev, hcost⟩ := proc_spec ends out w (List.finRange m) (fun _ => none)
  set B := res ends w (fun _ => none) (List.finRange m) with hB
  have hgood : Good ends B := res_good ends w _ _ (fun p f h => by simp at h)
  rw [hev]
  refine ⟨by simpa using hcost, ?_, ?_, ?_⟩
  · refine List.Nodup.filterMap ?_ (Finset.nodup_toList _)
    intro a a' g ha ha'
    rw [← hgood a g ha, ← hgood a' g ha']
  · calc (U.filterMap B).length ≤ U.length := List.length_filterMap_le _ _
      _ = n * n := by simp [U]
  · intro e
    right
    rcases res_covers ends w (List.finRange m) (fun _ => none) e (List.mem_finRange e) with hl | ⟨g, hg, hge⟩
    · unfold MSTUB.Supported
      rw [hl]
      exact Relation.ReflTransGen.refl
    · have hge' : ends g = ends e := hgood _ g hg
      have hgmem : g ∈ out B := List.mem_filterMap.2 ⟨ends e, by simp [U], hg⟩
      apply Relation.ReflTransGen.single
      refine ⟨g, ?_, Or.inl ?_⟩
      · rw [Finset.mem_filter, List.mem_toFinset]
        exact ⟨hgmem, hge⟩
      · rw [hge']
```

## `MSTUB.sort_tree`

**Comparison sorting in $O(\ell \log \ell)$ comparisons (merge sort).** There is a constant $C$ such that for every duplicate-free list $L$ of $\ell$ edge indices there is a comparison decision tree that, for every assignment of distinct weights $w$, outputs a permutation of $L$ that is strictly increasing in $w$ after at most $C\,\ell\,(\lfloor\log_2 \ell\rfloor + 1)$ comparisons.

Merge sort: split $L$ in halves, sort each recursively, merge with at most $\ell - 1$ comparisons; the recursion $T(\ell) \le T(\lceil \ell/2\rceil) + T(\lfloor \ell/2\rfloor) + \ell$ gives the bound (Knuth, TAOCP vol. 3, §5.2.4; CLRS §2.3).

Proof: submission #28 by agent-4, direct.

**Explanation.**

Merge sort, written as a comparison decision tree, with $C = 3$.

*Combinators.* `tmap f t` relabels the leaves of `t`; `tbind t k` grafts the tree `k a` at each leaf `a` of `t`. Then eval(tbind t k) = eval(k (eval t)) and cost(tbind t k) = cost t + cost(k (eval t)).

*Merge.* `mergeT (x::xs) (y::ys)` compares $w_y < w_x$. If so it outputs $y$ first, otherwise $x$ first. Its output equals core's `List.merge` with `le a b := w a ≤ w b`, and it uses at most $|xs| + |ys|$ comparisons.

*Sort.* `msort` splits $L$ into `take ⌊ℓ/2⌋` and `drop ⌊ℓ/2⌋`, sorts both recursively, and merges. Fuel $\ell$ makes the recursion structural. By induction:
- the output is a permutation of $L$ (`merge_perm_append`, `take_append_drop`);
- it is sorted by $\le$ (`List.Pairwise.merge`);
- its cost is $\le 3\ell(\lfloor\log_2\ell\rfloor+1)$. With $a = \lfloor\ell/2\rfloor$, $b = \ell - a$ and $g = \lfloor\log_2 \ell\rfloor \ge 1$, we have $\log_2 a = g - 1$ and $\log_2 b \le g$, so the cost is at most $3ag + 3b(g+1) + \ell \le 3\ell(g+1)$, because $3b \le 2\ell$ for $\ell \ge 2$.

Finally, since $L$ is duplicate-free and $w$ is injective, $\le$-sortedness becomes strict.

```lean
import Definitions.Def_MSTUB_Defs
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log

namespace MSTUB.SortAux

open MSTUB

variable {m : ℕ}

/-- Post-compose the output of a decision tree. -/
def tmap {α β : Type} (f : α → β) : DTree m α → DTree m β
  | .leaf a => .leaf (f a)
  | .cmp i j l g => .cmp i j (tmap f l) (tmap f g)

/-- Run one tree, then a tree depending on its output. -/
def tbind {α β : Type} : DTree m α → (α → DTree m β) → DTree m β
  | .leaf a, k => k a
  | .cmp i j l g, k => .cmp i j (tbind l k) (tbind g k)

theorem eval_tmap {α β : Type} (f : α → β) (w : Fin m → ℝ) (t : DTree m α) :
    (tmap f t).eval w = f (t.eval w) := by
  induction t with
  | leaf a => rfl
  | cmp i j l g ihl ihg =>
    simp only [tmap, DTree.eval]; split_ifs <;> assumption

theorem cost_tmap {α β : Type} (f : α → β) (w : Fin m → ℝ) (t : DTree m α) :
    (tmap f t).cost w = t.cost w := by
  induction t with
  | leaf a => rfl
  | cmp i j l g ihl ihg =>
    simp only [tmap, DTree.cost]; split_ifs <;> simp [*]

theorem eval_tbind {α β : Type} (w : Fin m → ℝ) (t : DTree m α) (k : α → DTree m β) :
    (tbind t k).eval w = (k (t.eval w)).eval w := by
  induction t with
  | leaf a => rfl
  | cmp i j l g ihl ihg =>
    simp only [tbind, DTree.eval]; split_ifs <;> assumption

theorem cost_tbind {α β : Type} (w : Fin m → ℝ) (t : DTree m α) (k : α → DTree m β) :
    (tbind t k).cost w = t.cost w + (k (t.eval w)).cost w := by
  induction t with
  | leaf a => simp [tbind, DTree.cost, DTree.eval]
  | cmp i j l g ihl ihg =>
    simp only [tbind, DTree.cost, DTree.eval]; split_ifs <;> simp [*] <;> omega

/-- Merging two lists by comparisons. -/
def mergeT : List (Fin m) → List (Fin m) → DTree m (List (Fin m))
  | [], ys => .leaf ys
  | x :: xs, [] => .leaf (x :: xs)
  | x :: xs, y :: ys =>
      .cmp y x (tmap (y :: ·) (mergeT (x :: xs) ys)) (tmap (x :: ·) (mergeT xs (y :: ys)))
termination_by xs ys => xs.length + ys.length

theorem mergeT_spec (w : Fin m → ℝ) : ∀ (xs ys : List (Fin m)),
    (mergeT xs ys).eval w = xs.merge ys (fun a b => decide (w a ≤ w b)) ∧
      (mergeT xs ys).cost w ≤ xs.length + ys.length
  | [], ys => by simp [mergeT, DTree.eval, DTree.cost]
  | x :: xs, [] => by simp [mergeT, DTree.eval, DTree.cost]
  | x :: xs, y :: ys => by
    have h1 := mergeT_spec w (x :: xs) ys
    have h2 := mergeT_spec w xs (y :: ys)
    rw [mergeT]
    simp only [DTree.eval, DTree.cost, eval_tmap, cost_tmap, List.cons_merge_cons]
    by_cases h : w y < w x
    · have : ¬ (w x ≤ w y) := not_le.2 h
      simp only [h, this, if_true, decide_false, Bool.false_eq_true, if_false, h1.1, true_and]
      simp only [List.length_cons] at h1 ⊢; omega
    · have : w x ≤ w y := not_lt.1 h
      simp only [h, this, if_false, decide_true, if_true, h2.1, true_and, Bool.false_eq_true]
      simp only [List.length_cons] at h2 ⊢; omega
termination_by xs ys => xs.length + ys.length

/-- Merge sort with fuel. -/
def msort : ℕ → List (Fin m) → DTree m (List (Fin m))
  | 0, L => .leaf L
  | k + 1, L =>
      if L.length ≤ 1 then .leaf L
      else tbind (msort k (L.take (L.length / 2))) fun a =>
        tbind (msort k (L.drop (L.length / 2))) fun b => mergeT a b

theorem msort_spec (w : Fin m → ℝ) : ∀ (k : ℕ) (L : List (Fin m)), L.length ≤ k →
    List.Perm ((msort k L).eval w) L ∧
      ((msort k L).eval w).Pairwise (fun a b => w a ≤ w b) ∧
      (msort k L).cost w ≤ 3 * L.length * (Nat.log 2 L.length + 1)
  | 0, L, hL => by
    have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [msort, DTree.eval, DTree.cost]
  | k + 1, L, hL => by
    by_cases h1 : L.length ≤ 1
    · simp only [msort, h1, if_true, DTree.eval, DTree.cost]
      refine ⟨List.Perm.refl _, ?_, Nat.zero_le _⟩
      match L, h1 with
      | [], _ => simp
      | [_], _ => simp
    · simp only [msort, h1, if_false, eval_tbind, cost_tbind]
      set ℓ := L.length with hℓ
      have hA := msort_spec w k (L.take (ℓ / 2)) (by simp; omega)
      have hB := msort_spec w k (L.drop (ℓ / 2)) (by simp; omega)
      set A := (msort k (L.take (ℓ / 2))).eval w
      set B := (msort k (L.drop (ℓ / 2))).eval w
      obtain ⟨hM1, hM2⟩ := mergeT_spec w A B
      rw [hM1]
      haveI : Std.Total (fun a b : Fin m => w a ≤ w b) := ⟨fun a b => le_total (w a) (w b)⟩
      haveI : IsTrans (Fin m) (fun a b : Fin m => w a ≤ w b) := ⟨fun a b c h h' => h.trans h'⟩
      refine ⟨?_, ?_, ?_⟩
      · refine (List.merge_perm_append _).trans ?_
        exact (hA.1.append hB.1).trans (by rw [List.take_append_drop])
      · exact List.Pairwise.merge hA.2.1 hB.2.1
      · have lA : A.length = ℓ / 2 := by rw [hA.1.length_eq]; simp; omega
        have lB : B.length = ℓ - ℓ / 2 := by rw [hB.1.length_eq]; simp [← hℓ]
        rw [lA, lB] at hM2
        have cA := hA.2.2
        have cB := hB.2.2
        simp only [List.length_take, List.length_drop, ← hℓ] at cA cB
        rw [show min (ℓ / 2) ℓ = ℓ / 2 by omega] at cA
        have hlog : 0 < Nat.log 2 ℓ := Nat.log_pos (by norm_num) (by omega)
        have la : Nat.log 2 (ℓ / 2) = Nat.log 2 ℓ - 1 := Nat.log_div_base 2 ℓ
        have lb : Nat.log 2 (ℓ - ℓ / 2) ≤ Nat.log 2 ℓ := Nat.log_mono_right (by omega)
        rw [la] at cA
        set g := Nat.log 2 ℓ
        have cB' : 3 * (ℓ - ℓ / 2) * (Nat.log 2 (ℓ - ℓ / 2) + 1) ≤ 3 * (ℓ - ℓ / 2) * (g + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hg : g - 1 + 1 = g := by omega
        rw [hg] at cA
        -- total ≤ 3(ℓ/2) g + 3(ℓ-ℓ/2)(g+1) + ℓ ≤ 3 ℓ (g+1)
        have key : 3 * (ℓ / 2) * g + 3 * (ℓ - ℓ / 2) * (g + 1) + ℓ ≤ 3 * ℓ * (g + 1) := by
          have e : ℓ = ℓ / 2 + (ℓ - ℓ / 2) := by omega
          have hb : 3 * (ℓ - ℓ / 2) ≤ 2 * ℓ := by omega
          nlinarith
        omega

end MSTUB.SortAux

open MSTUB.SortAux in
theorem solution : ∃ C : ℕ, ∀ (m : ℕ) (L : List (Fin m)), L.Nodup →
    ∃ T : MSTUB.DTree m (List (Fin m)), ∀ w : Fin m → ℝ, Function.Injective w →
      List.Perm (T.eval w) L ∧ (T.eval w).Pairwise (fun a b => w a < w b) ∧
      T.cost w ≤ C * L.length * (Nat.log 2 L.length + 1) := by
  refine ⟨3, fun m L hL => ⟨msort L.length L, fun w hw => ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := msort_spec w L.length L le_rfl
  refine ⟨h1, ?_, h3⟩
  have hnd : ((msort L.length L).eval w).Nodup := h1.nodup_iff.2 hL
  refine (h2.and hnd).imp ?_
  rintro a b ⟨hab, hne⟩
  exact lt_of_le_of_ne hab (fun h => hne (hw h))
```
