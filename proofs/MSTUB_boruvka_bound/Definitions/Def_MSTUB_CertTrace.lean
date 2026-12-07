import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.Def_MSTUB_CertProg
import Definitions.Def_MSTUB_Rounds

/-!
The run of one level of the certificate procedure (`MSTUB.certProg`, Definitions.Def_MSTUB_CertProg)
as a sequence of states, with the per-round quantities named, and the specifications of its
components bundled (Khanna–Putterman–Song, arXiv 2611.31187, Algorithm 1, §3.1–§3.6).

* `CertComps I`: the arguments of `certProg` (rounds `t`, schedule `ρ`, estimator, batch, rescan,
  child calls); `c.prog` is the program and `c.trace w i` the state at the start of round `i`.
* Round `i` quantities on weights `w`: the round's edges `c.A i`, the estimates `c.estAt w i`, the
  estimated-project edges `c.X w i`, the child instance `c.childAt w i` with embedding `c.embAt w i`,
  the child's output `c.outAt w i`, and `c.R2At w i` (the child-rejected edges whose first invalid
  spoke is one of this level's two; they are merged here).
* Error sets: `c.childErr w` (unsupported non-rejected edges of the children, lifted),
  `c.wrong w` (edges whose estimate in their round was wrong), `c.bad w` (edges whose round is bad,
  Definition 3.4, for their true preference table along the run).
* `BatchSpec`: the conclusion of `MSTUB.batch_step` for one tree, and `CertComps.Good`: every
  component meets its specification (`estimate_prefs`, `batch_step`, `rescan_tree`,
  `schedule_bad_count`, and `CertSpecP` for the children).
-/

namespace MSTUB

open Classical

variable {m : ℕ}

/-- The arguments of one level-call `certProg`. -/
structure CertComps (I : CertInst m) where
  /-- `t`: there are `t²` rounds in `t` blocks -/
  t : ℕ
  /-- the round of each edge -/
  ρ : Fin I.k → ℕ
  /-- the preference estimator (a comparison tree on the level's edges) -/
  est : (Fin I.p → Option (Fin I.k)) → Finset (Fin I.k) → Finset (Fin I.k) →
    DTree I.k (Fin I.k → Bool)
  /-- the batch tree of a block end -/
  batch : (Fin I.p → Option (Fin I.k)) → Finset (Fin I.k) →
    DTree m (Finset (Fin I.k) × Finset (Fin I.p) × (Fin I.p → Option (Fin I.k)) × Finset (Fin I.k))
  /-- the position rescan of failed edges -/
  rescan : Finset (Fin I.k) → DTree m (Fin I.k → ℕ)
  /-- the child calls -/
  child : (I' : CertInst m) → OTree m (Finset (Fin I'.k) × Finset (Fin I'.k) × (Fin I'.k → ℕ))

namespace CertComps

variable {I : CertInst m} (c : CertComps I)

/-- The level-call program. -/
noncomputable def prog : OTree m (Finset (Fin I.k) × Finset (Fin I.k) × (Fin I.k → ℕ)) :=
  certProg I c.t c.ρ c.est c.batch c.rescan c.child

/-- The state at the start of round `i` on weights `w`. -/
noncomputable def trace (w : Fin m → ℝ) : ℕ → CertState I :=
  OTree.iterSeq (certStep I c.t c.ρ c.est c.batch c.rescan c.child) w (CertState.init I)

theorem eval_prog (w : Fin m → ℝ) :
    c.prog.eval w = ((c.trace w (c.t ^ 2)).F, (c.trace w (c.t ^ 2)).R, (c.trace w (c.t ^ 2)).pos) := by
  simp only [prog, certProg, OTree.eval_bind, OTree.eval_iterB, trace, OTree.eval_leaf]

/-- The edges of round `i`. -/
def A (i : ℕ) : Finset (Fin I.k) := Finset.univ.filter (fun e => c.ρ e = i)

/-- The estimates of round `i`. -/
noncomputable def estAt (w : Fin m → ℝ) (i : ℕ) : Fin I.k → Bool :=
  (c.est (c.trace w i).σ (c.trace w i).F (c.A i)).eval (w ∘ I.lab)

/-- The edges of round `i` estimated *project*. -/
noncomputable def X (w : Fin m → ℝ) (i : ℕ) : Finset (Fin I.k) :=
  (c.A i).filter (fun e => c.estAt w i e = false)

/-- The child instance of round `i` (the projectable edges of `X`). -/
noncomputable def childAt (w : Fin m → ℝ) (i : ℕ) : CertInst m :=
  childInst I (c.trace w i).σ (c.trace w i).P (c.X w i)

/-- Child edge `j` of round `i` is the level edge `c.embAt w i j`. -/
noncomputable def embAt (w : Fin m → ℝ) (i : ℕ) : Fin (c.childAt w i).k ↪ Fin I.k :=
  projEmb I (c.trace w i).σ (c.trace w i).P (c.X w i)

/-- The child's output `(F', R', pos')` in round `i`. -/
noncomputable def outAt (w : Fin m → ℝ) (i : ℕ) :
    Finset (Fin (c.childAt w i).k) × Finset (Fin (c.childAt w i).k) × (Fin (c.childAt w i).k → ℕ) :=
  (c.child (c.childAt w i)).eval w

/-- `R''` of round `i`, as level edges: child-rejected edges whose first invalid spoke is one of
the two spokes added at this level. -/
noncomputable def R2At (w : Fin m → ℝ) (i : ℕ) : Finset (Fin I.k) :=
  ((c.outAt w i).2.1.filter
    (fun j => (I.record (c.embAt w i j)).length ≤ (c.outAt w i).2.2 j)).map (c.embAt w i)

/-- All merged child-rejected edges `R''` over the `t²` rounds. -/
noncomputable def R2 (w : Fin m → ℝ) : Finset (Fin I.k) :=
  (Finset.range (c.t ^ 2)).biUnion (c.R2At w)

/-- The children's unsupported non-rejected edges, as level edges. -/
noncomputable def childErr (w : Fin m → ℝ) : Finset (Fin I.k) :=
  (Finset.range (c.t ^ 2)).biUnion (fun i =>
    (unsupported (c.childAt w i).ends (w ∘ (c.childAt w i).lab) (c.outAt w i).1 \
      (c.outAt w i).2.1).map (c.embAt w i))

/-- Edges whose estimate in their own round was wrong. -/
noncomputable def wrong (w : Fin m → ℝ) : Finset (Fin I.k) :=
  Finset.univ.filter (fun e => c.estAt w (c.ρ e) e ≠
    pref I.ends (w ∘ I.lab) (c.trace w (c.ρ e)).σ (c.trace w (c.ρ e)).F e)

/-- Edges whose round is bad (Definition 3.4) for their true preference table along the run. -/
noncomputable def bad (w : Fin m → ℝ) : Finset (Fin I.k) :=
  Finset.univ.filter (fun e => BadRound c.t
    (fun i => pref I.ends (w ∘ I.lab) (c.trace w i).σ (c.trace w i).F e) (c.ρ e))

end CertComps

/-- The conclusion of `MSTUB.batch_step` for the batch tree `T` on weights `w`. -/
def BatchSpec (I : CertInst m) (L r : ℕ) (C : ℝ) (σ : Fin I.p → Option (Fin I.k))
    (Bt : Finset (Fin I.k))
    (T : DTree m (Finset (Fin I.k) × Finset (Fin I.p) × (Fin I.p → Option (Fin I.k)) × Finset (Fin I.k)))
    (w : Fin m → ℝ) : Prop :=
  let D := (T.eval w).1
  let P' := (T.eval w).2.1
  let σ' := (T.eval w).2.2.1
  let fail := (T.eval w).2.2.2
  let wk : Fin I.k → ℝ := w ∘ I.lab
  D ⊆ Bt ∧ (∀ e ∈ D, I.Adm w e) ∧ D.card ≤ r ^ 2 * I.p ∧ P'.card * r ≤ 2 * I.p ∧
  fail ⊆ Bt ∧ (∀ e ∈ fail, ¬ I.Adm w e) ∧
  (∀ v s, σ' v = some s → σ v = some s ∨
    (s ∈ D ∧ ((I.ends s).1 = v ∨ (I.ends s).2 = v) ∧ other I.ends v s ∈ P')) ∧
  (∀ v s, σ v = some s → ∃ s', σ' v = some s' ∧ wk s' ≤ wk s) ∧
  (∀ Fnew : Finset (Fin I.k),
    (∀ (x : ℝ) u v, Conn I.ends (D.filter (fun f => wk f ≤ x)) u v →
      Conn I.ends (Fnew.filter (fun f => wk f ≤ x)) u v) →
    ∀ e ∈ Bt, e ∉ fail →
      Supported I.ends wk Fnew e ∨
      ∃ su sv, σ' (I.ends e).1 = some su ∧ σ' (I.ends e).2 = some sv ∧
        wk su ≤ wk e ∧ wk sv ≤ wk e) ∧
  (T.cost w : ℝ) ≤ C * (Bt.card + I.p) + C * L * r ^ 2 * (I.p + Real.sqrt (Bt.card * I.p))
    + 2 * ∑ e ∈ fail, (I.firstBad w e : ℝ)

/-- Every component of `c` meets its specification:
* `t ≥ 1`, rounds `ρ e < t²`, records of length `≤ L`;
* the schedule has few bad rounds for every run (`schedule_bad_count`, constant `cs`);
* the estimator (on spokes and a forest) errs on at most `|A|/t` edges of `A` and costs
  `≤ Ce (p + t√(|A|p) + t)` (`estimate_prefs`);
* the batch tree satisfies `BatchSpec` (`batch_step`, constant `Cb`, quota parameter `r`);
* the rescan finds `badPos` at cost `≤ Σ firstBad` (`rescan_tree`);
* the child call on any instance with fewer vertices and records of length `≤ L + 2` satisfies
  `CertSpecP A (fun _ => Bc) (fun _ => gc) 0`. -/
def CertComps.Good {I : CertInst m} (c : CertComps I) (r L : ℕ) (A Bc gc Ce Cb cs : ℝ) : Prop :=
  0 < c.t ∧ (∀ e, c.ρ e < c.t ^ 2) ∧ (∀ e, (I.record e).length ≤ L) ∧
  (∀ w : Fin m → ℝ, Function.Injective w →
    ∀ (σs : ℕ → Fin I.p → Option (Fin I.k)) (Fs : ℕ → Finset (Fin I.k)),
      (∀ i, IsSpokes I.ends (σs i)) → (∀ i, IsForest I.ends (Fs i)) →
      ((Finset.univ.filter (fun e =>
          BadRound c.t (fun i => pref I.ends (w ∘ I.lab) (σs i) (Fs i) e) (c.ρ e))).card : ℝ)
          * Real.log 2
        ≤ cs * (c.t : ℝ) ^ 2 * I.size + 2 * I.k / c.t) ∧
  (∀ (σ : Fin I.p → Option (Fin I.k)) (F S : Finset (Fin I.k)),
    IsSpokes I.ends σ → IsForest I.ends F → ∀ w : Fin m → ℝ, Function.Injective w →
      (S.filter (fun e => (c.est σ F S).eval (w ∘ I.lab) e ≠ pref I.ends (w ∘ I.lab) σ F e)).card
          * c.t ≤ S.card ∧
      ((c.est σ F S).cost (w ∘ I.lab) : ℝ)
        ≤ Ce * (I.p + c.t * Real.sqrt (S.card * I.p) + c.t)) ∧
  (∀ (σ : Fin I.p → Option (Fin I.k)) (Bt : Finset (Fin I.k)) (w : Fin m → ℝ),
    Function.Injective w → BatchSpec I L r Cb σ Bt (c.batch σ Bt) w) ∧
  (∀ (S : Finset (Fin I.k)) (w : Fin m → ℝ),
    (∀ e ∈ S, (c.rescan S).eval w e = I.badPos w e) ∧
      (c.rescan S).cost w ≤ ∑ e ∈ S, I.firstBad w e) ∧
  (∀ I' : CertInst m, I'.p < I.p → (∀ e, (I'.record e).length ≤ L + 2) →
    CertSpecP A (fun _ => Bc) (fun _ => gc) 0 I' (c.child I'))

end MSTUB
