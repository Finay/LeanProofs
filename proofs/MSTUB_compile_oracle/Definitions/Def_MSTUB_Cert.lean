import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.Def_MSTUB_Defs

/-!
The recursion of the certificate procedure (Khanna–Putterman–Song, arXiv 2611.31187,
Algorithm 1, §3.1–§3.6), as an inductive specification of one recursive call.

A call at recursion level `d` runs on a *level instance*: a multigraph on `Fin p` with `k` edges,
each a copy of a distinct root edge (`lab`), together with its projection record `record`. The record
lists the spokes (as root edges) used to project the edge at the earlier levels. A call returns
`(F, R)`: a forest `F` of admissible edges, and the rejected edges `R` (inadmissible edges that
travel up to the level of their first invalid projection).

`CertSpec A B g d I T` says that the oracle tree `T` is a correct level-`d` call on `I`, with
these bounds:
* comparisons `≤ A·k + 2·Σ_{e∈R} firstBad(e) + B d·(p + √(kp)) + g d·k`. The `Σ firstBad` term
  pays for failed admissibility tests, charged to the level that later absorbs the rejected edge.
* unsupported, non-rejected edges `≤ B d·(p + √(kp)) + g d·k` (Lemma 3.7: each is an error
  somewhere in the subtree);
* oracle edges `≤ B d·(p + √(kp)) + g d·k`.
-/

namespace MSTUB

open Classical

/-- A level instance of the certificate recursion. -/
structure CertInst (m : ℕ) where
  /-- number of vertices (at a child: the portals) -/
  p : ℕ
  /-- number of edges -/
  k : ℕ
  /-- endpoints (at a child: the projected endpoints `(π u, π v)`) -/
  ends : Fin k → Fin p × Fin p
  /-- the root edge that each level edge copies -/
  lab : Fin k ↪ Fin m
  /-- the projection record: the spokes (root edges) used at the earlier levels -/
  record : Fin k → List (Fin m)

/-- Edge `e` is admissible: every spoke in its projection record weighs at most `w e`. -/
def CertInst.Adm {m : ℕ} (I : CertInst m) (w : Fin m → ℝ) (e : Fin I.k) : Prop :=
  ∀ s ∈ I.record e, w s ≤ w (I.lab e)

/-- The cost of a failed admissibility test of `e`: the position of its first invalid spoke
plus one (the test scans the record from the root and stops there). -/
noncomputable def CertInst.firstBad {m : ℕ} (I : CertInst m) (w : Fin m → ℝ) (e : Fin I.k) : ℕ :=
  (I.record e).findIdx (fun s => decide (w (I.lab e) < w s)) + 1

/-- The size term `p + √(k p)` of an instance. -/
noncomputable def CertInst.size {m : ℕ} (I : CertInst m) : ℝ :=
  (I.p : ℝ) + Real.sqrt ((I.k : ℝ) * I.p)

/-- `T` is a correct level-`d` certificate call on `I` with constants `A`, `B d`, `g d`. -/
def CertSpec {m : ℕ} (A : ℝ) (B g : ℕ → ℝ) (d : ℕ) (I : CertInst m)
    (T : OTree m (Finset (Fin I.k) × Finset (Fin I.k))) : Prop :=
  ∀ w : Fin m → ℝ, Function.Injective w →
    IsForest I.ends (T.eval w).1 ∧
    (∀ e ∈ (T.eval w).1, I.Adm w e) ∧
    (∀ e ∈ (T.eval w).2, ¬ I.Adm w e) ∧
    (((unsupported I.ends (w ∘ I.lab) (T.eval w).1 \ (T.eval w).2).card : ℝ)
        ≤ B d * I.size + g d * I.k) ∧
    ((T.cmps w : ℝ) ≤ A * I.k + 2 * ∑ e ∈ (T.eval w).2, (I.firstBad w e : ℝ)
        + B d * I.size + g d * I.k) ∧
    ((T.oracleEdges w : ℝ) ≤ B d * I.size + g d * I.k)

end MSTUB
