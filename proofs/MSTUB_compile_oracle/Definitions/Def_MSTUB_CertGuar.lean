import Definitions.Def_MSTUB_OTreeMonad

/-!
The per-level guarantee of the certificate procedure (Khanna–Putterman–Song,
arXiv 2611.31187, Algorithm 1 and §3.6), used to prove Lemma 3.1 by induction on the
recursion.

A *level instance* is a multigraph `ends : Fin k → Fin n × Fin n` whose edge `e` is a copy
of the root edge `lab e` (so it has weight `w (lab e)`), together with a *projection record*
`rec e : List (Fin M)`: the root edges used as spokes when `e` was projected at the earlier
recursion levels (two per level, root level first). The edge is *admissible* when no spoke in
its record is heavier than it (§3.1, p.13).
-/

namespace MSTUB

open Classical

/-- Edge `e` of a level instance is admissible: every spoke in its projection record weighs
at most `w (lab e)` (all its earlier projections were valid). -/
def RecAdm {M k : ℕ} (w : Fin M → ℝ) (lab : Fin k ↪ Fin M) (rec : Fin k → List (Fin M))
    (e : Fin k) : Prop :=
  ∀ s ∈ rec e, w s ≤ w (lab e)

/-- Position `j` of the record of `e` is its first invalid entry: the spoke there is heavier
than `e`, and every earlier spoke is not. Scanning the record from the root finds it with
`j + 1` comparisons. -/
def FirstBad {M k : ℕ} (w : Fin M → ℝ) (lab : Fin k ↪ Fin M) (rec : Fin k → List (Fin M))
    (e : Fin k) (j : ℕ) : Prop :=
  (∃ s, (rec e)[j]? = some s ∧ w (lab e) < w s) ∧
    ∀ i < j, ∀ s, (rec e)[i]? = some s → w s ≤ w (lab e)

/-- The guarantee of one certificate call on a level instance, with constants `A B K E`.
There is an oracle tree over the root edges whose output `(F, R, bad)` satisfies, for every
injective weighting `w` of the root edges:
* `F` is a forest of the instance, made of admissible edges (Claim 3.5);
* every edge of `R` (the rejected edges handed back to the parent) is inadmissible, with
  first invalid record position `bad e`;
* `|F| + #(edges outside R not supported by F) + (oracle edges) ≤ A (n + √(nk)) + E k`;
* comparisons `≤ K k + B (n + √(nk)) + Σ_{e ∈ R} (bad e + 1)` (the last term pays for the
  failed admissibility scans, which the ancestor owning the invalid projection accounts for). -/
def CertGuar (A B K E : ℝ) {M n k : ℕ} (ends : Fin k → Fin n × Fin n) (lab : Fin k ↪ Fin M)
    (rec : Fin k → List (Fin M)) : Prop :=
  ∃ T : OTree M (Finset (Fin k) × Finset (Fin k) × (Fin k → ℕ)),
    ∀ w : Fin M → ℝ, Function.Injective w →
      IsForest ends (T.eval w).1 ∧
      (∀ e ∈ (T.eval w).1, RecAdm w lab rec e) ∧
      (∀ e ∈ (T.eval w).2.1, FirstBad w lab rec e ((T.eval w).2.2 e)) ∧
      ((((T.eval w).1.card +
          (Finset.univ.filter (fun e => e ∉ (T.eval w).2.1 ∧
            ¬ Supported ends (w ∘ lab) (T.eval w).1 e)).card +
          T.oracleEdges w : ℕ) : ℝ)
        ≤ A * ((n : ℝ) + Real.sqrt ((n : ℝ) * k)) + E * k) ∧
      ((T.cmps w : ℝ) ≤ K * k + B * ((n : ℝ) + Real.sqrt ((n : ℝ) * k)) +
        ∑ e ∈ (T.eval w).2.1, (((T.eval w).2.2 e : ℝ) + 1))

end MSTUB
