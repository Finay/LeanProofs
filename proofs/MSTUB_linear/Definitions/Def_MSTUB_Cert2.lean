import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.Def_MSTUB_Cert

/-!
A corrected specification of one call of the certificate recursion (Khanna–Putterman–Song,
arXiv 2611.31187, Algorithm 1, §3.1–§3.6). It replaces `CertSpec` from `Definitions.Def_MSTUB_Cert`.

Why: a parent at level `d` must split its child's rejected edges `R'` into `R''` (first invalid
spoke is one of this level's two spokes: these stay here) and `R' \ R''` (first invalid spoke is
earlier: these go up). With `CertSpec` a call returns only the set `R`, so the parent has to re-test
every edge of `R'`. A re-test costs `firstBad(e)` per edge at every level the edge passes through,
which the `2·Σ firstBad` allowance does not pay for when `R'` is large.

`CertSpec2` therefore also returns, for each rejected edge, its `firstBad` value `q e` (the call
found it while testing, at no extra cost). The parent then reads `R''` off `q` with no comparisons.
The allowance is `3·Σ_{e∈R} firstBad(e)`: the batch of §3.2 spends `2·firstBad` on each failed edge
(it may be tested from both endpoints), and one more scan of the record finds the exact index.
-/

namespace MSTUB

open Classical

/-- `T` is a correct level-`d` certificate call on `I` with constants `A`, `B d`, `g d`.
It returns `(F, R, q)`: a forest `F` of admissible edges, rejected (inadmissible) edges `R`, and
for each rejected edge `e` the cost `q e = firstBad e` of its failed admissibility test. -/
def CertSpec2 {m : ℕ} (A : ℝ) (B g : ℕ → ℝ) (d : ℕ) (I : CertInst m)
    (T : OTree m (Finset (Fin I.k) × Finset (Fin I.k) × (Fin I.k → ℕ))) : Prop :=
  ∀ w : Fin m → ℝ, Function.Injective w →
    IsForest I.ends (T.eval w).1 ∧
    (∀ e ∈ (T.eval w).1, I.Adm w e) ∧
    (∀ e ∈ (T.eval w).2.1, ¬ I.Adm w e ∧ (T.eval w).2.2 e = I.firstBad w e) ∧
    (((unsupported I.ends (w ∘ I.lab) (T.eval w).1 \ (T.eval w).2.1).card : ℝ)
        ≤ B d * I.size + g d * I.k) ∧
    ((T.cmps w : ℝ) ≤ A * I.k + 3 * ∑ e ∈ (T.eval w).2.1, (I.firstBad w e : ℝ)
        + B d * I.size + g d * I.k) ∧
    ((T.oracleEdges w : ℝ) ≤ B d * I.size + g d * I.k)

end MSTUB
