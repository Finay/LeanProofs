import Definitions.Def_MSTUB_Cert

/-!
The certificate recursion's specification with *failure positions* (Khanna–Putterman–Song,
arXiv 2611.31187, Algorithm 1 and §3.1–§3.6). This supersedes `MSTUB.CertSpec`.

Why positions: a rejected edge `e` returned by a child call must either go up to the parent's
rejected set (its first invalid spoke lies in the parent's part of the record) or be merged at
this level (the set `R''`: its first invalid spoke is one of the two spokes added at this level).
Deciding which needs the position of the first invalid spoke. The paper's test finds it, so the
call returns it with the edge. Without it the parent must rescan the record at every level the
edge passes through, and that cost does not telescope.

`CertSpecP A B g d I T`: for every injective `w`, the output `(F, R, pos)` of `T` satisfies
* `F` is a forest of admissible edges;
* every `e ∈ R` is inadmissible, and `pos e` is the index of its first invalid spoke
  (`CertInst.badPos`);
* unsupported, non-rejected edges `≤ B d·(p + √(kp)) + g d·k`;
* comparisons `≤ A·k + 3·Σ_{e∈R} firstBad(e) + B d·(p + √(kp)) + g d·k` (the failed test, plus
  one rescan of the record to locate the position);
* oracle edges `≤ B d·(p + √(kp)) + g d·k`.
-/

namespace MSTUB

open Classical

/-- The index of the first spoke in `e`'s record that is heavier than `e` (the record's length
if there is none). `firstBad = badPos + 1`. -/
noncomputable def CertInst.badPos {m : ℕ} (I : CertInst m) (w : Fin m → ℝ) (e : Fin I.k) : ℕ :=
  (I.record e).findIdx (fun s => decide (w (I.lab e) < w s))

/-- `T` is a correct level-`d` certificate call on `I` that also reports, for each rejected edge,
the position of its first invalid spoke. -/
def CertSpecP {m : ℕ} (A : ℝ) (B g : ℕ → ℝ) (d : ℕ) (I : CertInst m)
    (T : OTree m (Finset (Fin I.k) × Finset (Fin I.k) × (Fin I.k → ℕ))) : Prop :=
  ∀ w : Fin m → ℝ, Function.Injective w →
    IsForest I.ends (T.eval w).1 ∧
    (∀ e ∈ (T.eval w).1, I.Adm w e) ∧
    (∀ e ∈ (T.eval w).2.1, ¬ I.Adm w e ∧ (T.eval w).2.2 e = I.badPos w e) ∧
    (((unsupported I.ends (w ∘ I.lab) (T.eval w).1 \ (T.eval w).2.1).card : ℝ)
        ≤ B d * I.size + g d * I.k) ∧
    ((T.cmps w : ℝ) ≤ A * I.k + 3 * ∑ e ∈ (T.eval w).2.1, (I.firstBad w e : ℝ)
        + B d * I.size + g d * I.k) ∧
    ((T.oracleEdges w : ℝ) ≤ B d * I.size + g d * I.k)

end MSTUB
