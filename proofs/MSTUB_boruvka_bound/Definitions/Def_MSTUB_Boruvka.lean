import Definitions.Def_MSTUB_Defs

/-!
Borůvka phases on a forest `F` (King 1997, the Borůvka tree), used for Komlós's
path-maxima algorithm (Lemma 2.9 of Khanna–Putterman–Song).

`bseq ends w F j` is the set of `F`-edges contracted after `j` phases (`bseq … 0 = ∅`).
In phase `j` every component of `bseq … j` that has an `F`-edge leaving it selects its
lightest such edge (`bsel ends w F j u` is the edge selected by the component of `u`,
`none` if it has no leaving edge), and all selected edges are added.
-/

namespace MSTUB

open Classical

variable {n m : ℕ}

/-- The edges of `F` that leave the `S`-component of `u`: their endpoints are not
`S`-connected and one of them is `S`-connected to `u`. -/
noncomputable def leaving (ends : Fin m → Fin n × Fin n) (F S : Finset (Fin m)) (u : Fin n) :
    Finset (Fin m) :=
  F.filter (fun e => ¬ Conn ends S (ends e).1 (ends e).2 ∧
    (Conn ends S u (ends e).1 ∨ Conn ends S u (ends e).2))

/-- A lightest edge of `A` under `w` (`none` if `A` is empty). For injective `w` it is
the unique minimum. -/
noncomputable def lightest (w : Fin m → ℝ) (A : Finset (Fin m)) : Option (Fin m) :=
  if h : A.Nonempty then some (Classical.choose (A.exists_min_image w h)) else none

/-- The contracted edges after `j` Borůvka phases on `F`. -/
noncomputable def bseq (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ) (F : Finset (Fin m)) :
    ℕ → Finset (Fin m)
  | 0 => ∅
  | j + 1 => bseq ends w F j ∪ Finset.univ.filter
      (fun e => ∃ u : Fin n, lightest w (leaving ends F (bseq ends w F j) u) = some e)

/-- The edge selected in phase `j` by the component of `u` (`none` if that component has
no leaving `F`-edge). -/
noncomputable def bsel (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ) (F : Finset (Fin m))
    (j : ℕ) (u : Fin n) : Option (Fin m) :=
  lightest w (leaving ends F (bseq ends w F j) u)

end MSTUB
