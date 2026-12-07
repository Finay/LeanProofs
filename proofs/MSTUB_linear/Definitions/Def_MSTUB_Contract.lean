import Definitions.Def_MSTUB_Defs

/-!
Contraction bookkeeping for Algorithm 2 (Khanna–Putterman–Song §4): after selecting a set `S`
of MSF edges and contracting it, the surviving non-loop edges are the *cross edges* (ends not
`S`-connected) and the surviving non-isolated vertices are the *active* components of `S`.
-/

namespace MSTUB

open Classical

/-- Edges whose endpoints are not connected by `S`: the edges that stay non-loops after
contracting `S`. -/
noncomputable def crossEdges {n m : ℕ} (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) :
    Finset (Fin m) :=
  Finset.univ.filter (fun e => ¬ Conn ends S (ends e).1 (ends e).2)

/-- The number of components of `S` (as vertex sets) that contain an endpoint of a cross edge:
the non-isolated vertices of the contracted graph once loops are dropped. -/
noncomputable def activeCount {n m : ℕ} (ends : Fin m → Fin n × Fin n) (S : Finset (Fin m)) : ℕ :=
  (((crossEdges ends S).biUnion (fun e => {(ends e).1, (ends e).2})).image
    (fun v => Finset.univ.filter (Conn ends S v))).card

end MSTUB
