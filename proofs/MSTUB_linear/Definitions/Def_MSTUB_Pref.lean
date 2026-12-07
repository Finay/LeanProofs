import Definitions.Def_MSTUB_Defs

/-!
Spokes, portals and preferred actions of the certificate procedure
(Khanna–Putterman–Song, arXiv 2611.31187, §3.1 p.12–13 and §3.3 p.17).
-/

namespace MSTUB

open Classical

variable {n m : ℕ}

/-- `σ` is a spoke assignment: the spoke `σ v` of a vertex `v`, if any, is an edge incident
to `v` (in the algorithm its other endpoint is a portal). -/
def IsSpokes (ends : Fin m → Fin n × Fin n) (σ : Fin n → Option (Fin m)) : Prop :=
  ∀ v e, σ v = some e → (ends e).1 = v ∨ (ends e).2 = v

/-- The endpoint of edge `e` other than `v` (for a loop, `v` itself). -/
def other (ends : Fin m → Fin n × Fin n) (v : Fin n) (e : Fin m) : Fin n :=
  if (ends e).1 = v then (ends e).2 else (ends e).1

/-- The portal `π(v)`: the far endpoint of the spoke of `v`, or `none` (`⊥`) without a spoke. -/
def portal (ends : Fin m → Fin n × Fin n) (σ : Fin n → Option (Fin m)) (v : Fin n) : Option (Fin n) :=
  (σ v).map (other ends v)

/-- The preferred action of edge `e = (u, v)` given spokes `σ` and the current forest `F`
(§3.1): *find* (`True`) if an endpoint has no spoke, or both spokes lead to the same portal, or
`F_{≤ p(e)}` connects `u` and `v`, where `p(e)` is the larger spoke weight; *project* (`False`)
otherwise. -/
def PrefFind (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ) (σ : Fin n → Option (Fin m))
    (F : Finset (Fin m)) (e : Fin m) : Prop :=
  match σ (ends e).1, σ (ends e).2 with
  | some a, some b =>
      other ends (ends e).1 a = other ends (ends e).2 b ∨
        Conn ends (F.filter (fun f => w f ≤ max (w a) (w b))) (ends e).1 (ends e).2
  | _, _ => True

/-- The preference vector: `true` = find, `false` = project. -/
noncomputable def pref (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ) (σ : Fin n → Option (Fin m))
    (F : Finset (Fin m)) (e : Fin m) : Bool :=
  decide (PrefFind ends w σ F e)

end MSTUB
