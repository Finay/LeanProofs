import Mathlib

namespace LTC

open Classical

variable {V : Type*}

/-- The *total graph* of `G`: its vertices are the vertices and the edges of `G`. Two vertices are
adjacent when adjacent in `G`; two edges are adjacent when distinct and sharing an endpoint; a vertex
and an edge are adjacent when the vertex is an endpoint of the edge. -/
def totalGraph (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) :=
  SimpleGraph.fromRel fun x y =>
    match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inr e, Sum.inr f => ∃ v, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)
    | Sum.inl v, Sum.inr e => v ∈ (e : Sym2 V)
    | Sum.inr _, Sum.inl _ => False

/-- `G` has a *total colouring* with `k` colours (adjacent vertices, adjacent edges, and incident
vertex–edge pairs all get different colours). The least such `k` is the total chromatic number. -/
def TotalColorable (G : SimpleGraph V) (k : ℕ) : Prop := (totalGraph G).Colorable k

/-- `G` is *totally `k`-choosable*: for every assignment of lists of at least `k` colours to the
vertices and edges, there is a total colouring choosing each colour from its own list. The least
such `k` is the list total chromatic number. -/
def TotalChoosable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V ⊕ G.edgeSet → Finset ℕ, (∀ x, k ≤ (L x).card) →
    ∃ c : V ⊕ G.edgeSet → ℕ, (∀ x, c x ∈ L x) ∧ ∀ x y, (totalGraph G).Adj x y → c x ≠ c y

/-- `G` is `t`-regular. -/
def IsRegular {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) : Prop :=
  ∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = t

end LTC
