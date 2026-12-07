import Definitions.Def_MSTUB_Pref

/-!
Bad rounds of the certificate procedure (Khanna–Putterman–Song, arXiv 2611.31187,
Definition 3.4, p.17). A call has `t^2` rounds `0, …, t^2 - 1`, in `t` blocks of `t` rounds
(round `i` is in block `i / t`). For one edge, `a i = true` means its preferred action at the start
of round `i` is *find*, and `false` means *project*.
-/

namespace MSTUB

/-- Round `i` is bad for an edge with preference table `a` (Definition 3.4) if either
* it prefers *project* and is the last round of its block that prefers *project*, or
* it prefers *find* and its block is the last block containing any *find* preference. -/
def BadRound (t : ℕ) (a : ℕ → Bool) (i : ℕ) : Prop :=
  (a i = false ∧ ∀ j, j < t ^ 2 → j / t = i / t → i < j → a j = true) ∨
  (a i = true ∧ ∀ j, j < t ^ 2 → a j = true → j / t ≤ i / t)

end MSTUB
