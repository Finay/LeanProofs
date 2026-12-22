import Mathlib

/-! Partitions into distinct parts, represented by the finite set of their parts, and their
perimeter (largest hook length). -/

namespace FPP

/-- The perimeter (largest hook length) of a partition into distinct parts given by its set of
parts: the largest part plus the number of parts, minus one. -/
def perimeter (s : Finset ℕ) : ℕ := s.sup id + s.card - 1

/-- Number of odd parts. -/
def oddParts (s : Finset ℕ) : ℕ := (s.filter Odd).card

/-- Number of even parts. -/
def evenParts (s : Finset ℕ) : ℕ := (s.filter Even).card

/-- All nonempty partitions into distinct (positive) parts with perimeter `n`. A part is at most
`n`, so they are subsets of `{1, …, n}`. -/
def distinctWithPerimeter (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (n + 1)).powerset.filter fun s => 0 ∉ s ∧ s.Nonempty ∧ perimeter s = n

/-- `rd_o(n)`: partitions into distinct parts with perimeter `n` having more odd than even parts. -/
def rdOdd (n : ℕ) : ℕ := ((distinctWithPerimeter n).filter fun s => evenParts s < oddParts s).card

/-- `rd_e(n)`: partitions into distinct parts with perimeter `n` having more even than odd parts. -/
def rdEven (n : ℕ) : ℕ := ((distinctWithPerimeter n).filter fun s => oddParts s < evenParts s).card

end FPP
