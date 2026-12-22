import Mathlib

namespace SC

/-- The set of zeros of a complex polynomial. -/
def zeros (p : Polynomial ℂ) : Set ℂ := {z | p.IsRoot z}

end SC
