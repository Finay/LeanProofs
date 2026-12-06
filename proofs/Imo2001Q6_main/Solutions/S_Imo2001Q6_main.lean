import Mathlib.Tactic

namespace CGSol.S_Imo2001Q6_main


theorem solution (a b c d : ℤ) (hd : 0 < d) (hdc : d < c) (hcb : c < b) (hba : b < a)
    (h : a * c + b * d = (b + d + a - c) * (b + d - a + c)) :
    ¬ Prime (a * b + c * d) := by
  intro hp
  have key : a ^ 2 - a * c + c ^ 2 = b ^ 2 + b * d + d ^ 2 := by nlinarith
  have hdvd : a * c + b * d ∣ (a * d + b * c) * (a * b + c * d) := by
    refine ⟨b ^ 2 + b * d + d ^ 2, ?_⟩
    linear_combination (b * d) * key
  have h1 : 0 < a * c + b * d := by nlinarith
  have h2 : 0 < a * d + b * c := by nlinarith
  have h3 : a * c + b * d < a * b + c * d := by nlinarith
  have h4 : a * d + b * c < a * c + b * d := by nlinarith
  have hndvd : ¬ (a * b + c * d ∣ a * c + b * d) := fun hx =>
    absurd (Int.le_of_dvd h1 hx) (not_le.mpr h3)
  have hcop : IsCoprime (a * b + c * d) (a * c + b * d) :=
    (Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hndvd
  have := hcop.symm.dvd_of_dvd_mul_right hdvd
  exact absurd (Int.le_of_dvd h2 this) (not_le.mpr h4)


end CGSol.S_Imo2001Q6_main
