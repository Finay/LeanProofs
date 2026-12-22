import Mathlib

namespace FG

open MeasureTheory ProbabilityTheory

/-- The hypotheses of Feige's inequality: `X 0, …, X (n−1)` are independent, measurable,
nonnegative and integrable random variables, each with mean exactly `1`. -/
def Hyp {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ} (X : Fin n → Ω → ℝ) : Prop :=
  iIndepFun X μ ∧ (∀ i, Measurable (X i)) ∧ (∀ i ω, 0 ≤ X i ω) ∧
    (∀ i, Integrable (X i) μ) ∧ (∀ i, ∫ ω, X i ω ∂μ = 1)

end FG
