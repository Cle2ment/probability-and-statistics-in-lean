module

import Probability.Conditioning.Expectation

open MeasureTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! 常数在任何信息下保持不变；没有信息时只能得到常数期望。 -/
example {m : MeasurableSpace Ω} (hm : m ≤ mΩ) :
    μ[(fun _ : Ω => (3 : ℝ)) | m] = fun _ => 3 :=
  condExp_const hm 3

example (X : Ω → ℝ) : μ[X | ⊥] = fun _ => ∫ x, X x ∂μ := by
  simp

#print axioms Probability.RealValued.conditionalExpectation_setIntegral
#print axioms Probability.RealValued.conditionalExpectation_tower
#print axioms Probability.RealValued.integral_conditionalExpectation
