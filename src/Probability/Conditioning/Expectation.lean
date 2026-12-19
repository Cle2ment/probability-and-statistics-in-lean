module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

@[expose] public section

/-! 一般概率空间以子 σ-代数表示可用信息。条件期望直接使用 Mathlib 的版本。 -/

open MeasureTheory

namespace Probability.RealValued

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {m m₁ m₂ : MeasurableSpace Ω} {X : Ω → ℝ}

/-- 条件期望在较小 σ-代数的每个可测事件上保持积分。 -/
theorem conditionalExpectation_setIntegral (hm : m ≤ mΩ) (hX : Integrable X μ)
    {s : Set Ω} (hs : MeasurableSet[m] s) :
    (∫ x in s, μ[X | m] x ∂μ) = ∫ x in s, X x ∂μ :=
  setIntegral_condExp hm hX hs

/-- 先按较细信息取条件期望，再按较粗信息取条件期望，结果几乎处处相同。 -/
theorem conditionalExpectation_tower (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ mΩ)
    (_hX : Integrable X μ) : μ[μ[X | m₂] | m₁] =ᵐ[μ] μ[X | m₁] :=
  condExp_condExp_of_le h₁₂ h₂

/-- 对按任意子 σ-代数所得的条件期望取积分，恢复原期望。 -/
theorem integral_conditionalExpectation (hm : m ≤ mΩ) (_hX : Integrable X μ) :
    (∫ x, μ[X | m] x ∂μ) = ∫ x, X x ∂μ :=
  integral_condExp hm

end Probability.RealValued
