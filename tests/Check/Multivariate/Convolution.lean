module

import Probability.Multivariate.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory ProbabilityTheory Probability.Multivariate Set

#print axioms law_add_of_independent
#print axioms measure_add_mem_of_independent

-- 与确定的增量相加：卷积变成平移，原先位于 2 的点质量移到 5。
example : (Measure.dirac (2 : ℝ)).map (fun x ↦ x + 3) = Measure.dirac 5 := by
  have h : (id : ℝ → ℝ) ⟂ᵢ[Measure.dirac 2] (fun _ ↦ (3 : ℝ)) :=
    indepFun_const_right _ _
  change (Measure.dirac (2 : ℝ)).map (fun x ↦ id x + 3) = Measure.dirac 5
  rw [law_add_of_independent measurable_id.aemeasurable measurable_const.aemeasurable h,
    Measure.map_id, Measure.map_const, measure_univ, one_smul, Measure.dirac_conv_dirac]
  norm_num

-- 独立和的原像公式也适用于空事件。
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (h : X ⟂ᵢ[μ] Y) :
    (∫⁻ x, (μ.map Y) {y | x + y ∈ (∅ : Set ℝ)} ∂(μ.map X)) = 0 := by
  rw [← measure_add_mem_of_independent hX hY h MeasurableSet.empty]
  simp
