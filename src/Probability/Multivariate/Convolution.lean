module

public import Probability.Multivariate.Transform

@[expose] public section

/-! 独立和的律是两个边缘律的卷积；求其事件概率时，内积分是在平移后的事件上取值。 -/

open MeasureTheory ProbabilityTheory Set

namespace Probability.Multivariate

variable {Ω M : Type*} [MeasurableSpace Ω] [AddMonoid M] [MeasurableSpace M]
variable [MeasurableAdd₂ M] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → M}

/-- 和是由联合律沿加法推前得到的；独立时，被推前的是边缘律的乘积。 -/
theorem law_add_of_independent (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (h : X ⟂ᵢ[μ] Y) :
    μ.map (fun ω ↦ X ω + Y ω) = Measure.conv (μ.map X) (μ.map Y) := by
  have hj := (indepFun_iff_jointLaw_eq_prod hX hY).mp h
  rw [jointLaw_fst hX hY, jointLaw_snd hX hY] at hj
  rw [law_transform hX hY (T := fun z : M × M ↦ z.1 + z.2) measurable_add, hj, Measure.conv]

/-- 独立和落在可测集合的概率等于第二个边缘律对各平移截面的取值，
再用第一个边缘律平均。 -/
theorem measure_add_mem_of_independent (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (h : X ⟂ᵢ[μ] Y) {s : Set M} (hs : MeasurableSet s) :
    μ {ω | X ω + Y ω ∈ s} =
      ∫⁻ x, (μ.map Y) {y | x + y ∈ s} ∂(μ.map X) := by
  have hXY : AEMeasurable (fun ω ↦ X ω + Y ω) μ := hX.add hY
  change μ ((fun ω ↦ X ω + Y ω) ⁻¹' s) = _
  rw [← Measure.map_apply_of_aemeasurable hXY hs, law_add_of_independent hX hY h,
    Measure.conv, Measure.map_apply measurable_add hs,
    Measure.prod_apply (measurable_add hs)]
  rfl

end Probability.Multivariate
