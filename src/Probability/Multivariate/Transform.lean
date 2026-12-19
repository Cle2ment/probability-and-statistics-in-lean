module

public import Probability.Multivariate.JointLaw
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-! 可测变换与取联合律交换；变换后统计量的期望可在原联合律上积分。 -/

open MeasureTheory

namespace Probability.Multivariate

variable {Ω E F G : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
variable [MeasurableSpace G] {μ : Measure Ω} {X : Ω → E} {Y : Ω → F} {T : E × F → G}

/-- 对坐标对先作变换再取律，等价于直接推前联合律。 -/
theorem law_transform (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (hT : Measurable T) :
    μ.map (fun ω ↦ T (X ω, Y ω)) = (jointLaw μ X Y).map T :=
  (hT.aemeasurable.map_map_of_aemeasurable (hX.prodMk hY)).symm

/-- 变换后统计量的可积性和期望可同时由联合律计算。 -/
theorem integral_transform (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hT : Measurable T) {f : G → ℝ} (hf : Measurable f) :
    (Integrable (fun ω ↦ f (T (X ω, Y ω))) μ ↔
      Integrable (fun z ↦ f (T z)) (jointLaw μ X Y)) ∧
    (∫ ω, f (T (X ω, Y ω)) ∂μ) = ∫ z, f (T z) ∂jointLaw μ X Y := by
  have hm := (hf.comp hT).aestronglyMeasurable (μ := jointLaw μ X Y)
  exact ⟨(integrable_map_measure hm (hX.prodMk hY)).symm,
    (integral_map (hX.prodMk hY) hm).symm⟩

end Probability.Multivariate
