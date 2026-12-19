module

import Probability.Multivariate.Transform
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Probability.Multivariate

#print axioms law_transform
#print axioms integral_transform

-- 点质量模型：先取差再平方，换元前后的期望均为 9。
example :
    (∫ z : ℝ × ℝ, (z.1 - z.2)^2
      ∂jointLaw (Measure.dirac (2 : ℝ)) id (fun x ↦ x + 3)) = 9 := by
  have hY : Measurable (fun x : ℝ ↦ x + 3) := by fun_prop
  have h := (integral_transform measurable_id.aemeasurable hY.aemeasurable
    (T := fun z : ℝ × ℝ ↦ z.1 - z.2) (by fun_prop)
    (f := fun x ↦ x ^ 2) (by fun_prop) (μ := Measure.dirac (2 : ℝ))).2
  rw [← h, integral_dirac]
  norm_num
