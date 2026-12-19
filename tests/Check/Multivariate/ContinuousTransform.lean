module

import Probability.Multivariate.ContinuousTransform

open MeasureTheory Probability.Multivariate Set

#print axioms unitUniform_isProbabilityMeasure
#print axioms square_double_rectangle

-- 原像矩形边长均为 1/2，故变换后的矩形概率为 1/4。
example :
    (unitUniform.prod unitUniform).map (fun z : ℝ × ℝ ↦ (z.1 ^ 2, 2 * z.2))
      (Iic (1 / 4) ×ˢ Iic 1) = ENNReal.ofReal (1 / 4) := by
  rw [square_double_rectangle (by norm_num) (by norm_num) (by norm_num)]
  have h : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  rw [h, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

-- 虽然平方在零处导数为零，该边界矩形仍有零质量。
example :
    (unitUniform.prod unitUniform).map (fun z : ℝ × ℝ ↦ (z.1 ^ 2, 2 * z.2))
      (Iic 0 ×ˢ Iic 2) = 0 := by
  rw [square_double_rectangle (by norm_num) (by norm_num) (by norm_num)]
  simp
