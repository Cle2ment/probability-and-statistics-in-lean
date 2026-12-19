module

import Probability.Distributions.Normal

open MeasureTheory ProbabilityTheory
open Probability.RealValued.Distributions

example : (gaussianReal 3 4).map (fun x ↦ (x - 3) / 2) = gaussianReal 0 1 := by
  have hs : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simpa [hs] using normal_standardize 3 (v := 4) (by norm_num)

example : cdf (gaussianReal 3 4) 3 = cdf (gaussianReal 0 1) 0 := by
  rw [normal_cdf_standardize 3 (v := 4) (by norm_num)]
  simp

example : cdf (gaussianReal 3 0) 3 = 1 := by
  rw [gaussianReal_zero_var, cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
  simp

#print axioms normal_standardize
#print axioms normal_cdf_standardize
