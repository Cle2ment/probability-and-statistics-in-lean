module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Probability.RealValued.Distributions

/-- 非退化正态分布先减去均值，再除以标准差，得到标准正态分布。 -/
theorem normal_standardize (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal m v).map (fun x ↦ (x - m) / Real.sqrt (v : ℝ)) = gaussianReal 0 1 := by
  change (gaussianReal m v).map ((· / Real.sqrt (v : ℝ)) ∘ (· - m)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_sub_const,
    gaussianReal_map_div_const, sub_self, zero_div]
  have hs : NNReal.mk (Real.sqrt (v : ℝ) ^ 2) (sq_nonneg _) = v :=
    NNReal.eq (Real.sq_sqrt v.coe_nonneg)
  rw [hs, div_self hv]

/-- 任意非退化正态分布的分布函数，可用标准正态分布的分布函数计算。 -/
theorem normal_cdf_standardize (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    cdf (gaussianReal m v) x =
      cdf (gaussianReal 0 1) ((x - m) / Real.sqrt (v : ℝ)) := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hs := Real.sqrt_pos.2 hv'
  simp only [cdf_eq_real]
  rw [← normal_standardize m hv, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  congr 1
  ext y
  simp only [mem_preimage, mem_Iic]
  rw [div_le_div_iff_of_pos_right hs, sub_le_sub_iff_right]

end Probability.RealValued.Distributions
