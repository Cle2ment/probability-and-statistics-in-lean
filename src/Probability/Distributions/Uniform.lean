module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace Probability.RealValued.Distributions

/-- 将 Lebesgue 测度在闭区间上归一化。区间非退化是概率测度的必要条件。 -/
noncomputable def intervalUniform (a b : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond volume (Icc a b)

/-- 非退化闭区间上的归一化 Lebesgue 测度是概率测度。 -/
theorem intervalUniform_isProbability {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (intervalUniform a b) := by
  apply cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top

/-- 截取区间的长度给出分布函数，公式同时覆盖两个端点及区间之外。 -/
theorem intervalUniform_cdf {a b : ℝ} (hab : a < b) (x : ℝ) :
    cdf (intervalUniform a b) x = max (min b x - a) 0 / (b - a) := by
  let := intervalUniform_isProbability hab
  have hset : Icc a b ∩ Iic x = Icc a (min b x) := by
    ext y
    simp only [mem_inter_iff, mem_Icc, mem_Iic, le_min_iff]
    tauto
  rw [cdf_eq_real, measureReal_def, intervalUniform, cond_apply measurableSet_Icc,
    hset, ENNReal.toReal_mul, ENNReal.toReal_inv, Real.volume_Icc, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), ENNReal.toReal_ofReal']
  rw [div_eq_mul_inv, mul_comm]

end Probability.RealValued.Distributions
