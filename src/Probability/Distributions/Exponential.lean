module

public import Mathlib.Probability.Distributions.Exponential

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace Probability.RealValued.Distributions

/-- 指数分布在非负时间的生存函数，由分布函数取补得到。 -/
theorem exponential_tail {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    (expMeasure r).real (Ioi x) = Real.exp (-(r * x)) := by
  let := isProbabilityMeasure_expMeasure hr
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
    cdf_expMeasure_eq hr, ite_eq_left hx, sub_sub_cancel]

/-- 已等待 `s` 后再等待超过 `t` 的条件概率，与从零开始等待超过 `t` 的概率相同。 -/
theorem exponential_memoryless {r s t : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (expMeasure r).real (Ioi (s + t)) / (expMeasure r).real (Ioi s) =
      (expMeasure r).real (Ioi t) := by
  rw [exponential_tail hr (add_nonneg hs ht), exponential_tail hr hs, exponential_tail hr ht,
    mul_add, neg_add, Real.exp_add]
  exact mul_div_cancel_left₀ _ (Real.exp_pos _).ne'

end Probability.RealValued.Distributions
