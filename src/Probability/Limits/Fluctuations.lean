module

public import Probability.Limits.RealMoments

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Probability.RealValued

variable {Ω : Type*}

/-- 均值误差乘以 √n。空前缀的波动量约定为零。 -/
noncomputable def fluctuation (X : ℕ → Ω → ℝ) (m : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt n * (average X n ω - m)

/-- 把平均值的波动改写为中心化和的形式。 -/
theorem fluctuation_eq_sum (X : ℕ → Ω → ℝ) (m : ℝ) (n : ℕ) (ω : Ω) :
    fluctuation X m n ω = (Real.sqrt n)⁻¹ * ((∑ i ∈ range n, X i ω) - n * m) := by
  rw [fluctuation, average_apply]
  by_cases hn : n = 0
  · simp [hn]
  have h : (0 : ℝ) < n := by positivity
  have hs := Real.sqrt_pos.mpr h
  apply mul_left_cancel₀ hs.ne'
  rw [mul_inv_cancel_left₀ hs.ne', ← mul_assoc, Real.mul_self_sqrt h.le, mul_sub,
    mul_div_cancel₀ _ h.ne']

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → ℝ} {n : ℕ} {v : ℝ}

/-- 只要各项方差相同且两两不相关，√n 就恰好抵消均值方差的衰减。
这里的方差等式本身不蕴含正态极限。 -/
theorem variance_fluctuation (hn : 0 < n) (h₂ : ∀ i, MemLp (X i) 2 μ)
    (hc : Pairwise fun i j => covariance (X i) (X j) μ = 0)
    (hv : ∀ i, variance (X i) μ = v) (m : ℝ) :
    variance (fluctuation X m n) μ = v := by
  have hmem : MemLp (average X n) 2 μ :=
    (memLp_finsetSum' (range n) (fun i _ => h₂ i)).const_smul (n : ℝ)⁻¹
  unfold fluctuation
  rw [variance_const_mul, variance_sub_const hmem.aestronglyMeasurable,
    Real.sq_sqrt (by positivity), variance_average h₂ hc]
  simp only [hv, sum_const, card_range, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

end Probability.RealValued
