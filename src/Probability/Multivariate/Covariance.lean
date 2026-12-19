module

public import Mathlib.Probability.Moments.Variance

@[expose] public section

/-! 平方可积的实值坐标可组成任意有限线性组合；二阶矩由协方差二次型计算。 -/

open MeasureTheory ProbabilityTheory

namespace Probability.Multivariate

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ι → Ω → ℝ} {Y : κ → Ω → ℝ} {s : Finset ι} {t : Finset κ}

/-- 两个线性组合的协方差按坐标双线性展开。 -/
theorem covariance_linear_combinations (a : ι → ℝ) (b : κ → ℝ)
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hY : ∀ j ∈ t, MemLp (Y j) 2 μ) :
    covariance (∑ i ∈ s, a i • X i) (∑ j ∈ t, b j • Y j) μ =
      ∑ i ∈ s, ∑ j ∈ t, a i * b j * covariance (X i) (Y j) μ := by
  rw [covariance_sum_sum' (fun i hi ↦ (hX i hi).const_smul (a i))
    (fun j hj ↦ (hY j hj).const_smul (b j))]
  simp only [covariance_smul_left, covariance_smul_right, mul_assoc, mul_left_comm]

/-- 方差是协方差矩阵在权重向量处的二次型。 -/
theorem variance_linear_combination (a : ι → ℝ) (hX : ∀ i ∈ s, MemLp (X i) 2 μ) :
    variance (∑ i ∈ s, a i • X i) μ =
      ∑ i ∈ s, ∑ j ∈ s, a i * a j * covariance (X i) (X j) μ := by
  have h : MemLp (∑ i ∈ s, a i • X i) 2 μ :=
    memLp_finsetSum' s (fun i hi ↦ (hX i hi).const_smul (a i))
  rw [← covariance_self h.aemeasurable, covariance_linear_combinations a a hX hX]

/-- 两两不相关时，线性组合的方差只保留对角项；允许零权重与空坐标组。 -/
theorem variance_linear_combination_of_uncorrelated (a : ι → ℝ)
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → covariance (X i) (X j) μ = 0) :
    variance (∑ i ∈ s, a i • X i) μ = ∑ i ∈ s, a i ^ 2 * variance (X i) μ := by
  classical
  rw [variance_linear_combination a hX]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji ↦ by rw [hc i hi j hj hji.symm, mul_zero]),
    covariance_self (hX i hi).aemeasurable, pow_two]

end Probability.Multivariate
