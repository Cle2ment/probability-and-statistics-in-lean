module

import Probability.Multivariate.Covariance

open MeasureTheory ProbabilityTheory Probability.Multivariate

#print axioms covariance_linear_combinations
#print axioms variance_linear_combination
#print axioms variance_linear_combination_of_uncorrelated

-- 空线性组合没有方差。
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (a : ℕ → ℝ) :
    variance (∑ i ∈ (∅ : Finset ℕ), a i • X i) μ = 0 := by
  rw [variance_linear_combination a (fun i hi ↦ (Finset.notMem_empty i hi).elim)]
  simp

-- 两项完全相关，权重分别为 1 和 -1 时，交叉项恰好抵消两个方差项。
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : MemLp X 2 μ) :
    variance (∑ i ∈ ({0, 1} : Finset ℕ), (if i = 0 then (1 : ℝ) else -1) • X) μ = 0 := by
  rw [variance_linear_combination (X := fun _ ↦ X) _ (fun _ _ ↦ hX)]
  norm_num
