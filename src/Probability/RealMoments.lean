module

public import Mathlib.Probability.Moments.Variance

@[expose] public section

/-!
实值随机变量的样本均值。样本空间不要求有限或离散。
有限方差用 MemLp X 2 μ 明确约束；单独给实值 variance 一个上界并不充分。
-/

open MeasureTheory ProbabilityTheory Finset

namespace Probability.RealValued

variable {Ω : Type*}

/-- 前 n 项的算术平均，从下标 0 开始。n = 0 取零，仅用于补全序列。 -/
noncomputable def average (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ range n, X i

theorem average_apply (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    average X n ω = (∑ i ∈ range n, X i ω) / n := by
  simp only [average, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

variable [MeasurableSpace Ω] {μ : Measure Ω}
variable {X : ℕ → Ω → ℝ} {n : ℕ} {m V ε : ℝ}

/-- 相同的期望足以保证无偏性，不需要独立或同分布。 -/
theorem integral_average (hn : 0 < n) (h₁ : ∀ i, Integrable (X i) μ)
    (hm : ∀ i, (∫ ω, X i ω ∂μ) = m) : (∫ ω, average X n ω ∂μ) = m := by
  simp only [average, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => h₁ i)]
  simp only [hm, sum_const, card_range, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (a := (n : ℝ)) (by exact_mod_cast hn.ne') m

variable [IsProbabilityMeasure μ]

/-- 展开协方差双重求和，两两不相关使得只有对角线项保留。 -/
theorem variance_average (h₂ : ∀ i, MemLp (X i) 2 μ)
    (hc : Pairwise fun i j => covariance (X i) (X j) μ = 0) (n : ℕ) :
    variance (average X n) μ =
      ((n : ℝ)⁻¹) ^ 2 * ∑ i ∈ range n, variance (X i) μ := by
  rw [average, variance_smul, variance_sum' (fun i _ => h₂ i)]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← covariance_self (h₂ i).aemeasurable]
  exact Finset.sum_eq_single_of_mem i hi fun j _ hji => hc hji.symm

/-- 不要求各项同分布，甚至不要求方差相等；共同上界 V 即可。 -/
theorem variance_average_le (hn : 0 < n) (h₂ : ∀ i, MemLp (X i) 2 μ)
    (hc : Pairwise fun i j => covariance (X i) (X j) μ = 0)
    (hv : ∀ i, variance (X i) μ ≤ V) :
    variance (average X n) μ ≤ V / n := by
  rw [variance_average h₂ hc]
  calc
    _ ≤ ((n : ℝ)⁻¹) ^ 2 * ∑ _i ∈ range n, V :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hv i) (sq_nonneg _)
    _ = V / n := by
      rw [sum_const, card_range, nsmul_eq_mul]
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp

/-- 从样本均值的二阶可积性和方差上界推出切比雪夫尾界。 -/
theorem average_tail_le (hn : 0 < n) (hε : 0 < ε) (h₂ : ∀ i, MemLp (X i) 2 μ)
    (hm : ∀ i, (∫ ω, X i ω ∂μ) = m)
    (hc : Pairwise fun i j => covariance (X i) (X j) μ = 0)
    (hv : ∀ i, variance (X i) μ ≤ V) :
    μ {ω | ε ≤ |average X n ω - m|} ≤ ENNReal.ofReal (V / n / ε ^ 2) := by
  have hmean := integral_average hn (fun i => (h₂ i).integrable (by norm_num)) hm
  have hmem : MemLp (average X n) 2 μ :=
    (memLp_finsetSum' (range n) (fun i _ => h₂ i)).const_smul (n : ℝ)⁻¹
  have h := meas_ge_le_variance_div_sq hmem hε
  rw [hmean] at h
  exact h.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (variance_average_le hn h₂ hc hv) (sq_nonneg ε)))

end Probability.RealValued
