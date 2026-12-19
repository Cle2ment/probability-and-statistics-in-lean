module

public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Probability.RealValued.Distributions

private theorem poisson_weight_succ (r : ℝ≥0) (n : ℕ) :
    (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) * (n + 1) =
      (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ)) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hf : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp

private theorem poisson_weighted_count_hasSum (r : ℝ≥0) :
    HasSum
      (fun n : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ) * n)
      (r : ℝ) := by
  let f : ℕ → ℝ := fun n ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ) * n
  have htail : HasSum (fun n ↦ f (n + 1)) (r : ℝ) := by
    simpa only [f, Nat.cast_succ, poisson_weight_succ, mul_one] using
      (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  simpa [f] using (hasSum_nat_add_iff 1).mp htail

/-- 泊松计数的加权绝对值级数收敛，所以计数可积，包括强度为零的情形。 -/
theorem poisson_count_integrable (r : ℝ≥0) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simpa [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using
    (poisson_weighted_count_hasSum r).summable

/-- 对泊松质量函数乘以计数，再把级数下标移一位，得到期望等于强度。 -/
theorem poisson_mean (r : ℝ≥0) :
    (∫ n : ℕ, (n : ℝ) ∂poissonMeasure r) = (r : ℝ) := by
  rw [integral_poissonMeasure]
  exact (poisson_weighted_count_hasSum r).tsum_eq

end Probability.RealValued.Distributions
