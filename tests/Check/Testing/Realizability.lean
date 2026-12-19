import Probability.Testing.Realizability

open Probability.RealValued.Testing Probability.RealValued.Bernoulli
open Probability.RealValued.Bernoulli.Realizability

#print axioms Probability.RealValued.Bernoulli.Realizability.bernsteinCurve
#print axioms Probability.RealValued.Bernoulli.Realizability.bernsteinCurve_eq_sum
#print axioms Probability.RealValued.Bernoulli.Realizability.mean_eq_bernsteinCurve_iff
#print axioms Probability.RealValued.Bernoulli.Realizability.exists_valid_mean_eq_bernsteinCurve_iff
#print axioms Probability.RealValued.Bernoulli.Realizability.exists_nonrandomized_mean_eq_bernsteinCurve_iff
#print axioms Probability.RealValued.Bernoulli.Realizability.exists_count_nonrandomized_mean_eq_bernsteinCurve_iff
#print axioms Probability.RealValued.Bernoulli.Realizability.bernsteinCurve_scaled_variance
#print axioms Probability.RealValued.Bernoulli.Realizability.bernsteinCurve_eq_scaled_variance_iff
#print axioms Probability.RealValued.Bernoulli.Realizability.exists_valid_mean_eq_scaled_variance_iff
#print axioms Probability.RealValued.Bernoulli.Realizability.exists_valid_mean_eq_scaled_variance_adjacent_iff
#print axioms Probability.RealValued.Bernoulli.Realizability.count_nonrandomized_two_sample_sizes_constant

-- 两次观测的门槛为 2，因此倍数 3 不可行。
example : ¬ ∃ φ : Outcome 2 → ℝ, Valid φ ∧
    ∀ p ∈ Set.Ioo (0 : ℝ) 1, mean p φ = 3 * (p * (1 - p)) := by
  rw [exists_valid_mean_eq_scaled_variance_iff (n := 2) (by decide) (by norm_num)]
  norm_num

-- 两次观测可以恰好达到门槛。
example : ∃ φ : Outcome 2 → ℝ, Valid φ ∧
    ∀ p ∈ Set.Ioo (0 : ℝ) 1, mean p φ = 2 * (p * (1 - p)) :=
  (exists_valid_mean_eq_scaled_variance_iff (n := 2) (by decide) (by norm_num)).mpr
    (by norm_num)

-- 三次观测时，倍数 3 正好达到门槛。
example : ∃ φ : Outcome 3 → ℝ, Valid φ ∧
    ∀ p ∈ Set.Ioo (0 : ℝ) 1, mean p φ = 3 * (p * (1 - p)) :=
  (exists_valid_mean_eq_scaled_variance_iff (n := 3) (by decide) (by norm_num)).mpr
    (by norm_num)
