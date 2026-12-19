module

import Probability.Distributions.Uniform

open ProbabilityTheory
open Probability.RealValued.Distributions

example : cdf (intervalUniform 2 6) 3 = 1 / 4 := by
  rw [intervalUniform_cdf (by norm_num : (2 : ℝ) < 6)]
  norm_num

example : cdf (intervalUniform 2 6) 2 = 0 := by
  rw [intervalUniform_cdf (by norm_num : (2 : ℝ) < 6)]
  norm_num

example : cdf (intervalUniform 2 6) 6 = 1 := by
  rw [intervalUniform_cdf (by norm_num : (2 : ℝ) < 6)]
  norm_num

example : cdf (intervalUniform 2 6) 1 = 0 := by
  rw [intervalUniform_cdf (by norm_num : (2 : ℝ) < 6)]
  norm_num

example : cdf (intervalUniform 2 6) 7 = 1 := by
  rw [intervalUniform_cdf (by norm_num : (2 : ℝ) < 6)]
  norm_num

#print axioms intervalUniform
#print axioms intervalUniform_isProbability
#print axioms intervalUniform_cdf
