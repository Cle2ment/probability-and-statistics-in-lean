module

import Probability.Distributions.Poisson

open MeasureTheory ProbabilityTheory
open Probability.RealValued.Distributions

example : (∫ n : ℕ, (n : ℝ) ∂poissonMeasure 2) = 2 := by
  simpa using poisson_mean 2

example : (∫ n : ℕ, (n : ℝ) ∂poissonMeasure 0) = 0 := by
  simpa using poisson_mean 0

example : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure 0) :=
  poisson_count_integrable 0

#print axioms poisson_count_integrable
#print axioms poisson_mean
