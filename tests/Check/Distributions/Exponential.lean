module

import Probability.Distributions.Exponential

open MeasureTheory ProbabilityTheory Set
open Probability.RealValued.Distributions

example : (expMeasure 2).real (Ioi 3) = Real.exp (-6) := by
  rw [exponential_tail (by norm_num) (by norm_num)]
  norm_num

example : (expMeasure 2).real (Ioi 0) = 1 := by
  rw [exponential_tail (by norm_num) (by norm_num)]
  simp

example :
    (expMeasure 2).real (Ioi (3 + 1)) / (expMeasure 2).real (Ioi 3) = Real.exp (-2) := by
  rw [exponential_memoryless (by norm_num) (by norm_num) (by norm_num),
    exponential_tail (by norm_num) (by norm_num)]
  norm_num

#print axioms exponential_tail
#print axioms exponential_memoryless
