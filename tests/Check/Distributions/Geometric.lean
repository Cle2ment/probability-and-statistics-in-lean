module

import Probability.Distributions.Geometric

open MeasureTheory ProbabilityTheory Set
open Probability.RealValued.Distributions

private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

example : (geometricMeasure half).real (Ici 3) = 1 / 8 := by
  have hp : half ≠ 0 := by
    intro h
    have h' := congrArg (fun p : unitInterval ↦ (p : ℝ)) h
    norm_num [half] at h'
  rw [geometric_tail hp]
  norm_num [half]

example : (geometricMeasure (1 : unitInterval)).real (Ici 1) = 0 := by
  rw [geometric_tail one_ne_zero]
  simp

#print axioms geometric_tail
#print axioms geometric_tail_mul
