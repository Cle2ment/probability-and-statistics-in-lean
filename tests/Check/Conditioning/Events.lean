module

import Probability.Conditioning.Events
import Mathlib.Data.Fintype.Basic

open Probability

/-! 两组有正概率，第三组有一个权重为零的结果。 -/
private def law : Distribution (Fin 4) where
  rows := [⟨0, 1 / 4, by decide +kernel⟩, ⟨1, 1 / 4, by decide +kernel⟩,
    ⟨2, 1 / 2, by decide +kernel⟩, ⟨3, 0, by decide +kernel⟩]
  normalized := by decide +kernel

private def group (ω : Fin 4) : Fin 3 :=
  if ω < 2 then 0 else if ω = 2 then 1 else 2

private def observed (ω : Fin 4) : Prop := ω = 1 ∨ ω = 2

private instance : DecidablePred observed := fun ω =>
  inferInstanceAs (Decidable (ω = 1 ∨ ω = 2))

private def score (ω : Fin 4) : ℚ :=
  if ω = 0 then 0 else if ω = 1 then 2 else if ω = 2 then 4 else 8

example : law.prob observed = 3 / 4 := by decide +kernel

example : law.condProb observed (fun ω => group ω = 0) = 1 / 2 := by decide +kernel

example : law.condProb (fun ω => group ω = 0) observed = 1 / 3 := by
  rw [law.bayes _ observed (by decide +kernel)]
  decide +kernel

example : law.condProb (fun ω => group ω = 2) observed = 0 := by decide +kernel

example : law.prob (fun ω => group ω = 2) = 0 := by decide +kernel

example : law.condProb observed (fun ω => group ω = 2) = 0 := by
  exact law.condProb_of_prob_eq_zero _ _ (by decide +kernel)

example : law.groupCondMean group score 0 = 1 ∧
    law.groupCondMean group score 2 = 4 ∧ law.groupCondMean group score 3 = 0 := by
  decide +kernel

example : law.mean (law.groupCondMean group score) = 5 / 2 := by
  rw [law.mean_groupCondMean Finset.univ group (fun _ => Finset.mem_univ _)]
  decide +kernel

example :
    law.groupCondMean ((fun _ : Fin 3 => false) ∘ group) (law.groupCondMean group score) 3 =
      5 / 2 := by
  rw [law.groupCondMean_tower Finset.univ group (fun _ => Finset.mem_univ _) _ score]
  decide +kernel

#print axioms Probability.weightedSum
#print axioms Probability.Distribution.meanOn
#print axioms Probability.Distribution.condMean
#print axioms Probability.Distribution.condProb
#print axioms Probability.Distribution.condProb_eq_condMean_indicator
#print axioms Probability.Distribution.condProb_of_prob_eq_zero
#print axioms Probability.Distribution.condMean_of_prob_eq_zero
#print axioms Probability.Distribution.prob_mul_condMean
#print axioms Probability.Distribution.prob_mul_condProb
#print axioms Probability.Distribution.groupCondMean
#print axioms Probability.Distribution.meanOn_groupCondMean
#print axioms Probability.Distribution.mean_groupCondMean
#print axioms Probability.Distribution.mean_mul_groupCondMean
#print axioms Probability.Distribution.groupCondMean_tower
#print axioms Probability.Distribution.sum_prob_mul_condMean
#print axioms Probability.Distribution.totalProbability
#print axioms Probability.Distribution.bayes
#print axioms Probability.Distribution.bayes_fibers
