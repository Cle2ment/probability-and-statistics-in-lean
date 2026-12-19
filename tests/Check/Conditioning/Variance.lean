module

import Probability.Conditioning.Variance
import Mathlib.Data.Fintype.Basic

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! 没有信息时，条件方差等于总体方差；已知常数的条件方差为零。 -/
example {X : Ω → ℝ} (hX : MemLp X 2 μ) : Var[X; μ | ⊥] = fun _ => Var[X; μ] :=
  condVar_bot hX.aemeasurable

example : Var[(fun _ : Ω => (7 : ℝ)); μ | ⊥] = 0 :=
  condVar_const bot_le 7

/-! 等概率观测的两组均值分别为 1 和 5，组内方差均为 1。 -/
private def law : Probability.Distribution (Bool × Bool) where
  rows := [⟨(false, false), 1 / 4, by decide +kernel⟩,
    ⟨(false, true), 1 / 4, by decide +kernel⟩,
    ⟨(true, false), 1 / 4, by decide +kernel⟩,
    ⟨(true, true), 1 / 4, by decide +kernel⟩]
  normalized := by decide +kernel

private def score (ω : Bool × Bool) : ℚ := (if ω.1 then 4 else 0) + (if ω.2 then 2 else 0)

example : law.mean (law.groupCondVar Prod.fst score) = 1 := by decide +kernel

example : law.variance (law.groupCondMean Prod.fst score) = 4 := by decide +kernel

example : law.variance score = 5 := by
  rw [law.variance_groupCondMean Finset.univ Prod.fst (fun _ => Finset.mem_univ _)]
  decide +kernel

#print axioms Probability.RealValued.totalVariance
#print axioms Probability.RealValued.conditionalVariance_of_known
#print axioms Probability.Distribution.groupCondVar
#print axioms Probability.Distribution.variance_groupCondMean
