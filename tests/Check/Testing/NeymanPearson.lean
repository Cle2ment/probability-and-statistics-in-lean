module

import Probability.Testing.Threshold
import Mathlib.Tactic.NormNum

open Probability.RealValued Probability.RealValued.Testing

#print axioms mostPowerful
#print axioms mostPowerful_eq_conditions
#print axioms mostPowerful_unique_of_no_ties
#print axioms upperTailTest_valid
#print axioms exists_upperTailTest
#print axioms exists_mostPowerful_threshold

private theorem bool_univ : (Finset.univ : Finset Bool) = {false, true} := by decide

private noncomputable def pointMass : FiniteModel Bool Bool where
  weight θ x := if x = θ then 1 else 0
  nonneg θ x := by split <;> norm_num
  total θ := by cases θ <;> simp

-- 原假设权重为零而备择权重为正的点，水平为零时仍须拒绝。
example :
    pointMass.expectation false (thresholdTest pointMass false true 0 0) = 0 ∧
    pointMass.expectation true (thresholdTest pointMass false true 0 0) = 1 := by
  norm_num [FiniteModel.expectation, bool_univ, Finset.sum_insert, thresholdTest, pointMass]

-- 两个假设相同时，边界随机化可以精确达到非整数的水平。
example :
    pointMass.expectation false (thresholdTest pointMass false false 1 (1 / 3)) = 1 / 3 := by
  norm_num [FiniteModel.expectation, bool_univ, Finset.sum_insert, thresholdTest, pointMass]

-- 一般上尾检验可以使用负临界值，不会从原假设零权重的点选择临界值。
example : ∃ γ ∈ Set.Icc (0 : ℝ) 1,
    pointMass.expectation false (upperTailTest (fun x : Bool => if x then 4 else -2) (-2) γ) =
      1 / 3 := by
  obtain ⟨c, γ, ⟨x, hx, hxc⟩, hg, hsize⟩ :=
    exists_upperTailTest pointMass false (fun x : Bool => if x then 4 else -2)
      (α := 1 / 3) ⟨by norm_num, by norm_num⟩
  have hfalse : x = false := by
    cases x <;> simp_all [pointMass]
  have hc : c = -2 := by simpa [hfalse] using hxc.symm
  exact ⟨γ, hg, hc ▸ hsize⟩

-- 水平为一时也存在恰好用尽水平的最强阈值检验。
example : ∃ c γ, pointMass.expectation false (thresholdTest pointMass false true c γ) = 1 ∧
    IsMostPowerful pointMass false true 1 (thresholdTest pointMass false true c γ) := by
  obtain ⟨c, γ, _, _, hsize, hopt, _⟩ :=
    exists_mostPowerful_threshold pointMass false true (α := 1) ⟨by norm_num, le_rfl⟩
  exact ⟨c, γ, hsize, hopt⟩
