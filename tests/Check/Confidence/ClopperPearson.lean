import Probability.Confidence.ClopperPearson

open Probability.RealValued Probability.RealValued.Bernoulli

#print axioms lowerCountTail_sum
#print axioms upperCountTail_sum
#print axioms lowerCountTail_antitone
#print axioms upperCountTail_monotone
#print axioms clopperPearson_ordConnected
#print axioms clopperPearson_coverage
#print axioms lowerCountTail_zero
#print axioms upperCountTail_all
#print axioms clopperPearson_zero
#print axioms clopperPearson_all
#print axioms clopperPearson_coverage_at_zero
#print axioms clopperPearson_coverage_at_one
#print axioms clopperPearson_strict_conservatism

-- 抛一次硬币，零成功时保留闭区间 [0, 3/4]，全成功时保留 [1/4, 1]。
example : clopperPearson 1 0 (1 / 2) = Set.Icc 0 (3 / 4) := by
  rw [clopperPearson_zero 1 (by norm_num)]
  ext p
  change (0 ≤ p ∧ p ≤ 1) ∧ (1 / 2 : ℝ) / 2 ≤ (1 - p)^1 ↔ 0 ≤ p ∧ p ≤ 3 / 4
  constructor
  · rintro ⟨⟨hp, _⟩, h⟩
    exact ⟨hp, by simp only [pow_one] at h; linarith⟩
  · rintro ⟨hp, h⟩
    exact ⟨⟨hp, by linarith⟩, by simp only [pow_one]; linarith⟩

example : clopperPearson 1 1 (1 / 2) = Set.Icc (1 / 4) 1 := by
  rw [clopperPearson_all 1 (by norm_num)]
  ext p
  change (0 ≤ p ∧ p ≤ 1) ∧ (1 / 2 : ℝ) / 2 ≤ p^1 ↔ 1 / 4 ≤ p ∧ p ≤ 1
  constructor
  · rintro ⟨⟨_, hp⟩, h⟩
    exact ⟨by simp only [pow_one] at h; linarith, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨⟨by linarith, hp⟩, by simp only [pow_one]; linarith⟩

-- 空样本时两个尾概率都是 1，所有可行的参数都被保留。
example : clopperPearson 0 0 (1 / 2) = Set.Icc 0 1 := by
  rw [clopperPearson_zero 0 (by norm_num)]
  ext p
  change ((0 ≤ p ∧ p ≤ 1) ∧ (1 / 2 : ℝ) / 2 ≤ (1 - p)^0) ↔ (0 ≤ p ∧ p ≤ 1)
  exact ⟨And.left, fun hp => ⟨hp, by norm_num⟩⟩

-- 两次公平试验，观察到一次成功时，两尾都包含恰好一次成功的质量。
example : lowerCountTail 2 1 (1 / 2) = 3 / 4 ∧ upperCountTail 2 1 (1 / 2) = 3 / 4 := by
  rw [lowerCountTail_sum, upperCountTail_sum]
  norm_num [Finset.sum_range_succ, bernoulliLikelihood, Nat.choose]
