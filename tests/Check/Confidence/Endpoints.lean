import Probability.Confidence.Endpoints

open Probability.RealValued Probability.RealValued.Bernoulli

#print axioms continuous_lowerCountTail
#print axioms continuous_upperCountTail
#print axioms one_le_lowerCountTail_add_upperCountTail
#print axioms clopperPearson_nonempty
#print axioms clopperPearson_isClosed
#print axioms clopperPearson_eq_Icc
#print axioms clopperPearson_empty_sample

-- 两次试验中恰好成功一次，显著性水平取 1/2；所得闭区间包含公平硬币参数。
example : ∃ l u : ℝ, 0 ≤ l ∧ l ≤ 1 / 2 ∧ 1 / 2 ≤ u ∧ u ≤ 1 ∧
    clopperPearson 2 1 (1 / 2) = Set.Icc l u := by
  have hα : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  obtain ⟨l, u, hl, _, hu, heq⟩ := clopperPearson_eq_Icc (n := 2) (k := 1) (by decide) hα
  have hp : (1 / 2 : ℝ) ∈ clopperPearson 2 1 (1 / 2) := by
    refine ⟨hα, ?_, ?_⟩
    · rw [lowerCountTail_sum]
      norm_num [Finset.sum_range_succ, bernoulliLikelihood, Nat.choose]
    · rw [upperCountTail_sum]
      norm_num [Finset.sum_range_succ, bernoulliLikelihood, Nat.choose]
  rw [heq] at hp
  exact ⟨l, u, hl, hp.1, hp.2, hu, heq⟩

-- 空样本在显著性水平的右端点仍保留整个参数空间。
example : clopperPearson 0 0 1 = Set.Icc (0 : ℝ) 1 :=
  clopperPearson_empty_sample le_rfl
