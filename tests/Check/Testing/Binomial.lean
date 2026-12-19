import Probability.Testing.Exact

open Probability.RealValued Probability.RealValued.Testing Probability.RealValued.Bernoulli

#print axioms Probability.RealValued.Testing.MonotoneRatio.expectation_mono
#print axioms Probability.RealValued.Testing.upperRule_valid
#print axioms Probability.RealValued.Testing.upperRule_mono
#print axioms Probability.RealValued.Testing.karlinRubin
#print axioms Probability.RealValued.Testing.exists_ump_upper
#print axioms Probability.RealValued.Bernoulli.count_monotoneRatio
#print axioms Probability.RealValued.Bernoulli.mean_count_mono
#print axioms Probability.RealValued.Bernoulli.exact_binomial_ump
#print axioms Probability.RealValued.Bernoulli.binomial_power

-- 样本量为零时只能按给定水平随机化。
example (p : ℝ) : mean p (fun x : Outcome 0 => upperRule 0 (1 / 3) (successes x)) = 1 / 3 := by
  rw [mean_of_count]
  norm_num [upperRule, bernoulliLikelihood]

-- 比较两个退化分布，交叉相乘的证明仍然有效。
example (n : ℕ) : mean 0 (fun x : Outcome n => (successes x : ℝ)) ≤
    mean 1 (fun x : Outcome n => (successes x : ℝ)) :=
  mean_count_mono (by simp) (by simp) zero_le_one (fun i => (i : ℝ)) (fun _ _ h => Nat.cast_le.mpr h)

-- 只在恰好四次成功时随机化，检验的实际水平从 1/32 调至 1/20。
private theorem five_tosses (γ : ℝ) :
    mean (1 / 2) (fun x : Outcome 5 => upperRule 4 γ (successes x)) =
    (1 + 5 * γ) / 32 := by
  rw [mean_of_count]
  norm_num [Finset.sum_range_succ, upperRule, bernoulliLikelihood, Nat.choose]
  ring

example : mean (1 / 2) (fun x : Outcome 5 => upperRule 4 (3 / 25) (successes x)) = 1 / 20 ∧
    mean (1 / 2) (fun x : Outcome 5 => upperRule 4 0 (successes x)) = 1 / 32 ∧
    mean (1 / 2) (fun x : Outcome 5 => upperRule 4 1 (successes x)) = 6 / 32 := by
  norm_num [five_tosses]

-- 验证具体规则的最优性，而不只核对显著性水平。
example (p : Set.Icc (0 : ℝ) 1) (hp : (p : ℝ) = 1 / 2) :
    IsUMP (experiment 5) (Set.Iic p) (Set.Ioi p) (1 / 20)
      (fun x => upperRule 4 (3 / 25) (successes x)) := by
  let z : Outcome 5 := ![true, true, true, true, false]
  have hz : successes z = 4 := by decide
  rw [← hz]
  apply karlinRubin (count_monotoneRatio 5) z
  · exact mass_pos (by rw [hp]; constructor <;> norm_num) z
  · constructor <;> norm_num
  · change mean (p : ℝ) (fun x : Outcome 5 => upperRule (successes z) (3 / 25) (successes x)) = _
    rw [hz, hp, five_tosses]
    norm_num
