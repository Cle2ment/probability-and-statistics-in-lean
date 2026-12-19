import Probability.Sufficiency.Examples

open Probability

#print axioms RealValued.Bernoulli.count_complete
#print axioms RealValued.Bernoulli.symmetrize_eq_of_mean_eq
#print axioms RealValued.Bernoulli.UnbiasedFor.same_symmetrization
#print axioms RealValued.Bernoulli.lehmannScheffe
#print axioms RealValued.Bernoulli.variance_eq_symmetrize_iff
#print axioms RealValued.Bernoulli.IsUMVU.eq_symmetrize
#print axioms RealValued.Bernoulli.IsUMVU.unique
#print axioms RealValued.Bernoulli.umvu_of_count
#print axioms RealValued.Bernoulli.UnbiasedFor.existsUnique_umvu
#print axioms RealValued.Bernoulli.mean_powerEstimate
#print axioms RealValued.Bernoulli.power_umvu
#print axioms RealValued.Bernoulli.frequency_umvu
#print axioms RealValued.Bernoulli.powerEstimate_two
#print axioms RealValued.Bernoulli.varianceEstimate_eq
#print axioms RealValued.Bernoulli.variance_umvu

open Probability.RealValued.Bernoulli

-- 完备性仅确定 0 到 n 上的取值：n 以外的函数值不会被观察到。
example (n : ℕ) (g : ℕ → ℝ)
    (h : ∀ p ∈ Set.Ioo (0 : ℝ) 1, mean p (fun x : Outcome n => g (successes x)) = 0) :
    g 0 = 0 ∧ g n = 0 := ⟨count_complete g h 0 (Nat.zero_le _), count_complete g h n le_rfl⟩

-- 两次试验，只有全成功时二次幂估计才取 1。恰一次成功时方差估计为 1/2。
example : powerEstimate 2 ![true, true] = 1 ∧ powerEstimate 2 ![true, false] = 0 ∧
    varianceEstimate ![true, false] = 1 / 2 := by
  have ht : successes ![true, true] = 2 := by decide
  have hm : successes ![true, false] = 1 := by decide
  norm_num [powerEstimate_two, varianceEstimate, ht, hm]

-- 以频率为基准核对旧接口与一般目标函数接口的兼容性。
example {n : ℕ} (hn : 0 < n) (T : Outcome n → ℝ) (hu : Unbiased T) :
    symmetrize T = frequency :=
  (lehmannScheffe ((unbiasedFor_id T).mpr hu)).unique (frequency_umvu hn)

example {n : ℕ} (hn : 2 ≤ n) :
    ∃! T : Outcome n → ℝ, IsUMVU (fun p => p * (1 - p)) T :=
  (variance_umvu hn).1.existsUnique_umvu
