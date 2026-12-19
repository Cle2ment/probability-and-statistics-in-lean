import Probability.Decision

open Probability

#print axioms RealValued.Bernoulli.betaDensity_nonneg
#print axioms RealValued.Bernoulli.betaDensity_integral
#print axioms RealValued.Bernoulli.integrable_mul_betaDensity
#print axioms RealValued.Bernoulli.beta_update
#print axioms RealValued.Bernoulli.beta_first_moment
#print axioms RealValued.Bernoulli.priorWeight_pos
#print axioms RealValued.Bernoulli.posterior_mass
#print axioms RealValued.Bernoulli.posterior_first_moment

section BetaPrior

open Probability.RealValued.Bernoulli

-- 均匀先验下，两次都成功的后验均值为 3/4，区别于极大似然估计 1。
example : posteriorMean 1 (fun _ : Fin 2 => true) = 3 / 4 := by
  norm_num [posteriorMean, successes]

-- 样本为空时，后验均值仍然是对称先验的均值。
example (x : Outcome 0) {a : ℝ} (ha : 0 < a) : posteriorMean a x = 1 / 2 := by
  simp only [posteriorMean, successes, Finset.univ_eq_empty, Finset.filter_empty,
    Finset.card_empty, Nat.cast_zero, zero_add]
  field_simp

end BetaPrior

#print axioms RealValued.Bernoulli.risk_continuous
#print axioms RealValued.Bernoulli.frequency_risk
#print axioms RealValued.Bernoulli.shrink_risk

section BernoulliRisk

open Probability.RealValued.Bernoulli

-- 一次试验：0 和 1 分别收缩到 1/4 和 3/4。
example : shrink (fun _ : Fin 1 => false) = 1 / 4 ∧ shrink (fun _ : Fin 1 => true) = 3 / 4 := by
  norm_num [shrink, successes]

-- 收缩降低了中心风险，却要付出端点风险。这里比较的是均方误差，不是方差。
example :
    risk 0 (frequency : Outcome 1 → ℝ) = 0 ∧ risk 0 (shrink : Outcome 1 → ℝ) = 1 / 16 ∧
    risk (1 / 2) (frequency : Outcome 1 → ℝ) = 1 / 4 ∧
    risk (1 / 2) (shrink : Outcome 1 → ℝ) = 1 / 16 ∧ risk 1 (shrink : Outcome 1 → ℝ) = 1 / 16 := by
  have h (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
      risk p (shrink : Outcome 1 → ℝ) = 1 / 16 := by
    rw [shrink_risk (by decide) hp]
    norm_num [minimaxValue]
  have hm : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  rw [frequency_risk (by decide) (Set.left_mem_Icc.mpr zero_le_one),
    frequency_risk (by decide) hm, h 0 (Set.left_mem_Icc.mpr zero_le_one),
    h _ hm, h 1 (Set.right_mem_Icc.mpr zero_le_one)]
  norm_num

end BernoulliRisk

#print axioms RealValued.Bernoulli.bayesRisk_gap
#print axioms RealValued.Bernoulli.bayesRisk_min
#print axioms RealValued.Bernoulli.bayesRisk_eq_iff

section BayesRisk

open Probability.RealValued.Bernoulli

-- 均匀先验、一次试验：成功时后验均值为 2/3，所以直接使用频率会严格增加平均风险。
example : bayesRisk 1 (posteriorMean 1 : Outcome 1 → ℝ) <
    bayesRisk 1 (frequency : Outcome 1 → ℝ) := by
  refine lt_of_le_of_ne (bayesRisk_min one_pos _) fun h => ?_
  have he := (bayesRisk_eq_iff one_pos _).mp h.symm
  have hx := congrFun he (fun _ : Fin 1 => true)
  norm_num [posteriorMean, frequency, successes] at hx

end BayesRisk

#print axioms RealValued.Bernoulli.worstRisk_attained
#print axioms RealValued.Bernoulli.risk_le_worstRisk
#print axioms RealValued.Bernoulli.bayesRisk_le_worstRisk
#print axioms RealValued.Bernoulli.posteriorMean_eq_shrink
#print axioms RealValued.Bernoulli.shrink_bayesRisk
#print axioms RealValued.Bernoulli.minimax_lower_bound
#print axioms RealValued.Bernoulli.shrink_worstRisk
#print axioms RealValued.Bernoulli.minimax_iff
#print axioms RealValued.Bernoulli.minimax_eq
#print axioms RealValued.Bernoulli.frequency_worstRisk
#print axioms RealValued.Bernoulli.shrink_strictly_better_worstRisk

section Minimax

open Probability.RealValued.Bernoulli

-- 100 次试验：频率的最坏风险为 1/400，收缩估计将其降至 1/484。
example : worstRisk (frequency : Outcome 100 → ℝ) = 1 / 400 ∧
    worstRisk (shrink : Outcome 100 → ℝ) = 1 / 484 := by
  have hs : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [frequency_worstRisk (by decide), shrink_worstRisk (by decide)]
  norm_num [minimaxValue, hs]

-- n = 4 恰好对应均匀先验。这里允许全部实值估计量，不要求无偏。
example (T : Outcome 4 → ℝ) :
    1 / 36 ≤ worstRisk T ∧ (worstRisk T = 1 / 36 ↔ T = posteriorMean 1) := by
  have hs : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hv : minimaxValue 4 = 1 / 36 := by norm_num [minimaxValue, hs]
  have hu : (posteriorMean 1 : Outcome 4 → ℝ) = shrink := by
    simpa only [Nat.cast_ofNat, hs, div_self (by norm_num : (2 : ℝ) ≠ 0)] using
      posteriorMean_eq_shrink 4
  rw [← hv, hu]
  exact ⟨minimax_lower_bound (by decide) T, minimax_iff (by decide) T⟩

-- 最优性要求样本非空。空样本时公式因除零取值为 0，风险并不恒定。
example : risk 1 (shrink : Outcome 0 → ℝ) = 1 := by
  unfold risk
  have he : (fun x : Outcome 0 => (shrink x - 1) ^ 2) = fun _ => (1 : ℝ) := by
    funext x
    simp [shrink]
  rw [he, mean_const]

end Minimax
