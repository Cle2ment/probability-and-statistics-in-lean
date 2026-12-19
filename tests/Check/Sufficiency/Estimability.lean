import Probability.Sufficiency.NonEstimable

open Probability

#print axioms RealValued.Bernoulli.mean_is_polynomial
#print axioms RealValued.Bernoulli.mean_polynomialEstimate
#print axioms RealValued.Bernoulli.polynomial_umvu
#print axioms RealValued.Bernoulli.estimable_iff
#print axioms RealValued.Bernoulli.polynomial_estimable_iff
#print axioms RealValued.Bernoulli.power_estimable_iff
#print axioms RealValued.Bernoulli.sqrt_not_polynomial
#print axioms RealValued.Bernoulli.log_not_polynomial
#print axioms RealValued.Bernoulli.exp_not_polynomial
#print axioms RealValued.Bernoulli.sqrt_not_estimable
#print axioms RealValued.Bernoulli.log_not_estimable
#print axioms RealValued.Bernoulli.exp_not_estimable

open Probability.RealValued.Bernoulli

-- 样本量恰为幂次时可估，少一次则不可能。
example (n : ℕ) : Estimable n (fun p => p ^ n) ∧ ¬ Estimable n (fun p => p ^ (n + 1)) := by
  rw [power_estimable_iff, power_estimable_iff]
  omega

-- 空样本可以估计常数，但无法无偏估计未知成功概率。
example (c : ℝ) : Estimable 0 (fun _ => c) ∧ ¬ Estimable 0 id := by
  refine ⟨⟨fun _ => c, fun p _ => mean_const _ p c⟩, ?_⟩
  intro h
  have h₁ : Estimable 0 (fun p => p ^ 1) := by
    simp only [pow_one]
    exact h
  exact Nat.not_succ_le_zero 0 ((power_estimable_iff 0 1).mp h₁)

-- 二次以内的项无法抵消三次项：两次观测不够。
example : ¬ Estimable 2 (fun p => p ^ 3 + 2 * p) := by
  intro h
  obtain ⟨T, hT⟩ := h
  have h₃ : Estimable 2 (fun p => p ^ 3) := by
    refine ⟨fun x => T x - 2 * frequency x, fun p hp => ?_⟩
    rw [mean_sub, mean_scale, hT p hp, frequency_unbiased (by decide) p hp]
    ring
  exact (by decide : ¬ 3 ≤ 2) ((power_estimable_iff 2 3).mp h₃)

-- 三个反例在任意固定样本量下都不可估。
example (n : ℕ) : ¬ Estimable n Real.sqrt ∧ ¬ Estimable n Real.log ∧ ¬ Estimable n Real.exp :=
  ⟨sqrt_not_estimable n, log_not_estimable n, exp_not_estimable n⟩
