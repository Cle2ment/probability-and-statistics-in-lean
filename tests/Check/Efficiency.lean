import Probability.Efficiency

open Probability

#print axioms RealValued.Bernoulli.logLikelihood_hasDerivAt
#print axioms RealValued.Bernoulli.likelihood_hasDerivAt
#print axioms RealValued.Bernoulli.mean_hasDerivAt
#print axioms RealValued.Bernoulli.mean_score
#print axioms RealValued.Bernoulli.frequency_sub_eq
#print axioms RealValued.Bernoulli.frequency_unbiased
#print axioms RealValued.Bernoulli.Unbiased.centered_score
#print axioms RealValued.Bernoulli.information_eq

section FisherInformation

open Probability.RealValued.Bernoulli

-- 空样本没有信息，且不存在对整个开区间无偏的估计量。
example (p : ℝ) : information 0 p = 0 := by
  simp [information, mean, sampleScore, score, successes]

example (T : Outcome 0 → ℝ) : ¬Unbiased T := by
  intro hu
  have h := hu.centered_score (p := 1 / 2) (by constructor <;> norm_num)
  simp [mean, sampleScore, score, successes] at h

-- 在 p = 1/2 时，一次试验的信息量是 4，100 次独立试验是 400。
example : information 100 (1 / 2) = 400 := by
  rw [information_eq (by decide) (by constructor <;> norm_num)]
  norm_num

end FisherInformation

#print axioms RealValued.Bernoulli.Unbiased.cross_frequency
#print axioms RealValued.Bernoulli.frequency_variance
#print axioms RealValued.Bernoulli.Unbiased.variance_gap
#print axioms RealValued.Bernoulli.Unbiased.cramerRao
#print axioms RealValued.Bernoulli.Unbiased.efficient_iff

section CramerRao

open Probability.RealValued.Bernoulli

-- 100 次公平抛掷：任意无偏估计量的方差至少为 1/400，成功频率恰好取等。
example (T : Outcome 100 → ℝ) (hu : Unbiased T) :
    1 / 400 ≤ estimatorVariance (1 / 2) T ∧
      estimatorVariance (1 / 2) (frequency : Outcome 100 → ℝ) = 1 / 400 := by
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have h := hu.cramerRao (by decide) hp
  rw [information_eq (by decide) hp] at h
  rw [frequency_variance (by decide) hp]
  norm_num at h ⊢
  exact h

-- 两次试验只看第一次：保留顺序的估计量仍无偏，却浪费了一半信息。
example :
    let T : Outcome 2 → ℝ := fun x => if x 0 then 1 else 0
    Unbiased T ∧ estimatorVariance (1 / 2) T = 1 / 4 ∧
      estimatorVariance (1 / 2) (frequency : Outcome 2 → ℝ) = 1 / 8 := by
  intro T
  have hu : Unbiased T := by
    intro p _
    rw [mean, ← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
    simp [T, mass_eq_product, Fin.prod_univ_two]
    ring
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨hu, ?_, ?_⟩
  · rw [estimatorVariance, hu _ hp, mean, ← (finTwoArrowEquiv Bool).symm.sum_comp,
      Fintype.sum_prod_type]
    norm_num [T, mass_eq_product, Fin.prod_univ_two]
  · rw [frequency_variance (by decide) hp]
    norm_num

-- 常量 1/2 在 p = 1/2 处期望正确而方差为零；它不满足全参数无偏。
example (n : ℕ) :
    let T : Outcome n → ℝ := fun _ => 1 / 2
    mean (1 / 2) T = 1 / 2 ∧ estimatorVariance (1 / 2) T = 0 ∧ ¬Unbiased T := by
  intro T
  refine ⟨mean_const _ _ _, ?_, ?_⟩
  · simp [T, estimatorVariance, mean_const]
  · intro hu
    have h := hu (1 / 3) (by constructor <;> norm_num)
    norm_num [T, mean_const] at h

-- 只要有一份样本上的输出不同，每个内部参数处的方差都严格大于下界。
example {n : ℕ} (hn : 0 < n) (T : Outcome n → ℝ) (hu : Unbiased T)
    (x : Outcome n) (hx : T x ≠ frequency x) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (information n p)⁻¹ < estimatorVariance p T := by
  refine lt_of_le_of_ne (hu.cramerRao hn hp) fun he => ?_
  exact hx (congrFun ((hu.efficient_iff hn hp).mp he.symm) x)

end CramerRao
