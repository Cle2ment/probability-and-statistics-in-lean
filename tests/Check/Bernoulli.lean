import Probability.Bernoulli

open Probability

#print axioms RealValued.bernoulliLikelihood_lt
#print axioms RealValued.average_eq_success_frequency
#print axioms RealValued.bernoulli_mle_iff
#print axioms RealValued.bernoulli_sample_probability

section BernoulliLikelihood

open Probability.RealValued

-- 空样本的似然恒为 1，不能删去唯一性定理中的 n > 0。
example (p : ℝ) : bernoulliLikelihood 0 0 p = 1 := by simp [bernoulliLikelihood]

-- 全失败或全成功时，最优值在参数区间的端点，且优于任何其他可行参数。
example (p : ℝ) (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    bernoulliLikelihood 4 0 p < bernoulliLikelihood 4 0 0 := by
  convert bernoulliLikelihood_lt (n := 4) (k := 0) (p := p) (by decide) (by decide)
    ⟨hp.1.le, hp.2⟩ (by simpa using hp.1.ne') using 1
  norm_num

example (p : ℝ) (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    bernoulliLikelihood 4 4 p < bernoulliLikelihood 4 4 1 := by
  convert bernoulliLikelihood_lt (n := 4) (k := 4) (p := p) (by decide) (by decide)
    ⟨hp.1, hp.2.le⟩ (by norm_num; exact hp.2.ne) using 1
  norm_num

-- 对有序样本 (1,0,1)，验证任意候选参数是极大点当且仅当它等于 2/3。
example {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) (h₀ : X 0 ω = 1)
    (h₁ : X 1 ω = 0) (h₂ : X 2 ω = 1) (p : ℝ) :
    (p ∈ Set.Icc (0 : ℝ) 1 ∧
      IsMaxOn (bernoulliLikelihood 3 (successCount (fun i => X i ω) 3)) (Set.Icc 0 1) p) ↔
      p = 2 / 3 := by
  have h01 : ∀ i < 3, X i ω = 0 ∨ X i ω = 1 := by
    intro i hi
    interval_cases i <;> simp [h₀, h₁, h₂]
  rw [bernoulli_mle_iff X (by decide) ω h01 p]
  norm_num [average_apply, Finset.sum_range_succ, h₀, h₁, h₂]

-- 公平硬币的指定序列 (1,0,1) 概率为 1/8，不是「任意两次正面」的 3/8。
open MeasureTheory ProbabilityTheory in
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hi : iIndepFun X μ) (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hp : μ.real {ω | X 0 ω = 1} = 1 / 2) :
    μ.real {ω | ∀ i < 3, X i ω = if i = 1 then 0 else 1} = 1 / 8 := by
  let x (i : ℕ) : ℝ := if i = 1 then 0 else 1
  have hx : ∀ i < 3, x i = 0 ∨ x i = 1 := by
    intro i _
    unfold x
    split <;> simp
  rw [bernoulli_sample_probability h01 hi hd hp x hx]
  have hk : successCount x 3 = 2 := by
    simp [successCount, x]
    decide +kernel
  rw [hk]
  norm_num [bernoulliLikelihood]

end BernoulliLikelihood

#print axioms RealValued.bernoulli_memLp
#print axioms RealValued.bernoulli_integral
#print axioms RealValued.bernoulli_variance
#print axioms RealValued.bernoulli_average_unbiased
#print axioms RealValued.bernoulli_variance_average
#print axioms RealValued.bernoulli_average_tendsto_ae
#print axioms RealValued.bernoulli_fluctuation_clt
#print axioms RealValued.bernoulli_standardized_clt

section Bernoulli

open Probability.RealValued MeasureTheory ProbabilityTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → ℝ} (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
variable (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)

include h01 hd

-- X 表示候选模型，Y 表示已观测的数据。解一阶矩方程等价于最大化似然。
example {p : ℝ} (hp : μ.real {ω | X 0 ω = 1} = p)
    {Δ : Type*} (Y : ℕ → Δ → ℝ) (y : Δ) {n : ℕ} (hn : 0 < n)
    (hy : ∀ i < n, Y i y = 0 ∨ Y i y = 1) :
    ((∫ ω, X 0 ω ∂μ) = average Y n y) ↔
      (p ∈ Set.Icc (0 : ℝ) 1 ∧
        IsMaxOn (bernoulliLikelihood n (successCount (fun i => Y i y) n)) (Set.Icc 0 1) p) := by
  rw [bernoulli_integral h01 hd hp 0, bernoulli_mle_iff Y hn y hy p]

-- 公平硬币的频率估计：无偏，且 100 次两两独立观测的方差为 1/400。
example (hp : μ.real {ω | X 0 ω = 1} = 1 / 2)
    (hi : Pairwise fun i j => IndepFun (X i) (X j) μ) :
    (∫ ω, average X 100 ω ∂μ) = 1 / 2 ∧ variance (average X 100) μ = 1 / 400 := by
  refine ⟨bernoulli_average_unbiased h01 hd hp (by decide), ?_⟩
  rw [bernoulli_variance_average h01 hd hp hi (by decide)]
  norm_num

-- p = 1 时不能除以标准差；未标准化的波动量仍依分布趋于零点质量。
example (hp : μ.real {ω | X 0 ω = 1} = 1) (hi : iIndepFun X μ) :
    TendstoInDistribution (fluctuation X 1) atTop id (fun _ => μ) (Measure.dirac (0 : ℝ)) := by
  simpa [gaussianReal_zero_var] using bernoulli_fluctuation_clt h01 hd hp hi

end Bernoulli

#print axioms RealValued.Bernoulli.successes_le
#print axioms RealValued.Bernoulli.mass_eq_product
#print axioms RealValued.Bernoulli.mass_sum
#print axioms RealValued.Bernoulli.mass_pos
#print axioms RealValued.Bernoulli.mass_lt_at_frequency
#print axioms RealValued.Bernoulli.mean_const
#print axioms RealValued.Bernoulli.mean_sub
#print axioms RealValued.Bernoulli.mean_scale

section BernoulliExperiment

open Probability.RealValued.Bernoulli

-- 空样本只有一种可能，概率为 1，但不能由它构造对所有 p 都无偏的估计量。
example (p : ℝ) (x : Outcome 0) : mass p x = 1 := by
  simp [mass_eq_product]

-- 内部参数条件不能去掉：若 p = 0，任何包含成功的样本均不可能出现。
example {n : ℕ} (x : Outcome n) (h : 0 < successes x) : mass 0 x = 0 := by
  simp [mass, RealValued.bernoulliLikelihood, zero_pow h.ne']

end BernoulliExperiment

#print axioms RealValued.Bernoulli.mem_countClass
#print axioms RealValued.Bernoulli.card_countClass
#print axioms RealValued.Bernoulli.sum_by_successes
#print axioms RealValued.Bernoulli.binomial_mass
#print axioms RealValued.Bernoulli.binomial_sum
#print axioms RealValued.Bernoulli.mean_of_count
#print axioms RealValued.Bernoulli.binomial_factorial_moment

section Binomial

open Probability.RealValued.Bernoulli

-- 三次公平试验，恰好成功两次有三种排列，概率为 3/8。
example : (∑ x ∈ countClass 3 2, mass (1 / 2) x) = 3 / 8 := by
  rw [binomial_mass]
  norm_num [RealValued.bernoulliLikelihood, Nat.choose]

example (n k : ℕ) (h : n < k) : countClass n k = ∅ := by
  rw [← Finset.card_eq_zero, card_countClass, Nat.choose_eq_zero_of_lt h]

-- 零阶矩在空样本下也等于一。
example (p : ℝ) : (∑ k ∈ Finset.range 1, ((0 : ℕ).choose k : ℝ) *
    RealValued.bernoulliLikelihood 0 k p) = 1 := binomial_sum 0 p

end Binomial
