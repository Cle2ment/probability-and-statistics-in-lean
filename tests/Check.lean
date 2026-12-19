import Probability

open Probability

-- 逐项核对公开定理所依赖的公理。
#print axioms Distribution.mean_add
#print axioms Distribution.mean_const
#print axioms Distribution.mean_scale
#print axioms Distribution.mean_sub
#print axioms Distribution.mean_centered
#print axioms Distribution.covariance_add_right
#print axioms Distribution.variance_scale
#print axioms Distribution.variance_add
#print axioms Distribution.variance_add_of_uncorrelated
#print axioms Distribution.chebyshev
#print axioms Distribution.chebyshev_sharp
#print axioms Distribution.Independent.covariance_eq_zero
#print axioms Distribution.exists_uncorrelated_not_independent
#print axioms Distribution.exists_pairwise_independent_not_mutually_independent
#print axioms Distribution.mean_sampleSum
#print axioms Distribution.variance_sampleSum
#print axioms Distribution.mean_sampleMean
#print axioms Distribution.variance_sampleMean
#print axioms squaredDeviations_sampleMean
#print axioms Distribution.mean_squaredDeviations
#print axioms Distribution.mean_sampleVariance
#print axioms Distribution.sampleMean_tail_le
#print axioms Distribution.monteCarlo_guarantee

-- 公平硬币：X 取 0、1 各一半。令 Y = X，检验省略协方差项的后果。
private def coin : Distribution Bool where
  rows := [⟨false, 1/2, by decide +kernel⟩, ⟨true, 1/2, by decide +kernel⟩]
  normalized := by decide +kernel

private def X (b : Bool) : Rat := if b then 1 else 0

#eval s!"D(X+X) = {coin.variance (fun b => X b + X b)}，D(X)+D(X) = {coin.variance X + coin.variance X}"

example : coin.variance X = 1/4 := by decide +kernel

example : coin.variance (fun b => X b + X b) = 1 := by decide +kernel

example : coin.variance (fun b => X b + X b) ≠ coin.variance X + coin.variance X := by
  decide +kernel

-- ε = 1/2 时两种结果都恰好在边界上，因此切比雪夫界取等号。
example :
    (1/2 : Rat) ^ 2 * coin.prob (fun b =>
      coin.centered X b ≤ -(1/2) ∨ 1/2 ≤ coin.centered X b) = coin.variance X := by
  decide +kernel

-- 单次观测的离差恒为零；此时不能用 n − 1 作分母。
example : coin.mean (squaredDeviations [X] (sampleMean [X])) = 0 := by decide +kernel

-- 同一枚硬币的结果重复记录两次，均值的方差不会减半。
example : coin.variance (sampleMean [X, X]) = 1 / 4 := by decide +kernel

-- 最小可校正样本量 n = 2。两次抛掷只有在结果不同时才产生非零离差。
private def pair : Distribution (Bool × Bool) where
  rows := [⟨(false, false), 1/4, by decide +kernel⟩, ⟨(false, true), 1/4, by decide +kernel⟩,
    ⟨(true, false), 1/4, by decide +kernel⟩, ⟨(true, true), 1/4, by decide +kernel⟩]
  normalized := by decide +kernel

private def flips : List (Bool × Bool → Rat) := [fun ω => X ω.1, fun ω => X ω.2]

private def uncorrected (ω : Bool × Bool) : Rat :=
  squaredDeviations flips (sampleMean flips) ω / 2

#eval s!"两次独立抛掷：除以 n 的期望 = {pair.mean uncorrected}，除以 n−1 的期望 = {pair.mean (sampleVariance flips)}"

example : pair.mean uncorrected = 1/8 := by decide +kernel

example : pair.mean (sampleVariance flips) = 1/4 := by decide +kernel

-- 直接展开四种等概率结果，证明对任意变换 f、g 都能分解。
private theorem flips_independent : flips.Pairwise pair.Independent := by
  simp [flips, List.pairwise_cons]
  intro f g
  let avg (a b c d : Rat) := 1/4 * a + (1/4 * b + (1/4 * c + (1/4 * d + 0)))
  change avg (f 0 * g 0) (f 0 * g 1) (f 1 * g 0) (f 1 * g 1) =
    avg (f 0) (f 0) (f 1) (f 1) * avg (g 0) (g 1) (g 0) (g 1)
  unfold avg
  grind

-- n = 2 恰好满足 v / (δε²) = 2，且失败概率也恰好等于 δ。
example : pair.prob (fun ω =>
    sampleMean flips ω - 1/2 ≤ -(1/2) ∨ 1/2 ≤ sampleMean flips ω - 1/2) ≤ 1/2 := by
  have hμ : ∀ Y ∈ flips, pair.mean Y = 1/2 := by simp [flips]; decide +kernel
  have hv : ∀ Y ∈ flips, pair.variance Y = 1/4 := by simp [flips]; decide +kernel
  exact pair.monteCarlo_guarantee (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hμ hv flips_independent (by decide +kernel)

example : pair.prob (fun ω =>
    sampleMean flips ω - 1/2 ≤ -(1/2) ∨ 1/2 ≤ sampleMean flips ω - 1/2) = 1/2 := by
  decide +kernel

#print axioms RealValued.average_apply
#print axioms RealValued.integral_average
#print axioms RealValued.variance_average
#print axioms RealValued.variance_average_le
#print axioms RealValued.average_tail_le

section RealMoments

open Probability.RealValued MeasureTheory ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- 下标从 0 开始。空前缀约定为零，单项前缀就是第一个观测。
example (X : ℕ → Ω → ℝ) : average X 0 = 0 := by simp [RealValued.average]
example (X : ℕ → Ω → ℝ) : average X 1 = X 0 := by simp [RealValued.average]

-- 常量序列的方差上界 V = 0：任意正阈值的偏差事件概率都等于零。
example (c : ℝ) (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    μ {ω | ε ≤ |average (fun _ _ => c) n ω - c|} = 0 := by
  have hc : MemLp (fun _ : Ω => c) 2 μ := memLp_const c
  have h := average_tail_le (μ := μ) (X := fun _ _ => c) (m := c) (V := 0)
    hn hε (fun _ => hc) (fun _ => by simp)
    (fun _ _ _ => (indepFun_const_left c _).covariance_eq_zero hc hc)
    (fun _ => by simp [variance_eq_sub hc])
  simpa using h

end RealMoments

#print axioms RealValued.weakLaw_of_uncorrelated
#print axioms RealValued.weakLaw_of_independent
#print axioms RealValued.weakLaw_of_identDistrib

section WeakLaw

open Probability.RealValued MeasureTheory ProbabilityTheory Filter
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- 第一个观测可以是任意中心化的平方可积变量，其余观测恒为零。
-- 即使第一个观测与其余观测不同分布，方差上界仍足以推出依概率收敛。
example (Y : Ω → ℝ) (hY : MemLp Y 2 μ) (h0 : (∫ ω, Y ω ∂μ) = 0) :
    TendstoInMeasure μ (average (fun i => if i = 0 then Y else 0)) atTop (fun _ => 0) := by
  apply weakLaw_of_independent (V := variance Y μ)
  · intro i
    split
    · exact hY
    · exact MemLp.zero
  · intro i
    split
    · exact h0
    · simp
  · intro i j hij
    by_cases hi : i = 0
    · rw [ite_eq_right (show j ≠ 0 from fun hj => hij (hi.trans hj.symm))]
      exact indepFun_const_right _ 0
    · rw [ite_eq_right hi]
      exact indepFun_const_left 0 _
  · intro i
    split
    · exact le_rfl
    · rw [variance_zero]
      exact variance_nonneg Y μ

-- 常量也满足一阶矩版本。这里直接验证定理给出的极限就是 c。
example (c : ℝ) :
    TendstoInMeasure μ (average (fun _ _ => c)) atTop (fun _ => c) := by
  have h := weakLaw_of_identDistrib (μ := μ) (X := fun _ _ => c)
    (integrable_const c) (fun _ _ _ => indepFun_const_left c _)
    (fun _ => IdentDistrib.refl aemeasurable_const)
  simpa using h

end WeakLaw

#print axioms RealValued.fluctuation_eq_sum
#print axioms RealValued.variance_fluctuation

section Fluctuations

open Probability.RealValued

variable {Ω : Type*}

example (X : ℕ → Ω → ℝ) (m : ℝ) (ω : Ω) : fluctuation X m 0 ω = 0 := by
  simp [fluctuation]

example (X : ℕ → Ω → ℝ) (m : ℝ) (ω : Ω) : fluctuation X m 1 ω = X 0 ω - m := by
  simp [fluctuation, average]

end Fluctuations

#print axioms RealValued.fluctuation_clt
#print axioms RealValued.standardized_charFun
#print axioms RealValued.standardized_clt
#print axioms RealValued.standardized_cdf

section CentralLimit

open Probability.RealValued MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → ℝ}

-- 零方差不能标准化。未除以标准差的波动量仍有极限，且集中在零点。
example (h₂ : MemLp (X 0) 2 μ) (hv : variance (X 0) μ = 0)
    (hi : iIndepFun X μ) (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    TendstoInDistribution (fluctuation X (∫ ω, X 0 ω ∂μ)) atTop id
      (fun _ => μ) (Measure.dirac (0 : ℝ)) := by
  simpa [hv, gaussianReal_zero_var] using fluctuation_clt h₂ hi hd

-- 正面率为 1/2 的独立同分布指示变量。用 X² = X 推出方差为 1/4，
-- 再验证标准化分母是 1/2，而不是方差 1/4。
example (h₂ : MemLp (X 0) 2 μ) (hi : iIndepFun X μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (h01 : ∀ ω, X 0 ω = 0 ∨ X 0 ω = 1)
    (hm : (∫ ω, X 0 ω ∂μ) = 1 / 2) (x : ℝ) :
    Tendsto (fun n => μ {ω | 2 * fluctuation X (1 / 2) n ω ≤ x})
      atTop (𝓝 (gaussianReal 0 1 (Set.Iic x))) := by
  have hsq : (X 0) ^ 2 = X 0 := by
    funext ω
    rcases h01 ω with h | h <;> simp [h]
  have hv : variance (X 0) μ = 1 / 4 := by
    rw [variance_eq_sub h₂, hsq, hm]
    norm_num
  have hs : Real.sqrt (variance (X 0) μ) = 1 / 2 := by
    rw [hv, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h := standardized_cdf h₂ (by rw [hv]; norm_num) hi hd x
  simpa only [standardized, hm, hs, div_eq_mul_inv, one_mul, inv_inv, mul_comm] using h

end CentralLimit

#print axioms RealValued.inv_tendstoInMeasure
#print axioms RealValued.slutsky_div
#print axioms RealValued.normal_band_limit

section Slutsky

open Probability.RealValued MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- 分母在第一项为零，此后恒为二；只需极限不为零。
example (Y : Ω → ℝ) (hY : AEMeasurable Y μ) :
    TendstoInDistribution (fun (n : ℕ) ω => Y ω / (if n = 0 then 0 else 2))
      atTop (fun ω => Y ω / 2) (fun _ => μ) μ := by
  have hd : TendstoInMeasure μ (fun (n : ℕ) _ => if n = 0 then (0 : ℝ) else 2)
      atTop (fun _ => 2) := by
    apply tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
    refine Eventually.of_forall fun _ => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [hn.ne']
  exact slutsky_div (tendstoInDistribution_const hY) hd (by norm_num)
    (fun _ => aemeasurable_const)

-- 半宽趋于零时，即使统计量在有限样本下有原子，落入闭带的概率也趋于零。
example {X Y : ℕ → Ω → ℝ}
    (hX : TendstoInDistribution X atTop id (fun _ => μ) (gaussianReal 0 1))
    (hY : TendstoInMeasure μ Y atTop (fun _ => 0)) (hm : ∀ n, AEMeasurable (Y n) μ) :
    Tendsto (fun n => μ {ω | |X n ω| ≤ Y n ω}) atTop (𝓝 0) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  simpa using normal_band_limit hX hY hm

end Slutsky

#print axioms RealValued.empiricalVariance_eq_average_sq_sub
#print axioms RealValued.empiricalVariance_aemeasurable
#print axioms RealValued.average_tendsto_ae
#print axioms RealValued.empiricalVariance_tendsto_ae

section Consistency

open Probability.RealValued

variable {Ω : Type*}

-- 包括空前缀在内，平方离差表示保证方差估计非负。
example (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : 0 ≤ empiricalVariance X n ω := by
  rw [empiricalVariance_eq_average_sq_sub, average_apply]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

-- 两次观测分别为零和一，分母取 n 得 1/4，而非贝塞尔校正后的 1/2。
example (X : ℕ → Ω → ℝ) (ω : Ω) (h₀ : X 0 ω = 0) (h₁ : X 1 ω = 1) :
    empiricalVariance X 2 ω = 1 / 4 := by
  norm_num [empiricalVariance, average_apply, Finset.sum_range_succ, h₀, h₁]

end Consistency

#print axioms RealValued.mem_meanInterval_iff
#print axioms RealValued.stdDev_ratio_consistent
#print axioms RealValued.studentized_clt
#print axioms RealValued.meanInterval_coverage

section Inference

open Probability.RealValued MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {Ω : Type*}

-- 只有一个观测时区间退化成单点。商按约定为零，却不代表区间覆盖了 m。
example (X : ℕ → Ω → ℝ) (ω : Ω) (m z : ℝ) (hm : m ≠ X 0 ω) :
    studentized X m 1 ω = 0 ∧ m ∉ meanInterval X z 1 ω := by
  simp [studentized, meanInterval, empiricalStdDev, empiricalVariance, average_apply, hm]

-- 两次观测为 0 和 2，样本标准差为 1。临界值取 √2 时闭区间恰为 [0,2]。
example (X : ℕ → Ω → ℝ) (ω : Ω) (h₀ : X 0 ω = 0) (h₁ : X 1 ω = 2) :
    meanInterval X (Real.sqrt 2) 2 ω = Set.Icc 0 2 := by
  norm_num [meanInterval, empiricalStdDev, empiricalVariance, average_apply,
    Finset.sum_range_succ, h₀, h₁, div_self (show Real.sqrt 2 ≠ 0 by positivity)]

-- 伯努利总体：用观测频率 q 构造半宽 z√(q(1−q))/√n，不需要已知成功概率 p。
example [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (h₂ : MemLp (X 0) 2 μ) (hi : iIndepFun X μ) (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hm : (∫ ω, X 0 ω ∂μ) = p) (z : ℝ) :
    Tendsto (fun n => μ {ω | let q := average X n ω
                              let r := z * Real.sqrt (q * (1 - q)) / Real.sqrt n
                              p ∈ Set.Icc (q - r) (q + r)}) atTop
      (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  have hsq (i : ℕ) (ω : Ω) : X i ω ^ 2 = X i ω := by
    rcases h01 i ω with h | h <;> simp [h]
  have hv : 0 < variance (X 0) μ := by
    rw [variance_eq_sub h₂, show X 0 ^ 2 = X 0 from funext (hsq 0), hm]
    nlinarith [hp.1, hp.2]
  have he (n : ℕ) (ω : Ω) : empiricalVariance X n ω = average X n ω * (1 - average X n ω) := by
    simp only [empiricalVariance, hsq]
    ring
  simpa only [hm, meanInterval, empiricalStdDev, he] using meanInterval_coverage h₂ hv hi hd z

end Inference

#print axioms RealValued.reject_iff_not_mem_interval
#print axioms RealValued.reject_iff_studentized
#print axioms RealValued.reject_iff_of_stdDev_zero
#print axioms RealValued.rejectionRegion_nullMeasurable
#print axioms RealValued.rejection_prob_eq
#print axioms RealValued.typeI_error_limit

section HypothesisTest

open Probability.RealValued MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {Ω : Type*}

-- 临界值取等时不拒绝。区间的左右两个端点都属于不拒绝域。
example (X : ℕ → Ω → ℝ) (ω : Ω) (h₀ : X 0 ω = 0) (h₁ : X 1 ω = 2) :
    ω ∉ rejectionRegion X 0 (Real.sqrt 2) 2 ∧ ω ∉ rejectionRegion X 2 (Real.sqrt 2) 2 := by
  norm_num [rejectionRegion, fluctuation, empiricalStdDev, empiricalVariance, average_apply,
    Finset.sum_range_succ, h₀, h₁, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

-- 单次观测的样本方差为零，但若观测值与原假设不同，检验仍会拒绝。
example (X : ℕ → Ω → ℝ) (ω : Ω) (m₀ z : ℝ) (hne : m₀ ≠ X 0 ω) :
    studentized X m₀ 1 ω = 0 ∧ ω ∈ rejectionRegion X m₀ z 1 := by
  rw [reject_iff_not_mem_interval X m₀ z (by decide) ω]
  simp [studentized, meanInterval, empiricalStdDev, empiricalVariance, average_apply, hne]

-- z = 0 时，非退化正态在零点没有质量，因此原假设下的拒绝概率趋于一。
example [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (h₂ : MemLp (X 0) 2 μ) (hv : 0 < variance (X 0) μ)
    (hi : iIndepFun X μ) (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    Tendsto (fun n => μ.real (rejectionRegion X (∫ ω, X 0 ω ∂μ) 0 n)) atTop (𝓝 1) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  simpa [measureReal_def] using typeI_error_limit h₂ hv hi hd rfl 0

end HypothesisTest

#print axioms RealValued.exists_normal_critical
#print axioms RealValued.typeI_error_calibrated
#print axioms RealValued.eventually_reject_ae
#print axioms RealValued.power_tendsto_one
#print axioms RealValued.typeII_error_limit

section TestLimits

open Probability.RealValued MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- 先固定一个 5% 水平的临界值，再对不同的原假设值检验。无需把临界值近似为 1.96。
example {X : ℕ → Ω → ℝ} (h₂ : MemLp (X 0) 2 μ) (hv : 0 < variance (X 0) μ)
    (hi : iIndepFun X μ) (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∃ z : ℝ, 0 < z ∧ ∀ m₀ : ℝ, Tendsto (fun n => μ.real (rejectionRegion X m₀ z n))
      atTop (𝓝 (if (∫ ω, X 0 ω ∂μ) = m₀ then 1 / 20 else 1)) := by
  obtain ⟨z, hz, hc⟩ := exists_normal_critical (α := 1 / 20) (by norm_num) (by norm_num)
  refine ⟨z, hz, fun m₀ => ?_⟩
  split
  · exact typeI_error_calibrated h₂ hv hi hd ‹_› hc
  · exact power_tendsto_one h₂ (fun _ _ hij => hi.indepFun hij) hd ‹_› z

-- 固定备择也允许总体方差为零：观测恒为 c 时，错误的原假设最终不会被保留。
example (c m₀ z : ℝ) (hne : c ≠ m₀) :
    Tendsto (fun n => μ.real (rejectionRegion (fun _ _ => c) m₀ z n)ᶜ) atTop (𝓝 0) := by
  apply typeII_error_limit (memLp_const c) (fun _ _ _ => indepFun_const_left c _)
    (fun _ => IdentDistrib.refl aemeasurable_const)
  simpa using hne

end TestLimits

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
