import Probability.Inference

open Probability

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
