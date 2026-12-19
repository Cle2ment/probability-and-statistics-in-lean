import Probability.Limits

open Probability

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
