module

public import Probability.Limits.Fluctuations
public import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace Probability.RealValued

variable {Ω : Type*}

/-- 用总体标准差标准化均值误差。正态极限定理显式要求 v > 0。 -/
noncomputable def standardized (X : ℕ → Ω → ℝ) (m v : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  fluctuation X m n ω / Real.sqrt v

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → ℝ}

/-- 将 Mathlib 的和式中心极限定理转成样本均值形式。极限由高斯测度上的恒等映射表示，
不要求原样本空间上存在正态随机变量。方差为零时极限退化为零点的狄拉克测度。 -/
theorem fluctuation_clt (h₂ : MemLp (X 0) 2 μ) (hi : iIndepFun X μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    TendstoInDistribution (fluctuation X (∫ ω, X 0 ω ∂μ)) atTop id
      (fun _ => μ) (gaussianReal 0 (variance (X 0) μ).toNNReal) := by
  have eq : fluctuation X (∫ ω, X 0 ω ∂μ) = fun (n : ℕ) ω =>
      (Real.sqrt n)⁻¹ * ((∑ i ∈ range n, X i ω) - n * (∫ ω, X 0 ω ∂μ)) := by
    funext n ω
    exact fluctuation_eq_sum _ _ _ _
  rw [eq]
  exact tendstoInDistribution_inv_sqrt_mul_sum_sub HasLaw.id h₂ hi hd

/-- 标准化后，对每个固定频率 t，特征函数趋于 exp(−t²/2)。 -/
theorem standardized_charFun (h₂ : MemLp (X 0) 2 μ) (hv : 0 < variance (X 0) μ)
    (hi : iIndepFun X μ) (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) (t : ℝ) :
    Tendsto (fun n => charFun (μ.map (standardized X (∫ ω, X 0 ω ∂μ)
      (variance (X 0) μ) n)) t) atTop (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 2))) := by
  let m := ∫ ω, X 0 ω ∂μ
  let v := variance (X 0) μ
  let Z (i : ℕ) (ω : Ω) := (X i ω - m) / Real.sqrt v
  have hz : iIndepFun Z μ :=
    hi.comp (fun _ x => (x - m) / Real.sqrt v) (by fun_prop)
  have hdZ (i : ℕ) : IdentDistrib (Z i) (Z 0) μ μ :=
    (hd i).comp (u := fun x => (x - m) / Real.sqrt v) (by fun_prop)
  have hmean : (∫ ω, Z 0 ω ∂μ) = 0 := by
    unfold Z
    rw [integral_div, integral_sub (h₂.integrable (by norm_num)) (integrable_const m)]
    simp [m]
  have hsecond : (∫ ω, (Z 0 ^ 2) ω ∂μ) = 1 := by
    simp only [Pi.pow_apply, Z, div_pow]
    rw [integral_div, Real.sq_sqrt hv.le]
    change (∫ ω, (X 0 ω - (∫ x, X 0 x ∂μ)) ^ 2 ∂μ) / variance (X 0) μ = 1
    rw [← variance_eq_integral h₂.aemeasurable, div_self hv.ne']
  -- 先在每个样本上拆开求和，再由相互独立把和的特征函数化成 n 次幂。
  have heq (n : ℕ) : standardized X m v n =
      fun ω => (Real.sqrt n)⁻¹ * ∑ i ∈ range n, Z i ω := by
    funext ω
    simp only [standardized, fluctuation_eq_sum, Z, ← Finset.sum_div,
      Finset.sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_div_assoc]
  change Tendsto (fun n => charFun (μ.map (standardized X m v n)) t) atTop _
  simp_rw [heq, charFun_inv_sqrt_mul_sum hz hdZ]
  exact tendsto_charFun_inv_sqrt_mul_pow (hdZ 0).aemeasurable_fst hmean hsecond t

/-- 由特征函数收敛和 Lévy 连续性定理得到标准正态极限。 -/
theorem standardized_clt (h₂ : MemLp (X 0) 2 μ) (hv : 0 < variance (X 0) μ)
    (hi : iIndepFun X μ) (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    TendstoInDistribution (standardized X (∫ ω, X 0 ω ∂μ) (variance (X 0) μ))
      atTop id (fun _ => μ) (gaussianReal 0 1) where
  forall_aemeasurable n := by
    have hs := Finset.aemeasurable_fun_sum (range n) (fun i _ => (hd i).aemeasurable_fst)
    unfold standardized fluctuation
    simp only [average_apply]
    exact (((hs.div_const _).sub_const _).const_mul _).div_const _
  tendsto := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_
    simpa [charFun_gaussianReal, neg_div] using standardized_charFun h₂ hv hi hd t

/-- 对任意实数阈值 x，标准化误差不超过 x 的概率趋于标准正态分布函数值。
半直线的边界至多是单点，而标准正态在单点处没有质量。 -/
theorem standardized_cdf (h₂ : MemLp (X 0) 2 μ) (hv : 0 < variance (X 0) μ)
    (hi : iIndepFun X μ) (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) (x : ℝ) :
    Tendsto (fun n => μ {ω | standardized X (∫ y, X 0 y ∂μ)
      (variance (X 0) μ) n ω ≤ x}) atTop (𝓝 (gaussianReal 0 1 (Set.Iic x))) := by
  have h := standardized_clt h₂ hv hi hd
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have hb : ((gaussianReal 0 1).map id) (frontier (Set.Iic x)) = 0 := by
    rw [Measure.map_id]
    exact measure_mono_null (frontier_Iic_subset x) (measure_singleton x)
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    h.tendsto (E := Set.Iic x) hb
  simp only [Measure.map_id] at ht
  exact ht.congr' (Eventually.of_forall fun n =>
    Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) measurableSet_Iic)

end Probability.RealValued
