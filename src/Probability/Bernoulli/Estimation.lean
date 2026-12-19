module

public import Probability.Inference.Consistency
public import Probability.Limits.CentralLimit
import Mathlib.MeasureTheory.Integral.Bochner.Set

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace Probability.RealValued

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {X : ℕ → Ω → ℝ} {p : ℝ}
variable (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
variable (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)

include h01 hd

/-- 取值为 0 或 1 的随机变量有界，因而在有限测度下平方可积。 -/
theorem bernoulli_memLp [IsFiniteMeasure μ] (i : ℕ) : MemLp (X i) 2 μ := by
  refine MemLp.of_bound (hd i).aemeasurable_fst.aestronglyMeasurable 1
    (Eventually.of_forall fun ω => ?_)
  rcases h01 i ω with h | h <;> simp [h]

variable (hp : μ.real {ω | X 0 ω = 1} = p)

include hp

/-- 0/1 随机变量是成功事件的指示函数，期望等于成功概率。 -/
theorem bernoulli_integral (i : ℕ) : (∫ ω, X i ω ∂μ) = p := by
  calc
    (∫ ω, X i ω ∂μ) = ∫ ω, X 0 ω ∂μ := (hd i).integral_eq
    _ = p := by
      have hset : NullMeasurableSet {ω | X 0 ω = 1} μ :=
        (hd 0).aemeasurable_fst.nullMeasurableSet_preimage (measurableSet_singleton 1)
      have hind : X 0 = {ω | X 0 ω = 1}.indicator (fun _ => (1 : ℝ)) := by
        funext ω
        rcases h01 0 ω with h | h <;> simp [Set.indicator, h]
      conv_lhs =>
        arg 2
        rw [hind]
      rw [integral_indicator₀ hset, setIntegral_const, smul_eq_mul, mul_one, hp]

variable [IsProbabilityMeasure μ]

/-- 对 0/1 变量，平方等于自身，故方差为 p(1 − p)。 -/
theorem bernoulli_variance (i : ℕ) : variance (X i) μ = p * (1 - p) := by
  have hsq : X i ^ 2 = X i := by
    funext ω
    rcases h01 i ω with h | h <;> simp [Pi.pow_apply, h]
  rw [variance_eq_sub (bernoulli_memLp h01 hd i), hsq, bernoulli_integral h01 hd hp i]
  ring

/-- 样本频率是成功概率的无偏估计，不需要独立性。 -/
theorem bernoulli_average_unbiased {n : ℕ} (hn : 0 < n) :
    (∫ ω, average X n ω ∂μ) = p :=
  integral_average hn (fun i => (bernoulli_memLp h01 hd i).integrable (by norm_num))
    (bernoulli_integral h01 hd hp)

/-- 两两独立使交叉协方差为零，从而样本频率的方差为 p(1 − p)/n。 -/
theorem bernoulli_variance_average (hi : Pairwise fun i j => IndepFun (X i) (X j) μ)
    {n : ℕ} (hn : 0 < n) :
    variance (average X n) μ = p * (1 - p) / (n : ℝ) := by
  have h₂ := bernoulli_memLp h01 hd
  rw [variance_average h₂ (fun ⦃i j⦄ hij => (hi hij).covariance_eq_zero (h₂ i) (h₂ j))]
  simp only [bernoulli_variance h01 hd hp, sum_const, card_range, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- 两两独立同分布时，样本频率几乎处处收敛到成功概率。 -/
theorem bernoulli_average_tendsto_ae (hi : Pairwise fun i j => IndepFun (X i) (X j) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => average X n ω) atTop (𝓝 p) := by
  simpa only [bernoulli_integral h01 hd hp 0] using
    average_tendsto_ae ((bernoulli_memLp h01 hd 0).integrable (by norm_num)) hi hd

/-- 相互独立同分布时，乘以 √n 的频率误差依分布趋于方差 p(1 − p) 的中心正态。 -/
theorem bernoulli_fluctuation_clt (hi : iIndepFun X μ) :
    TendstoInDistribution (fluctuation X p) atTop id (fun _ => μ)
      (gaussianReal 0 (p * (1 - p)).toNNReal) := by
  simpa only [bernoulli_integral h01 hd hp 0, bernoulli_variance h01 hd hp 0] using
    fluctuation_clt (bernoulli_memLp h01 hd 0) hi hd

/-- 相互独立同分布且 0 < p < 1 时，标准化频率误差依分布趋于标准正态。 -/
theorem bernoulli_standardized_clt (hi : iIndepFun X μ) (hp₀ : 0 < p) (hp₁ : p < 1) :
    TendstoInDistribution (standardized X p (p * (1 - p))) atTop id (fun _ => μ)
      (gaussianReal 0 1) := by
  have hv : 0 < variance (X 0) μ := by
    rw [bernoulli_variance h01 hd hp]
    exact mul_pos hp₀ (sub_pos.mpr hp₁)
  simpa only [bernoulli_integral h01 hd hp 0, bernoulli_variance h01 hd hp 0] using
    standardized_clt (bernoulli_memLp h01 hd 0) hv hi hd

end Probability.RealValued
