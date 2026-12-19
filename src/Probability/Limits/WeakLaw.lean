module

public import Probability.Limits.RealMoments
import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.StrongLaw

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Probability.RealValued

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → ℝ} {m V : ℝ}

/-- 切比雪夫型弱大数定律。共同均值、两两不相关与一致有界的方差足够。
对每个固定 ε > 0，用有限样本尾界把偏差事件的概率夹到零。 -/
theorem weakLaw_of_uncorrelated (h₂ : ∀ i, MemLp (X i) 2 μ)
    (hm : ∀ i, (∫ ω, X i ω ∂μ) = m)
    (hc : Pairwise fun i j => covariance (X i) (X j) μ = 0)
    (hv : ∀ i, variance (X i) μ ≤ V) :
    TendstoInMeasure μ (average X) atTop (fun _ => m) := by
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  have bound : Tendsto (fun n : ℕ => ENNReal.ofReal (V / n / ε ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_div, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((tendsto_const_div_atTop_nhds_zero_nat V).div_const (ε ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bound
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simpa only [Real.dist_eq] using average_tail_le hn hε h₂ hm hc hv

/-- 两两独立的常用版本：独立性只用于消去不同下标之间的协方差。 -/
theorem weakLaw_of_independent (h₂ : ∀ i, MemLp (X i) 2 μ)
    (hm : ∀ i, (∫ ω, X i ω ∂μ) = m)
    (hi : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hv : ∀ i, variance (X i) μ ≤ V) :
    TendstoInMeasure μ (average X) atTop (fun _ => m) :=
  weakLaw_of_uncorrelated h₂ hm (fun ⦃i j⦄ hij => (hi hij).covariance_eq_zero (h₂ i) (h₂ j)) hv

/-- 若再有同分布，只要求一阶可积即可。这条推论直接使用 Mathlib 的强大数定律，
再由几乎处处收敛推出依概率收敛，不给出上述有限样本速率。 -/
theorem weakLaw_of_identDistrib (h₁ : Integrable (X 0) μ)
    (hi : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    TendstoInMeasure μ (average X) atTop (fun _ => ∫ ω, X 0 ω ∂μ) := by
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    have hs := integrable_finsetSum' (Finset.range n)
      (fun i _ => (hd i).integrable_iff.mpr h₁)
    exact hs.aestronglyMeasurable.const_smul (n : ℝ)⁻¹
  · simpa only [average_apply] using strong_law_ae_real X h₁ hi hd

end Probability.RealValued
