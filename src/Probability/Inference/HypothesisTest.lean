module

public import Probability.Inference.MeanInterval

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Probability.RealValued

variable {Ω : Type*}

/-- 检验总体均值是否为 m₀。只在严格超过临界值时拒绝，不除以样本标准差。 -/
def rejectionRegion (X : ℕ → Ω → ℝ) (m₀ z : ℝ) (n : ℕ) : Set Ω :=
  {ω | z * empiricalStdDev X n ω < |fluctuation X m₀ n ω|}

/-- 检验与闭置信区间的逐样本对偶性：落在端点上时不拒绝。 -/
theorem reject_iff_not_mem_interval (X : ℕ → Ω → ℝ) (m₀ z : ℝ) {n : ℕ}
    (hn : 0 < n) (ω : Ω) :
    ω ∈ rejectionRegion X m₀ z n ↔ m₀ ∉ meanInterval X z n ω := by
  rw [mem_meanInterval_iff X m₀ z hn ω, not_le]
  rfl

/-- 样本标准差为正时，拒绝域就是通常的双侧学生化检验。 -/
theorem reject_iff_studentized (X : ℕ → Ω → ℝ) (m₀ z : ℝ) (n : ℕ) (ω : Ω)
    (hs : 0 < empiricalStdDev X n ω) :
    ω ∈ rejectionRegion X m₀ z n ↔ z < |studentized X m₀ n ω| := by
  rw [studentized, abs_div, abs_of_pos hs, lt_div_iff₀ hs]
  rfl

/-- 方差估计为零时，区间只含样本均值；此时不能用除零后的统计量判断。 -/
theorem reject_iff_of_stdDev_zero (X : ℕ → Ω → ℝ) (m₀ z : ℝ) {n : ℕ}
    (hn : 0 < n) (ω : Ω) (hs : empiricalStdDev X n ω = 0) :
    ω ∈ rejectionRegion X m₀ z n ↔ m₀ ≠ average X n ω := by
  rw [reject_iff_not_mem_interval X m₀ z hn ω]
  simp [meanInterval, hs]

variable [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- 同分布给出几乎处处可测性，足以对拒绝域取补事件。 -/
theorem rejectionRegion_nullMeasurable (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (m₀ z : ℝ) (n : ℕ) : NullMeasurableSet (rejectionRegion X m₀ z n) μ := by
  have hs := Finset.aemeasurable_fun_sum (Finset.range n) (fun i _ => (hd i).aemeasurable_fst)
  refine nullMeasurableSet_lt ((empiricalVariance_aemeasurable hd n).sqrt.const_mul z) ?_
  simp only [fluctuation, average_apply]
  refine continuous_abs.measurable.comp_aemeasurable ?_
  exact ((hs.div_const _).sub_const m₀).const_mul _

variable [IsProbabilityMeasure μ]

/-- 任意正样本量下，拒绝概率恰为一减去原假设值被区间覆盖的概率。 -/
theorem rejection_prob_eq (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (m₀ z : ℝ) {n : ℕ} (hn : 0 < n) :
    μ.real (rejectionRegion X m₀ z n) = 1 - μ.real {ω | m₀ ∈ meanInterval X z n ω} := by
  have he : {ω | m₀ ∈ meanInterval X z n ω} = (rejectionRegion X m₀ z n)ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, reject_iff_not_mem_interval X m₀ z hn, not_not]
  rw [he, probReal_compl_eq_one_sub₀ (rejectionRegion_nullMeasurable hd m₀ z n), sub_sub_cancel]

/-- 原假设成立时，第一类错误率趋于标准正态的双侧尾概率。
这不是对每个有限样本量的显著性保证。 -/
theorem typeI_error_limit (h₂ : MemLp (X 0) 2 μ) (hv : 0 < variance (X 0) μ)
    (hi : iIndepFun X μ) (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {m₀ : ℝ} (h₀ : (∫ ω, X 0 ω ∂μ) = m₀) (z : ℝ) :
    Tendsto (fun n => μ.real (rejectionRegion X m₀ z n)) atTop
      (𝓝 (1 - (gaussianReal 0 1).real (Set.Icc (-z) z))) := by
  subst m₀
  have h := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (meanInterval_coverage h₂ hv hi hd z)
  refine (tendsto_const_nhds.sub h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (rejection_prob_eq hd _ z hn).symm

end Probability.RealValued
