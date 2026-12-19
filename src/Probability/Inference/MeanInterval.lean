module

public import Probability.Inference.Consistency
public import Probability.Limits.Slutsky
public import Probability.Limits.CentralLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Probability.RealValued

variable {Ω : Type*}

/-- 分母为 n 的经验方差的平方根。 -/
noncomputable def empiricalStdDev (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (empiricalVariance X n ω)

/-- 用样本标准差代替未知总体标准差。Lean 在分母为零时把商定义为零。 -/
noncomputable def studentized (X : ℕ → Ω → ℝ) (m : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  fluctuation X m n ω / empiricalStdDev X n ω

/-- 以样本均值为中心的双侧区间，z 是标准正态临界值。 -/
noncomputable def meanInterval (X : ℕ → Ω → ℝ) (z : ℝ) (n : ℕ) (ω : Ω) : Set ℝ :=
  let r := z * empiricalStdDev X n ω / Real.sqrt n
  Set.Icc (average X n ω - r) (average X n ω + r)

/-- 区间覆盖事件只乘以 √n，不除以样本标准差。因此零宽区间也适用。 -/
theorem mem_meanInterval_iff (X : ℕ → Ω → ℝ) (m z : ℝ) {n : ℕ} (hn : 0 < n) (ω : Ω) :
    m ∈ meanInterval X z n ω ↔ |fluctuation X m n ω| ≤ z * empiricalStdDev X n ω := by
  have hs : 0 < Real.sqrt n := by positivity
  simp only [meanInterval, Set.mem_Icc, fluctuation, abs_mul, abs_of_pos hs]
  rw [mul_comm (Real.sqrt n), ← le_div_iff₀ hs, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → ℝ}

/-- 总体方差为正时，样本标准差与总体标准差之比依概率趋于一。 -/
theorem stdDev_ratio_consistent (h₂ : MemLp (X 0) 2 μ) (hv : 0 < variance (X 0) μ)
    (hi : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    TendstoInMeasure μ (fun n ω => empiricalStdDev X n ω / Real.sqrt (variance (X 0) μ))
      atTop (fun _ => 1) := by
  apply tendstoInMeasure_of_tendsto_ae
  · exact fun n => ((empiricalVariance_aemeasurable hd n).sqrt.div_const _).aestronglyMeasurable
  filter_upwards [empiricalVariance_tendsto_ae h₂ hi hd] with ω hω
  simpa only [empiricalStdDev, div_self (Real.sqrt_pos.mpr hv).ne'] using
    hω.sqrt.div_const (Real.sqrt (variance (X 0) μ))

/-- 学生化均值的渐近正态性。分子与标准差估计来自同一份样本。 -/
theorem studentized_clt (h₂ : MemLp (X 0) 2 μ) (hv : 0 < variance (X 0) μ)
    (hi : iIndepFun X μ) (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    TendstoInDistribution (studentized X (∫ ω, X 0 ω ∂μ)) atTop id
      (fun _ => μ) (gaussianReal 0 1) := by
  have hr := stdDev_ratio_consistent h₂ hv (fun _ _ hij => hi.indepFun hij) hd
  have h := slutsky_div (standardized_clt h₂ hv hi hd) hr one_ne_zero
    (fun n => (empiricalVariance_aemeasurable hd n).sqrt.div_const _)
  refine h.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun x => div_one x)
  exact div_div_div_cancel_right₀ (Real.sqrt_pos.mpr hv).ne' _ _

/-- 未知总体方差时的双侧渐近覆盖率。取使标准正态落入 [-z,z] 的概率为
1 − α 的临界值 z，即得到渐近置信水平 1 − α。 -/
theorem meanInterval_coverage (h₂ : MemLp (X 0) 2 μ) (hv : 0 < variance (X 0) μ)
    (hi : iIndepFun X μ) (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) (z : ℝ) :
    Tendsto (fun n => μ {ω | (∫ y, X 0 y ∂μ) ∈ meanInterval X z n ω}) atTop
      (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  let σ := Real.sqrt (variance (X 0) μ)
  have hs : 0 < σ := Real.sqrt_pos.mpr hv
  let W (n : ℕ) (ω : Ω) := z * empiricalStdDev X n ω / σ
  have hw (n : ℕ) : AEMeasurable (W n) μ :=
    ((empiricalVariance_aemeasurable hd n).sqrt.const_mul z).div_const σ
  have ht : TendstoInMeasure μ W atTop (fun _ => z) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hw n).aestronglyMeasurable)
    filter_upwards [empiricalVariance_tendsto_ae h₂ (fun _ _ hij => hi.indepFun hij) hd] with ω hω
    have hsd : Tendsto (fun n => empiricalStdDev X n ω) atTop (𝓝 σ) := hω.sqrt
    simpa only [mul_div_cancel_right₀ _ hs.ne'] using (hsd.const_mul z).div_const σ
  -- 直接对覆盖事件取极限，避免把零样本方差下的商误当作覆盖判据。
  refine (normal_band_limit (standardized_clt h₂ hv hi hd) ht hw).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, mem_meanInterval_iff _ _ _ hn, standardized, abs_div, W]
  rw [abs_of_pos hs, div_le_div_iff_of_pos_right hs]

end Probability.RealValued
