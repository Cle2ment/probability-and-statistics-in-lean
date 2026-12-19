module

public import Probability.Inference.HypothesisTest
import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Probability.RealValued

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- 若几乎每个样本的事件归属最终稳定，就可对指示函数用控制收敛定理。
这里允许事件仅在测度的完备化下可测。 -/
private theorem event_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {A : ι → Set Ω} {B : Set Ω} (ha : ∀ i, NullMeasurableSet (A i) μ)
    (hb : NullMeasurableSet B μ) (h : ∀ᵐ ω ∂μ, ∀ᶠ i in l, ω ∈ A i ↔ ω ∈ B) :
    Tendsto (fun i => μ.real (A i)) l (𝓝 (μ.real B)) := by
  let one : Ω → ℝ := fun _ => 1
  have he (s : Set Ω) (hs : NullMeasurableSet s μ) :
      (∫ ω, s.indicator one ω ∂μ) = μ.real s := by
    rw [integral_indicator₀ hs]
    simp [one]
  simp_rw [← he B hb, ← he _ (ha _)]
  refine tendsto_integral_filter_of_dominated_convergence one
    (Eventually.of_forall fun i => aestronglyMeasurable_const.indicator₀ (ha i))
    (Eventually.of_forall fun i => Eventually.of_forall fun ω => ?_) (integrable_const 1) ?_
  · by_cases hw : ω ∈ A i <;> simp [one, hw]
  · filter_upwards [h] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with i hi
    by_cases hw : ω ∈ B
    · simp [hw, hi.mpr hw]
    · simp [hw, mt hi.mp hw]

/-- 对任意 0 < α < 1，都能选出仅依赖于 α 的正临界值。
标准正态在区间端点没有原子，所以中心区间的概率连续地从零趋于一。 -/
theorem exists_normal_critical {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    ∃ z : ℝ, 0 < z ∧ (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α := by
  let γ := gaussianReal 0 1
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  let F (z : ℝ) := γ.real (Set.Icc (-z) z)
  have hc : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    apply event_limit (fun _ => measurableSet_Icc.nullMeasurableSet)
      measurableSet_Icc.nullMeasurableSet
    filter_upwards [γ.ae_ne z, γ.ae_ne (-z)] with x hx hx'
    have hne : |x| ≠ z := fun he =>
      ((abs_eq ((abs_nonneg x).trans he.le)).mp he).elim hx hx'
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [lt_mem_nhds hlt] with y hy
      exact iff_of_true (abs_le.mp (le_of_lt hy)) (abs_le.mp hlt.le)
    · filter_upwards [gt_mem_nhds hgt] with y hy
      exact iff_of_false (fun h => (not_le.mpr hy) (abs_le.mpr h))
        (fun h => hgt.not_ge (abs_le.mpr h))
  have hlim : Tendsto F atTop (𝓝 (γ.real Set.univ)) := by
    apply event_limit (fun _ => measurableSet_Icc.nullMeasurableSet)
      MeasurableSet.univ.nullMeasurableSet
    refine Eventually.of_forall fun x => ?_
    filter_upwards [eventually_ge_atTop |x|] with z hz
    exact iff_of_true (abs_le.mp hz) (Set.mem_univ x)
  rw [probReal_univ] at hlim
  obtain ⟨b, hb, hb'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hlim.eventually (lt_mem_nhds (show 1 - α < 1 by linarith)))).exists
  have h0 : F 0 = 0 := by simp [F, measureReal_def]
  obtain ⟨z, hz, he⟩ := intermediate_value_Ioo hb.le hc.continuousOn
    (show 1 - α ∈ Set.Ioo (F 0) (F b) from ⟨by rw [h0]; linarith, hb'⟩)
  exact ⟨z, hz.1, he⟩

variable {X : ℕ → Ω → ℝ} {m₀ : ℝ}

/-- 按标准正态中心概率校准后，原假设下的拒绝概率趋于指定水平 α。 -/
theorem typeI_error_calibrated (h₂ : MemLp (X 0) 2 μ) (hv : 0 < variance (X 0) μ)
    (hi : iIndepFun X μ) (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (h₀ : (∫ ω, X 0 ω ∂μ) = m₀) {z α : ℝ}
    (hz : (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α) :
    Tendsto (fun n => μ.real (rejectionRegion X m₀ z n)) atTop (𝓝 α) := by
  simpa only [hz, sub_sub_cancel] using typeI_error_limit h₂ hv hi hd h₀ z

/-- 固定备择下，样本均值与 m₀ 的距离趋于正数，区间半宽却趋于零。
因此几乎每条样本路径最终都会一直拒绝原假设。 -/
theorem eventually_reject_ae (h₂ : MemLp (X 0) 2 μ)
    (hi : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) (h₁ : (∫ ω, X 0 ω ∂μ) ≠ m₀) (z : ℝ) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∈ rejectionRegion X m₀ z n := by
  filter_upwards [average_tendsto_ae (h₂.integrable (by norm_num)) hi hd,
    empiricalVariance_tendsto_ae h₂ hi hd] with ω hm hv
  have hr : Tendsto (fun n : ℕ => z * empiricalStdDev X n ω / Real.sqrt n) atTop (𝓝 0) :=
    (hv.sqrt.const_mul z).div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hd' := (hm.sub_const m₀).abs
  filter_upwards [hr.eventually_lt hd' (abs_pos.mpr (sub_ne_zero.mpr h₁)),
    eventually_gt_atTop 0] with n h hn
  have hs : 0 < Real.sqrt n := by positivity
  change z * empiricalStdDev X n ω < |Real.sqrt n * (average X n ω - m₀)|
  rw [abs_mul, abs_of_pos hs, mul_comm (Real.sqrt n), ← div_lt_iff₀ hs]
  exact h

/-- 固定备择下的检验功效趋于一。两两独立即可，真实方差也允许为零。 -/
theorem power_tendsto_one (h₂ : MemLp (X 0) 2 μ)
    (hi : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) (h₁ : (∫ ω, X 0 ω ∂μ) ≠ m₀) (z : ℝ) :
    Tendsto (fun n => μ.real (rejectionRegion X m₀ z n)) atTop (𝓝 1) := by
  have h := eventually_reject_ae h₂ hi hd h₁ z
  simpa only [probReal_univ] using event_limit (rejectionRegion_nullMeasurable hd m₀ z)
    MeasurableSet.univ.nullMeasurableSet
    (h.mono fun ω hω => hω.mono fun n hn => iff_of_true hn (Set.mem_univ ω))

/-- 同一固定备择下，第二类错误（未拒绝错误的原假设）的概率趋于零。 -/
theorem typeII_error_limit (h₂ : MemLp (X 0) 2 μ)
    (hi : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) (h₁ : (∫ ω, X 0 ω ∂μ) ≠ m₀) (z : ℝ) :
    Tendsto (fun n => μ.real (rejectionRegion X m₀ z n)ᶜ) atTop (𝓝 0) := by
  simpa only [probReal_compl_eq_one_sub₀ (rejectionRegion_nullMeasurable hd m₀ z _),
    sub_self] using (power_tendsto_one h₂ hi hd h₁ z).const_sub 1

end Probability.RealValued
