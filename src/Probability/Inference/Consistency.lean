module

public import Probability.Limits.WeakLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace Probability.RealValued

variable {Ω : Type*}

/-- 分母为 n 的样本方差：样本二阶矩减去样本均值的平方。空样本取零。 -/
noncomputable def empiricalVariance (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  average (fun i y => (X i y) ^ 2) n ω - (average X n ω) ^ 2

/-- 样本方差等于平方离差的平均值，包括空样本。 -/
theorem empiricalVariance_eq_average_sq_sub (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    empiricalVariance X n ω = average (fun i y => (X i y - average X n y) ^ 2) n ω := by
  rw [empiricalVariance, average_apply, average_apply (fun i y => (X i y - average X n y) ^ 2)]
  set a := average X n ω with ha
  have hs : (∑ i ∈ range n, (X i ω - a) ^ 2) =
      (∑ i ∈ range n, (X i ω) ^ 2) - (2 * a) * (∑ i ∈ range n, X i ω) +
        (n : ℝ) * a ^ 2 := by
    calc
      _ = ∑ i ∈ range n, ((X i ω) ^ 2 - (2 * a) * X i ω + a ^ 2) := by
        refine sum_congr rfl fun i _ => ?_
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  rw [hs, ha, average_apply]
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp
  ring

variable [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- 同分布已保证各项几乎处处可测，因而有限样本的方差也几乎处处可测。 -/
theorem empiricalVariance_aemeasurable (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) (n : ℕ) :
    AEMeasurable (empiricalVariance X n) μ := by
  have havg (Y : ℕ → Ω → ℝ) (hY : ∀ i, AEMeasurable (Y i) μ) :
      AEMeasurable (average Y n) μ := by
    change AEMeasurable (fun ω => average Y n ω) μ
    simp only [average_apply, div_eq_mul_inv]
    exact (Finset.aemeasurable_fun_sum _ fun i _ => hY i).mul_const _
  exact (havg _ fun i => (hd i).sq.aemeasurable_fst).sub
    ((havg X fun i => (hd i).aemeasurable_fst).pow_const 2)

/-- 强大数定律：两两独立、同分布且可积时，样本平均几乎处处收敛到期望。 -/
theorem average_tendsto_ae (h₁ : Integrable (X 0) μ)
    (hi : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => average X n ω) atTop (𝓝 (∫ ω, X 0 ω ∂μ)) := by
  simpa only [average_apply] using strong_law_ae_real X h₁ hi hd

/-- 分别对原序列和平方序列应用强大数定律；只需二阶矩，不需四阶矩。 -/
theorem empiricalVariance_tendsto_ae [IsProbabilityMeasure μ] (h₂ : MemLp (X 0) 2 μ)
    (hi : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => empiricalVariance X n ω) atTop (𝓝 (variance (X 0) μ)) := by
  have hsq : Measurable (fun x : ℝ => x ^ 2) := measurable_id.pow_const 2
  have hiSq : Pairwise fun i j => IndepFun (fun ω => (X i ω) ^ 2) (fun ω => (X j ω) ^ 2) μ :=
    fun _ _ hij => (hi hij).comp hsq hsq
  have hm := average_tendsto_ae (h₂.integrable (by norm_num)) hi hd
  have hms := average_tendsto_ae h₂.integrable_sq hiSq (fun i => (hd i).sq)
  filter_upwards [hm, hms] with ω hω hωsq
  rw [variance_eq_sub h₂]
  exact hωsq.sub (hω.pow 2)

end Probability.RealValued
