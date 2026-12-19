module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Portmanteau

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Probability.RealValued

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {X Y : ℕ → Ω → ℝ} {c : ℝ}

/-- 分母依概率收敛到非零常数时，倒数也依概率收敛。
只需在极限点处连续，不要求每个样本的分母非零。 -/
theorem inv_tendstoInMeasure (hY : TendstoInMeasure μ Y atTop (fun _ => c)) (hc : c ≠ 0) :
    TendstoInMeasure μ (fun n ω => (Y n ω)⁻¹) atTop (fun _ => c⁻¹) := by
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (continuousAt_inv₀ hc) ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendstoInMeasure_iff_dist.mp hY δ hδ) (fun _ => bot_le) ?_
  intro n
  exact measure_mono fun ω hω => le_of_not_gt fun hlt => not_le.mpr (h hlt) hω

variable [IsProbabilityMeasure μ]

/-- Slutsky 定理的商形式。分子和分母可以由同一份样本计算，无需独立。 -/
theorem slutsky_div {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {Z : Ω' → ℝ} (hX : TendstoInDistribution X atTop Z (fun _ => μ) ν)
    (hY : TendstoInMeasure μ Y atTop (fun _ => c)) (hc : c ≠ 0)
    (hm : ∀ n, AEMeasurable (Y n) μ) :
    TendstoInDistribution (fun n ω => X n ω / Y n ω) atTop (fun ω => Z ω / c)
      (fun _ => μ) ν := by
  simpa only [div_eq_mul_inv] using hX.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop)
    (inv_tendstoInMeasure hY hc) (fun n => (hm n).inv)

/-- 随机半宽依概率趋于常数 c 时，直接对闭带事件取极限。
即使有限样本的半宽可能为零，也不需要把它作为除数。 -/
theorem normal_band_limit (hX : TendstoInDistribution X atTop id (fun _ => μ) (gaussianReal 0 1))
    (hY : TendstoInMeasure μ Y atTop (fun _ => c)) (hm : ∀ n, AEMeasurable (Y n) μ) :
    Tendsto (fun n => μ {ω | |X n ω| ≤ Y n ω}) atTop
      (𝓝 (gaussianReal 0 1 (Set.Icc (-c) c))) := by
  let band := {p : ℝ × ℝ | |p.1| ≤ p.2}
  have h := hX.prodMk_of_tendstoInMeasure_const X Y id hY hm
  have hband : MeasurableSet band := measurableSet_le (by fun_prop) (by fun_prop)
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hb : ((gaussianReal 0 1).map (fun x => (x, c))) (frontier band) = 0 := by
    rw [Measure.map_apply (by fun_prop) isClosed_frontier.measurableSet]
    refine measure_mono_null (t := {c, -c}) ?_ ((Set.toFinite _).measure_zero _)
    intro x hx
    have he : |x| = c := frontier_le_subset_eq
      (f := fun p : ℝ × ℝ => |p.1|) (g := Prod.snd) (by fun_prop) continuous_snd hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (abs_eq ((abs_nonneg x).trans he.le)).mp he
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    h.tendsto (E := band) hb
  have heq : (fun x : ℝ => (x, c)) ⁻¹' band = Set.Icc (-c) c := by
    ext x
    change |x| ≤ c ↔ -c ≤ x ∧ x ≤ c
    exact abs_le
  change Tendsto (fun n => (μ.map (fun ω => (X n ω, Y n ω))) band) atTop
    (𝓝 (((gaussianReal 0 1).map (fun x => (x, c))) band)) at ht
  rw [Measure.map_apply (by fun_prop) hband, heq] at ht
  exact ht.congr' (Eventually.of_forall fun n =>
    Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hband)

end Probability.RealValued
