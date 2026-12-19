module

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Probability.RealValued.Distributions

/-- 以首次成功前的失败次数为取值，右尾事件是至少失败 `k` 次。 -/
theorem geometric_tail {p : unitInterval} (hp : p ≠ 0) (k : ℕ) :
    (geometricMeasure p).real (Ici k) = (1 - (p : ℝ)) ^ k := by
  let f : ℕ → ℝ := fun n ↦ (1 - (p : ℝ)) ^ n * p * (Ici k).indicator (fun _ ↦ 1) n
  have hs : ∀ n : ℕ, f (n + k) =
      (1 - (p : ℝ)) ^ k * ((1 - (p : ℝ)) ^ n * p) := by
    intro n
    have hk : n + k ∈ Ici k := by simp
    simp only [f, indicator_of_mem hk, mul_one, pow_add]
    ring
  have htail : HasSum (fun n ↦ f (n + k)) ((1 - (p : ℝ)) ^ k) := by
    simpa only [hs, mul_one] using
      (hasSum_one_geometricMeasure hp).mul_left ((1 - (p : ℝ)) ^ k)
  have hf : Summable f := (summable_nat_add_iff k).mp htail.summable
  have hzero : ∑ n ∈ Finset.range k, f n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hnk : n ∉ Ici k := by simpa using Nat.not_le_of_lt (Finset.mem_range.mp hn)
    simp [f, hnk]
  rw [← integral_indicator_one (measurableSet_Ici : MeasurableSet (Ici k)),
    integral_geometricMeasure hp]
  change (∑' n, f n) = _
  rw [← hf.sum_add_tsum_nat_add k, hzero, zero_add, htail.tsum_eq]

/-- 右尾的乘法公式；只有在条件事件概率非零时，才可把它写成条件概率。 -/
theorem geometric_tail_mul {p : unitInterval} (hp : p ≠ 0) (m n : ℕ) :
    (geometricMeasure p).real (Ici (m + n)) =
      (geometricMeasure p).real (Ici m) * (geometricMeasure p).real (Ici n) := by
  simp only [geometric_tail hp, pow_add]

end Probability.RealValued.Distributions
