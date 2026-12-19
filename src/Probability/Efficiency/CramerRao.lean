module

public import Probability.Efficiency.FisherInformation

public section

open Finset

namespace Probability.RealValued.Bernoulli

variable {n : ℕ} {p : ℝ} {T : Outcome n → ℝ}

/-- 对任意无偏估计量 T，它与成功频率的协方差恰好等于频率的方差。 -/
theorem Unbiased.cross_frequency (hu : Unbiased T) (hn : 0 < n)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    mean p (fun x => (T x - p) * (frequency x - p)) = p * (1 - p) / n := by
  simp_rw [frequency_sub_eq hn hp, mul_left_comm (T _ - p) (p * (1 - p) / n)]
  rw [mean_scale, hu.centered_score hp, mul_one]

/-- 成功频率达到 Fisher 信息量倒数给出的方差。 -/
theorem frequency_variance (hn : 0 < n) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    estimatorVariance p (frequency : Outcome n → ℝ) = p * (1 - p) / n := by
  rw [estimatorVariance, frequency_unbiased hn p hp]
  simpa only [sq] using (frequency_unbiased hn).cross_frequency hn hp

/-- 精确的方差差额：偏离频率的均方距离就是多付出的方差。
这个等式保留了样本的完整顺序，不假设 T 对排列不变。 -/
theorem Unbiased.variance_gap (hu : Unbiased T) (hn : 0 < n) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    estimatorVariance p T - p * (1 - p) / n =
      mean p (fun x => (T x - frequency x) ^ 2) := by
  have hcross := hu.cross_frequency hn hp
  have hfreq := frequency_variance hn hp
  rw [estimatorVariance, frequency_unbiased hn p hp] at hfreq
  have he (x : Outcome n) :
      (T x - frequency x) ^ 2 = (T x - p) ^ 2 -
        (2 * ((T x - p) * (frequency x - p)) - (frequency x - p) ^ 2) := by ring
  simp_rw [he]
  rw [mean_sub, mean_sub, mean_scale, hcross, hfreq, estimatorVariance, hu p hp]
  ring

/-- 伯努利模型的 Cramér–Rao 下界，适用于每个正样本量。 -/
theorem Unbiased.cramerRao (hu : Unbiased T) (hn : 0 < n) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (information n p)⁻¹ ≤ estimatorVariance p T := by
  rw [information_eq hn hp, inv_div, ← sub_nonneg, hu.variance_gap hn hp]
  exact sum_nonneg fun x _ => mul_nonneg (mass_pos hp x).le (sq_nonneg _)

/-- 在任意一个内部参数处取等，就足以确定估计量在每一份有序样本上的值。 -/
theorem Unbiased.efficient_iff (hu : Unbiased T) (hn : 0 < n)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    estimatorVariance p T = (information n p)⁻¹ ↔ T = frequency := by
  rw [information_eq hn hp, inv_div]
  constructor
  · intro he
    have h := hu.variance_gap hn hp
    rw [he, sub_self, mean] at h
    have hnneg (x : Outcome n) (_ : x ∈ univ) :
        0 ≤ mass p x * (T x - frequency x) ^ 2 :=
      mul_nonneg (mass_pos hp x).le (sq_nonneg _)
    funext x
    have hx := (sum_eq_zero_iff_of_nonneg hnneg).mp h.symm x (mem_univ x)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left (mass_pos hp x).ne'))
  · rintro rfl
    exact frequency_variance hn hp

end Probability.RealValued.Bernoulli
