module

public import Probability.Efficiency.CramerRao

@[expose] public section

open Finset

namespace Probability.RealValued.Bernoulli

variable {n : ℕ} {p : ℝ}

/-- 平方损失下估计量的风险。 -/
noncomputable def risk (p : ℝ) (T : Outcome n → ℝ) : ℝ :=
  mean p (fun x => (T x - p) ^ 2)

/-- 将成功频率向 1/2 收缩的估计量。 -/
noncomputable def shrink (x : Outcome n) : ℝ :=
  ((successes x : ℝ) + Real.sqrt n / 2) / (n + Real.sqrt n)

/-- 收缩估计量在整个参数区间上的常数风险。 -/
noncomputable def minimaxValue (n : ℕ) : ℝ :=
  1 / (4 * (Real.sqrt n + 1) ^ 2)

/-- 有限样本空间上，平方损失风险是参数的连续函数。 -/
theorem risk_continuous (T : Outcome n → ℝ) : Continuous (fun p => risk p T) := by
  unfold risk mean mass bernoulliLikelihood
  refine continuous_finsetSum _ fun x _ => ?_
  exact ((continuous_id.pow _).mul ((continuous_const.sub continuous_id).pow _)).mul
    ((continuous_const.sub continuous_id).pow _)

private theorem eqOn_Icc_of_eqOn_Ioo {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : Set.EqOn f g (Set.Ioo 0 1)) : Set.EqOn f g (Set.Icc 0 1) := by
  rw [← closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
  exact h.closure hf hg

private theorem frequency_risk_Ioo (hn : 0 < n) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    risk p (frequency : Outcome n → ℝ) = p * (1 - p) / n := by
  simpa only [estimatorVariance, frequency_unbiased hn p hp, risk] using
    frequency_variance hn hp

/-- 频率的平方损失风险等于其方差公式，端点由连续性得到。 -/
theorem frequency_risk (hn : 0 < n) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    risk p (frequency : Outcome n → ℝ) = p * (1 - p) / n :=
  eqOn_Icc_of_eqOn_Ioo (risk_continuous frequency)
    ((continuous_id.mul (continuous_const.sub continuous_id)).div_const (n : ℝ))
    (fun _ hq => frequency_risk_Ioo hn hq) hp

private theorem mean_add_risk (p : ℝ) (T U : Outcome n → ℝ) :
    mean p (fun x => T x + U x) = mean p T + mean p U := by
  simp only [mean, mul_add, sum_add_distrib]

private theorem shrink_risk_Ioo (hn : 0 < n) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    risk p (shrink : Outcome n → ℝ) = minimaxValue n := by
  let s : ℝ := Real.sqrt n
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < s := Real.sqrt_pos.2 hnR
  have hs1 : 0 < s + 1 := by positivity
  have hsq : s ^ 2 = (n : ℝ) := Real.sq_sqrt hnR.le
  have herror (x : Outcome n) :
      shrink x - p = (s * (frequency x - p) + (1 / 2 - p)) / (s + 1) := by
    have hcount : (successes x : ℝ) = n * frequency x := by
      rw [frequency]
      field_simp [hnR.ne']
    change ((successes x : ℝ) + s / 2) / (n + s) - p = _
    rw [hcount, ← hsq, show s ^ 2 + s = s * (s + 1) by ring]
    field_simp [hs.ne', hs1.ne']
    ring
  -- 以频率的中心化误差展开，交叉项的期望为零。
  have hexpand (x : Outcome n) :
      (shrink x - p) ^ 2 =
        (1 / (s + 1) ^ 2) *
          (s ^ 2 * (frequency x - p) ^ 2 +
            (2 * s * (1 / 2 - p)) * (frequency x - p) + (1 / 2 - p) ^ 2) := by
    rw [herror]
    field_simp [hs1.ne']
    ring
  have hcenter : mean p (fun x : Outcome n => frequency x - p) = 0 := by
    rw [mean_sub, mean_const, frequency_unbiased hn p hp, sub_self]
  have hvar : s ^ 2 * (p * (1 - p) / n) = p * (1 - p) := by
    rw [hsq]
    field_simp [hnR.ne']
  unfold risk
  simp_rw [hexpand]
  rw [mean_scale, mean_add_risk, mean_add_risk, mean_scale, mean_scale, hcenter,
    mul_zero, add_zero, mean_const]
  change (1 / (s + 1) ^ 2) * (s ^ 2 * risk p (frequency : Outcome n → ℝ) +
    (1 / 2 - p) ^ 2) = 1 / (4 * (s + 1) ^ 2)
  rw [frequency_risk_Ioo hn hp, hvar]
  field_simp [hs1.ne']
  ring

/-- 对正样本量，收缩估计量的风险不依赖成功概率，包括两个端点。 -/
theorem shrink_risk (hn : 0 < n) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    risk p (shrink : Outcome n → ℝ) = minimaxValue n :=
  eqOn_Icc_of_eqOn_Ioo (risk_continuous shrink) continuous_const
    (fun _ hq => shrink_risk_Ioo hn hq) hp

end Probability.RealValued.Bernoulli
