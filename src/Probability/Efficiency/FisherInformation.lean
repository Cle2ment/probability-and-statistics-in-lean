module

public import Probability.Bernoulli.Experiment
public import Probability.Efficiency.Score

@[expose] public section

open Finset Filter

namespace Probability.RealValued.Bernoulli

variable {n : ℕ} {p : ℝ} {T : Outcome n → ℝ}

/-- 每个观测序列的对数似然导数。 -/
noncomputable def sampleScore (p : ℝ) (x : Outcome n) : ℝ :=
  score n (successes x) p

/-- Fisher 信息量定义为得分的二阶矩，而不是直接指定它的计算公式。 -/
noncomputable def information (n : ℕ) (p : ℝ) : ℝ :=
  mean p (fun x : Outcome n => sampleScore p x ^ 2)

/-- 样本空间有限，求导与求和可以逐项交换。T 固定，不依赖于参数。 -/
theorem mean_hasDerivAt (hp : p ∈ Set.Ioo (0 : ℝ) 1) (T : Outcome n → ℝ) :
    HasDerivAt (fun q => mean q T) (mean p (fun x => T x * sampleScore p x)) p := by
  unfold mean
  refine HasDerivAt.fun_sum (A := fun x q => mass q x * T x) fun x _ => ?_
  dsimp only
  rw [mul_comm (T x), ← mul_assoc]
  exact (likelihood_hasDerivAt (successes_le x) hp).mul_const (T x)

/-- 对概率归一化等式求导，得到得分的期望为零。 -/
theorem mean_score (n : ℕ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    mean p (sampleScore p : Outcome n → ℝ) = 0 := by
  have h := mean_hasDerivAt hp (fun _ : Outcome n => (1 : ℝ))
  simp only [mean_const, one_mul] at h
  exact h.unique (hasDerivAt_const p 1)

/-- 频率与 p 的偏差和得分成正比。 -/
theorem frequency_sub_eq (hn : 0 < n) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (x : Outcome n) :
    frequency x - p = p * (1 - p) / n * sampleScore p x := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold frequency sampleScore score
  field_simp [hn', hp.1.ne', (sub_pos.mpr hp.2).ne']

/-- 从得分均值为零重新推出有序样本空间上的频率无偏性。 -/
theorem frequency_unbiased (hn : 0 < n) : Unbiased (frequency : Outcome n → ℝ) := by
  intro p hp
  have h := congrArg (mean p) (funext (frequency_sub_eq hn hp))
  rw [mean_sub, mean_const, mean_scale, mean_score n hp, mul_zero] at h
  exact sub_eq_zero.mp h

/-- 固定中心 p，对 q ↦ E_q[T − p] = q − p 在 q = p 求导。
只在一点无偏的估计量不满足这里的前提。 -/
theorem Unbiased.centered_score (hu : Unbiased T) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    mean p (fun x => (T x - p) * sampleScore p x) = 1 := by
  have h := mean_hasDerivAt hp (fun x => T x - p)
  apply h.unique
  apply ((hasDerivAt_id p).sub_const p).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq
  rw [mean_sub, mean_const, hu q hq]
  rfl

/-- 把频率代入无偏估计量的得分恒等式，得到 n 次独立试验的 Fisher 信息量。 -/
theorem information_eq (hn : 0 < n) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    information n p = n / (p * (1 - p)) := by
  have h := (frequency_unbiased hn).centered_score hp
  simp_rw [frequency_sub_eq hn hp, mul_assoc, ← sq] at h
  rw [mean_scale] at h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpos := mul_pos hp.1 (sub_pos.mpr hp.2)
  apply (eq_div_iff hpos.ne').mpr
  unfold information
  rw [div_mul_eq_mul_div, div_eq_iff hn', one_mul] at h
  rw [mul_comm]
  exact h

end Probability.RealValued.Bernoulli
