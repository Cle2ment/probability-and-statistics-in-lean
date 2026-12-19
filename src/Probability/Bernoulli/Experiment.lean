module

public import Probability.Bernoulli.Likelihood

@[expose] public section

open Finset

namespace Probability.RealValued.Bernoulli

/-- 一份有序样本。估计量可以使用每个观测的位置，不必只依赖成功次数。 -/
abbrev Outcome (n : ℕ) := Fin n → Bool

variable {n : ℕ} {p : ℝ}

/-- true 表示成功。 -/
def successes (x : Outcome n) : ℕ := (univ.filter fun i => x i = true).card

noncomputable def frequency (x : Outcome n) : ℝ := (successes x : ℝ) / n

/-- 同一个似然函数，固定参数时给出每个有序样本的概率。 -/
noncomputable def mass (p : ℝ) (x : Outcome n) : ℝ :=
  bernoulliLikelihood n (successes x) p

theorem successes_le (x : Outcome n) : successes x ≤ n := by
  simpa only [successes, card_univ, Fintype.card_fin] using
    card_filter_le univ (fun i : Fin n => x i = true)

/-- 把每次试验的概率相乘，恢复依赖成功次数的幂式。 -/
theorem mass_eq_product (p : ℝ) (x : Outcome n) :
    mass p x = ∏ i, if x i then p else 1 - p := by
  rw [prod_ite, prod_const, prod_const]
  have hc := card_filter_add_card_filter_not (s := univ) (fun i : Fin n => x i = true)
  rw [card_univ, Fintype.card_fin] at hc
  unfold mass bernoulliLikelihood successes
  rw [← Nat.eq_sub_of_add_eq' hc]

/-- 对全部 2^n 份样本求和，相当于展开 (p + (1 − p))^n。 -/
theorem mass_sum (n : ℕ) (p : ℝ) : ∑ x : Outcome n, mass p x = 1 := by
  simp_rw [mass_eq_product]
  rw [← Fintype.sum_pow (fun b : Bool => if b then p else 1 - p) n]
  simp

/-- 内部参数下每份样本的概率都严格为正，这是取等唯一性的关键。 -/
theorem mass_pos (hp : p ∈ Set.Ioo (0 : ℝ) 1) (x : Outcome n) : 0 < mass p x :=
  mul_pos (pow_pos hp.1 _) (pow_pos (sub_pos.mpr hp.2) _)

/-- 频率是上阶段证明的唯一似然极大点在有序布尔样本上的表示。 -/
theorem mass_lt_at_frequency (hn : 0 < n) (x : Outcome n) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hne : p ≠ frequency x) : mass p x < mass (frequency x) x :=
  bernoulliLikelihood_lt hn (successes_le x) hp hne

/-- p 固定时，按各有序样本的概率计算期望。 -/
noncomputable def mean (p : ℝ) (T : Outcome n → ℝ) : ℝ :=
  ∑ x, mass p x * T x

noncomputable def estimatorVariance (p : ℝ) (T : Outcome n → ℝ) : ℝ :=
  mean p (fun x => (T x - mean p T) ^ 2)

/-- 同一个估计量必须对每个内部参数都无偏，不能根据未知的 p 变换估计规则。 -/
def Unbiased (T : Outcome n → ℝ) : Prop :=
  ∀ p ∈ Set.Ioo (0 : ℝ) 1, mean p T = p

theorem mean_const (n : ℕ) (p c : ℝ) : mean p (fun _ : Outcome n => c) = c := by
  rw [mean, ← sum_mul, mass_sum, one_mul]

theorem mean_sub (p : ℝ) (T U : Outcome n → ℝ) :
    mean p (fun x => T x - U x) = mean p T - mean p U := by
  simp only [mean, mul_sub, sum_sub_distrib]

theorem mean_scale (p a : ℝ) (T : Outcome n → ℝ) :
    mean p (fun x => a * T x) = a * mean p T := by
  simp only [mean, mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

end Probability.RealValued.Bernoulli
