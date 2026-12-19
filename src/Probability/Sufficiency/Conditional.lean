module

public import Probability.Bernoulli.Binomial

@[expose] public section

open Finset

namespace Probability.RealValued.Bernoulli

variable {n k : ℕ} {p : ℝ}

/-- 对内部参数，同一成功次数下各有序样本等可能。分母为该次数的总概率。 -/
theorem conditional_mass (hp : p ∈ Set.Ioo (0 : ℝ) 1) (x : Outcome n) (hx : successes x = k) :
    mass p x / (∑ y ∈ countClass n k, mass p y) = 1 / (n.choose k : ℝ) := by
  subst k
  rw [binomial_mass]
  change mass p x / (_ * mass p x) = _
  rw [div_mul_eq_div_div_swap, div_self (mass_pos hp x).ne']

/-- 固定成功次数后取算术平均。只对 k ≤ n 的非空组解释为条件期望。 -/
noncomputable def classMean (T : Outcome n → ℝ) (k : ℕ) : ℝ :=
  (∑ x ∈ countClass n k, T x) / (n.choose k : ℝ)

/-- Rao–Blackwell 化不依赖未知参数；观测的排列不再影响输出。 -/
noncomputable def symmetrize (T : Outcome n → ℝ) (x : Outcome n) : ℝ :=
  classMean T (successes x)

/-- 只看成功次数的估计量已经是各组内的常量。 -/
theorem classMean_of_count (g : ℕ → ℝ) (hk : k ≤ n) :
    classMean (fun x : Outcome n => g (successes x)) k = g k := by
  have h : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  unfold classMean
  rw [sum_congr rfl (g := fun _ => g k) (fun x hx => congrArg g ((mem_countClass x k).mp hx)),
    sum_const, nsmul_eq_mul, card_countClass, mul_div_cancel_left₀ _ h]

theorem symmetrize_of_count (n : ℕ) (g : ℕ → ℝ) :
    symmetrize (fun x : Outcome n => g (successes x)) = fun x => g (successes x) :=
  funext fun x => classMean_of_count g (successes_le x)

/-- 在每个次数分组中，原估计量和组内均值的差之和为零。 -/
theorem class_residual_sum (T : Outcome n → ℝ) (hk : k ≤ n) :
    ∑ x ∈ countClass n k, (T x - classMean T k) = 0 := by
  have h : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_countClass, classMean,
    mul_div_cancel₀ _ h, sub_self]

/-- 分组求和：条件均值先按成功次数计算，再按二项概率加权，得到原期望。 -/
theorem mean_symmetrize (p : ℝ) (T : Outcome n → ℝ) : mean p (symmetrize T) = mean p T := by
  unfold symmetrize
  rw [mean_of_count, mean, sum_by_successes]
  refine sum_congr rfl fun k hk => ?_
  have h : (n.choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hk))).ne'
  rw [classMean, mul_comm (n.choose k : ℝ), mul_assoc, mul_div_cancel₀ _ h, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [mass, (mem_countClass x k).mp hx]

end Probability.RealValued.Bernoulli
