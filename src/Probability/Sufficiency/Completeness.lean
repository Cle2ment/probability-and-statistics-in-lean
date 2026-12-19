module

public import Probability.Sufficiency.Conditional
public import Mathlib.Algebra.Polynomial.Roots

public section

open Finset Polynomial

namespace Probability.RealValued.Bernoulli

variable {n : ℕ}

/-- 将成功概率写成 t/(1+t)，通分后每一项仅剩 t 的幂。 -/
private theorem odds_likelihood {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : k ≤ n) :
    bernoulliLikelihood n k (t / (1 + t)) = t ^ k / (1 + t) ^ n := by
  have h : 1 - t / (1 + t) = 1 / (1 + t) := by field_simp; ring
  rw [bernoulliLikelihood, h, div_pow, div_pow, one_pow, div_mul_div_comm,
    mul_one, ← pow_add, Nat.add_sub_of_le hk]

/-- 二项分布族的完备性。期望在整个开区间为零，迫使每个可达次数上的函数值为零。 -/
theorem count_complete (g : ℕ → ℝ)
    (h : ∀ p ∈ Set.Ioo (0 : ℝ) 1, mean p (fun x : Outcome n => g (successes x)) = 0)
    (k : ℕ) (hk : k ≤ n) : g k = 0 := by
  let P : ℝ[X] := ∑ j ∈ range (n + 1), C ((n.choose j : ℝ) * g j) * X ^ j
  have he : P = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0 : ℝ)).mono
    intro t ht
    change 0 < t at ht
    have hp : t / (1 + t) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
    have hz := h _ hp
    rw [mean_of_count] at hz
    change P.eval t = eval t 0
    rw [eval_zero]
    have hd : (1 + t) ^ n ≠ 0 := by positivity
    apply (div_eq_zero_iff.mp (show P.eval t / (1 + t) ^ n = 0 from ?_)).resolve_right hd
    unfold P
    rw [eval_finsetSum, sum_div]
    refine Eq.trans (sum_congr rfl fun j hj => ?_) hz
    rw [eval_mul, eval_C, eval_pow, eval_X, odds_likelihood ht (Nat.le_of_lt_succ (mem_range.mp hj))]
    ring
  have hc := congrArg (fun Q : ℝ[X] => Q.coeff k) he
  have hmem : k ∈ range (n + 1) := mem_range.mpr (Nat.lt_succ_of_le hk)
  have hpos : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  simpa [hmem, hpos] using hc

/-- 两个估计量若在整个开区间有相同的期望，其分组均值必相同。 -/
theorem symmetrize_eq_of_mean_eq (T U : Outcome n → ℝ)
    (h : ∀ p ∈ Set.Ioo (0 : ℝ) 1, mean p T = mean p U) : symmetrize T = symmetrize U := by
  funext x
  apply sub_eq_zero.mp
  apply count_complete (n := n) (fun k => classMean T k - classMean U k) _ _ (successes_le x)
  intro p hp
  change mean p (fun y => symmetrize T y - symmetrize U y) = 0
  rw [mean_sub, mean_symmetrize, mean_symmetrize, h p hp, sub_self]

end Probability.RealValued.Bernoulli
