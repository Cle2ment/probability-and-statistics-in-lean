module

public import Probability.Bernoulli.Likelihood
import Mathlib.Data.Nat.Choose.Sum

public section

open Finset

namespace Probability.RealValued.Bernoulli

/-- 用组合数比值加权二项分布的各项，得到参数的 r 次幂。
少于 r 次成功的项为零；其余项约去公共组合数后，按二项式定理求和。 -/
theorem binomial_factorial_moment {n r : ℕ} (hr : r ≤ n) (p : ℝ) :
    (∑ k ∈ range (n + 1), (n.choose k : ℝ) * bernoulliLikelihood n k p *
      ((k.choose r : ℝ) / n.choose r)) = p ^ r := by
  let f (k : ℕ) : ℝ :=
    (n.choose k : ℝ) * bernoulliLikelihood n k p * ((k.choose r : ℝ) / n.choose r)
  change (∑ k ∈ range (n + 1), f k) = _
  have hn : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
  have hzero : (∑ k ∈ range r, f k) = 0 := by
    apply sum_eq_zero
    intro k hk
    simp [f, Nat.choose_eq_zero_of_lt (mem_range.mp hk)]
  have hshift (j : ℕ) :
      f (r + j) = p ^ r * (p ^ j * (1 - p) ^ (n - r - j) * (n - r).choose j) := by
    have hchoose :
        (n.choose (r + j) : ℝ) * ((r + j).choose r : ℝ) =
          (n.choose r : ℝ) * ((n - r).choose j : ℝ) := by
      have h := Nat.choose_mul (n := n) (k := r + j) (s := r) (by omega)
      rw [show r + j - r = j by omega] at h
      exact_mod_cast h
    have hratio :
        (n.choose (r + j) : ℝ) * (((r + j).choose r : ℝ) / n.choose r) =
          ((n - r).choose j : ℝ) := by
      rw [← mul_div_assoc, hchoose, mul_comm (n.choose r : ℝ), mul_div_cancel_right₀ _ hn]
    calc
      f (r + j) =
          ((n.choose (r + j) : ℝ) * (((r + j).choose r : ℝ) / n.choose r)) *
            bernoulliLikelihood n (r + j) p := by
        unfold f
        ring
      _ = _ := by
        rw [hratio, bernoulliLikelihood, pow_add, show n - (r + j) = n - r - j by omega]
        ring
  rw [show n + 1 = r + (n - r + 1) by omega, sum_range_add, hzero, zero_add]
  simp_rw [hshift]
  rw [← mul_sum, ← add_pow, show p + (1 - p) = 1 by ring, one_pow, mul_one]

end Probability.RealValued.Bernoulli
