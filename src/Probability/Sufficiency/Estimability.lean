module

public import Probability.Sufficiency.Examples
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

open Polynomial Finset

namespace Probability.RealValued.Bernoulli

variable {n : ℕ} {g : ℝ → ℝ}

/-- 固定样本量的无偏可估性。参数范围与 UnbiasedFor 相同。 -/
def Estimable (n : ℕ) (g : ℝ → ℝ) : Prop :=
  ∃ T : Outcome n → ℝ, UnbiasedFor g T

/-- 有序样本的概率质量是次数至多为 n 的多项式。 -/
private noncomputable def likelihoodPoly (x : Outcome n) : ℝ[X] :=
  X ^ successes x * (1 - X) ^ (n - successes x)

private theorem likelihoodPoly_degree (x : Outcome n) : (likelihoodPoly x).natDegree ≤ n := by
  have h : (1 - X : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  unfold likelihoodPoly
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X_pow]
  calc
    _ ≤ successes x + (n - successes x) * 1 :=
      Nat.add_le_add_left (natDegree_pow_le.trans (Nat.mul_le_mul_left _ h)) _
    _ = n := by rw [mul_one, Nat.add_sub_of_le (successes_le x)]

/-- 对任何基于完整样本的规则，期望都是次数至多为 n 的多项式。 -/
theorem mean_is_polynomial (T : Outcome n → ℝ) :
    ∃ P : ℝ[X], P.natDegree ≤ n ∧ ∀ p : ℝ, P.eval p = mean p T := by
  refine ⟨∑ x, C (T x) * likelihoodPoly x, ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun x _ =>
      (natDegree_C_mul_le _ _).trans (likelihoodPoly_degree x)
  · intro p
    rw [eval_finsetSum, mean]
    refine sum_congr rfl fun x _ => ?_
    simp only [likelihoodPoly, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one,
      mass, bernoulliLikelihood]
    ring

/-- 用各次幂的最优估计量，按多项式系数作线性组合。 -/
noncomputable def polynomialEstimate (P : ℝ[X]) (x : Outcome n) : ℝ :=
  ∑ r ∈ range (n + 1), P.coeff r * powerEstimate r x

theorem mean_polynomialEstimate {P : ℝ[X]} (hd : P.natDegree ≤ n) (p : ℝ) :
    mean p (polynomialEstimate P : Outcome n → ℝ) = P.eval p := by
  calc
    _ = ∑ r ∈ range (n + 1), P.coeff r * mean p (powerEstimate r : Outcome n → ℝ) := by
      unfold mean polynomialEstimate
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = ∑ r ∈ range (n + 1), P.coeff r * p ^ r := by
      refine sum_congr rfl fun r hr => ?_
      rw [mean_powerEstimate (Nat.le_of_lt_succ (mem_range.mp hr))]
    _ = P.eval p := by
      conv_rhs => rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)]
      simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

theorem polynomial_umvu {P : ℝ[X]} (hd : P.natDegree ≤ n) :
    IsUMVU (fun p => P.eval p) (polynomialEstimate P : Outcome n → ℝ) :=
  umvu_of_count (fun k => ∑ r ∈ range (n + 1), P.coeff r * ((k.choose r : ℝ) / n.choose r))
    fun p _ => mean_polynomialEstimate hd p

/-- 只要求目标在参数区间上与多项式一致，不限制区间外如何定义。 -/
theorem estimable_iff (n : ℕ) (g : ℝ → ℝ) :
    Estimable n g ↔ ∃ P : ℝ[X], P.natDegree ≤ n ∧ ∀ p ∈ Set.Ioo (0 : ℝ) 1, P.eval p = g p := by
  constructor
  · rintro ⟨T, hT⟩
    obtain ⟨P, hd, he⟩ := mean_is_polynomial T
    exact ⟨P, hd, fun p hp => (he p).trans (hT p hp)⟩
  · rintro ⟨P, hd, he⟩
    exact ⟨polynomialEstimate P, fun p hp => (mean_polynomialEstimate hd p).trans (he p hp)⟩

/-- 多项式本身的次数就是无偏估计所需的最小样本量。 -/
theorem polynomial_estimable_iff (n : ℕ) (P : ℝ[X]) :
    Estimable n (fun p => P.eval p) ↔ P.natDegree ≤ n := by
  rw [estimable_iff]
  constructor
  · rintro ⟨Q, hd, he⟩
    have h : Q = P := Q.eq_of_infinite_eval_eq P ((Set.Ioo_infinite zero_lt_one).mono he)
    exact h ▸ hd
  · exact fun hd => ⟨P, hd, fun _ _ => rfl⟩

theorem power_estimable_iff (n r : ℕ) : Estimable n (fun p => p ^ r) ↔ r ≤ n := by
  simpa only [eval_pow, eval_X, natDegree_X_pow] using polynomial_estimable_iff n (X ^ r)

end Probability.RealValued.Bernoulli
