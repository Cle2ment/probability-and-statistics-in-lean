module

public import Probability.Sufficiency.Conditional
public import Probability.Decision.Risk

@[expose] public section

open Finset

namespace Probability.RealValued.Bernoulli

variable {n : ℕ} {p : ℝ} {T : Outcome n → ℝ} {g : ℝ → ℝ}

/-- 同一个估计规则在整个参数开区间上无偏估计目标函数 g。 -/
def UnbiasedFor (g : ℝ → ℝ) (T : Outcome n → ℝ) : Prop :=
  ∀ p ∈ Set.Ioo (0 : ℝ) 1, mean p T = g p

theorem unbiasedFor_id (T : Outcome n → ℝ) : UnbiasedFor id T ↔ Unbiased T := Iff.rfl

theorem UnbiasedFor.symmetrized (h : UnbiasedFor g T) : UnbiasedFor g (symmetrize T) :=
  fun p hp => (mean_symmetrize p T).trans (h p hp)

/-- 分组残差与成功次数的任意函数正交。 -/
theorem residual_orthogonal (p : ℝ) (T : Outcome n → ℝ) (f : ℕ → ℝ) :
    mean p (fun x => (T x - symmetrize T x) * f (successes x)) = 0 := by
  rw [mean, sum_by_successes]
  refine sum_eq_zero fun k hk => ?_
  calc
    _ = ∑ x ∈ countClass n k, bernoulliLikelihood n k p * ((T x - classMean T k) * f k) := by
      refine sum_congr rfl fun x hx => ?_
      simp only [mass, symmetrize, (mem_countClass x k).mp hx]
    _ = 0 := by
      rw [← mul_sum, ← sum_mul, class_residual_sum T (Nat.le_of_lt_succ (mem_range.mp hk)),
        zero_mul, mul_zero]

/-- 对任意中心 c 都有精确的平方损失分解，无需假设无偏。 -/
theorem squared_error_gap (p c : ℝ) (T : Outcome n → ℝ) :
    mean p (fun x => (T x - c) ^ 2) - mean p (fun x => (symmetrize T x - c) ^ 2) =
      mean p (fun x => (T x - symmetrize T x) ^ 2) := by
  have h := residual_orthogonal p T (fun k => 2 * (classMean T k - c))
  have he (x : Outcome n) :
      (T x - c) ^ 2 - (symmetrize T x - c) ^ 2 - (T x - symmetrize T x) ^ 2 =
        (T x - symmetrize T x) * (2 * (classMean T (successes x) - c)) := by
    unfold symmetrize
    ring
  apply sub_eq_zero.mp
  rw [← mean_sub, ← mean_sub]
  simp_rw [he]
  exact h

theorem risk_gap (p : ℝ) (T : Outcome n → ℝ) :
    risk p T - risk p (symmetrize T) = mean p (fun x => (T x - symmetrize T x) ^ 2) :=
  squared_error_gap p p T

theorem variance_gap (p : ℝ) (T : Outcome n → ℝ) :
    estimatorVariance p T - estimatorVariance p (symmetrize T) =
      mean p (fun x => (T x - symmetrize T x) ^ 2) := by
  unfold estimatorVariance
  rw [mean_symmetrize]
  exact squared_error_gap p (mean p T) T

/-- 内部参数下，每一份样本都有正概率，故均方距离为零等价于逐点相等。 -/
theorem mean_sq_sub_eq_zero_iff (hp : p ∈ Set.Ioo (0 : ℝ) 1) (T U : Outcome n → ℝ) :
    mean p (fun x => (T x - U x) ^ 2) = 0 ↔ T = U := by
  constructor
  · intro h
    have hn (x : Outcome n) (_ : x ∈ univ) : 0 ≤ mass p x * (T x - U x) ^ 2 :=
      mul_nonneg (mass_pos hp x).le (sq_nonneg _)
    funext x
    have hx := (sum_eq_zero_iff_of_nonneg hn).mp h x (mem_univ x)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left (mass_pos hp x).ne'))
  · rintro rfl
    simp [mean]

private theorem residual_nonneg (hp : p ∈ Set.Icc (0 : ℝ) 1) (T : Outcome n → ℝ) :
    0 ≤ mean p (fun x => (T x - symmetrize T x) ^ 2) := by
  refine sum_nonneg fun x _ => mul_nonneg ?_ (sq_nonneg _)
  exact mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _)

/-- Rao–Blackwell 风险不等式在两个端点也成立。 -/
theorem raoBlackwell_risk (hp : p ∈ Set.Icc (0 : ℝ) 1) (T : Outcome n → ℝ) :
    risk p (symmetrize T) ≤ risk p T := by
  rw [← sub_nonneg, risk_gap]
  exact residual_nonneg hp T

theorem raoBlackwell_variance (hp : p ∈ Set.Icc (0 : ℝ) 1) (T : Outcome n → ℝ) :
    estimatorVariance p (symmetrize T) ≤ estimatorVariance p T := by
  rw [← sub_nonneg, variance_gap]
  exact residual_nonneg hp T

theorem raoBlackwell_eq_iff (hp : p ∈ Set.Ioo (0 : ℝ) 1) (T : Outcome n → ℝ) :
    risk p T = risk p (symmetrize T) ↔ T = symmetrize T := by
  rw [← sub_eq_zero, risk_gap, mean_sq_sub_eq_zero_iff hp]

end Probability.RealValued.Bernoulli
