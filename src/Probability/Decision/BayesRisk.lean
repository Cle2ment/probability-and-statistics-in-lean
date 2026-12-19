module

public import Probability.Decision.Risk
public import Probability.Decision.BetaPrior

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Probability.RealValued.Bernoulli

variable {n : ℕ} {a : ℝ}

/-- 在对称 Beta(a,a) 先验下平均平方损失风险。 -/
noncomputable def bayesRisk (a : ℝ) (T : Outcome n → ℝ) : ℝ :=
  ∫ p, risk p T * betaPDFReal a a p

private theorem mass_continuous (x : Outcome n) : Continuous (fun p => mass p x) := by
  unfold mass bernoulliLikelihood
  fun_prop

/-- 固定一份观测，后验均值的加权残差积分为零。 -/
private theorem centered_integral (ha : 0 < a) (x : Outcome n) :
    (∫ p, (posteriorMean a x - p) * (mass p x * betaPDFReal a a p)) = 0 := by
  have hi := integrable_mul_betaDensity ha ha (mass_continuous x)
  have hj : Integrable (fun p => p * (mass p x * betaPDFReal a a p)) := by
    simp_rw [← mul_assoc]
    exact integrable_mul_betaDensity ha ha (continuous_id.mul (mass_continuous x))
  simp_rw [sub_mul]
  rw [integral_sub (hi.const_mul _) hj, integral_const_mul, posterior_mass ha,
    posterior_first_moment ha, sub_self]

/-- 固定样本后展开平方差，线性项由后验均值公式消失。 -/
private theorem integrated_gap (ha : 0 < a) (x : Outcome n) (t : ℝ) :
    (∫ p, ((t - p) ^ 2 - (posteriorMean a x - p) ^ 2) * (mass p x * betaPDFReal a a p)) =
      priorWeight a x * (t - posteriorMean a x) ^ 2 := by
  let q := posteriorMean a x
  let w := fun p => mass p x * betaPDFReal a a p
  have hi : Integrable w := integrable_mul_betaDensity ha ha (mass_continuous x)
  have hj : Integrable (fun p => (q - p) * w p) := by
    unfold w
    simp_rw [← mul_assoc]
    exact integrable_mul_betaDensity ha ha ((continuous_const.sub continuous_id).mul (mass_continuous x))
  have he (p : ℝ) : ((t - p) ^ 2 - (q - p) ^ 2) * w p =
      (t - q) ^ 2 * w p + (2 * (t - q)) * ((q - p) * w p) := by ring
  change (∫ p, ((t - p) ^ 2 - (q - p) ^ 2) * w p) = _
  simp_rw [he]
  rw [integral_add (hi.const_mul _) (hj.const_mul _), integral_const_mul, integral_const_mul]
  unfold w q
  rw [posterior_mass ha, centered_integral ha, mul_zero, add_zero, mul_comm]

/-- 对整个样本空间求和。每个样本的边际概率为正，因此偏离后验均值会严格增加平均风险。 -/
theorem bayesRisk_gap (ha : 0 < a) (T : Outcome n → ℝ) :
    bayesRisk a T - bayesRisk a (posteriorMean a : Outcome n → ℝ) =
      ∑ x, priorWeight a x * (T x - posteriorMean a x) ^ 2 := by
  let g (x : Outcome n) (p : ℝ) :=
    ((T x - p) ^ 2 - (posteriorMean a x - p) ^ 2) * (mass p x * betaPDFReal a a p)
  have hi (x : Outcome n) : Integrable (g x) := by
    unfold g
    simp_rw [← mul_assoc]
    apply integrable_mul_betaDensity ha ha
    exact Continuous.mul (by fun_prop) (mass_continuous x)
  have he (p : ℝ) :
      risk p T * betaPDFReal a a p - risk p (posteriorMean a : Outcome n → ℝ) * betaPDFReal a a p =
        ∑ x, g x p := by
    unfold risk mean
    rw [sum_mul, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold g
    ring
  unfold bayesRisk
  rw [← integral_sub (integrable_mul_betaDensity ha ha (risk_continuous T))
    (integrable_mul_betaDensity ha ha (risk_continuous _))]
  simp_rw [he]
  rw [integral_finsetSum _ (fun x _ => hi x)]
  exact sum_congr rfl fun x _ => integrated_gap ha x (T x)

theorem bayesRisk_min (ha : 0 < a) (T : Outcome n → ℝ) :
    bayesRisk a (posteriorMean a : Outcome n → ℝ) ≤ bayesRisk a T := by
  rw [← sub_nonneg, bayesRisk_gap ha]
  exact sum_nonneg fun x _ => mul_nonneg (priorWeight_pos ha x).le (sq_nonneg _)

theorem bayesRisk_eq_iff (ha : 0 < a) (T : Outcome n → ℝ) :
    bayesRisk a T = bayesRisk a (posteriorMean a : Outcome n → ℝ) ↔ T = posteriorMean a := by
  constructor
  · intro h
    have he := bayesRisk_gap ha T
    rw [h, sub_self] at he
    have hn (x : Outcome n) (_ : x ∈ univ) : 0 ≤ priorWeight a x * (T x - posteriorMean a x) ^ 2 :=
      mul_nonneg (priorWeight_pos ha x).le (sq_nonneg _)
    funext x
    have hx := (sum_eq_zero_iff_of_nonneg hn).mp he.symm x (mem_univ x)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left (priorWeight_pos ha x).ne'))
  · rintro rfl
    rfl

end Probability.RealValued.Bernoulli
