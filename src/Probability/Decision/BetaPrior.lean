module

public import Probability.Bernoulli.Experiment
public import Mathlib.Probability.Distributions.Beta

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Probability.RealValued.Bernoulli

variable {a b : ℝ} {n : ℕ}

/-- Beta 密度在开区间之外为零，即使形状参数小于 1 也无需在端点求幂。 -/
theorem betaDensity_nonneg (ha : 0 < a) (hb : 0 < b) (p : ℝ) :
    0 ≤ betaPDFReal a b p := by
  by_cases hp : 0 < p ∧ p < 1
  · exact (betaPDFReal_pos hp.1 hp.2 ha hb).le
  · simp [betaPDFReal, hp]

theorem betaDensity_integral (ha : 0 < a) (hb : 0 < b) :
    (∫ p, betaPDFReal a b p) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (betaDensity_nonneg ha hb))
    (measurable_betaPDFReal a b).aestronglyMeasurable]
  change (∫⁻ p, betaPDF a b p).toReal = 1
  rw [lintegral_betaPDF_eq_one ha hb, ENNReal.toReal_one]

/-- 连续损失在 [0,1] 上有界，所以它与 Beta 密度的乘积可积。 -/
theorem integrable_mul_betaDensity (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun p => f p * betaPDFReal a b p) := by
  have hi : Integrable (betaPDFReal a b) := by
    by_contra h
    exact one_ne_zero ((betaDensity_integral ha hb).symm.trans (integral_undef h))
  obtain ⟨C, hC⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn hf.continuousOn
  refine (hi.const_mul C).mono' (hf.aestronglyMeasurable.mul
    (measurable_betaPDFReal a b).aestronglyMeasurable) (Filter.Eventually.of_forall fun p => ?_)
  by_cases hp : 0 < p ∧ p < 1
  · rw [norm_mul, Real.norm_of_nonneg (betaDensity_nonneg ha hb p)]
    exact mul_le_mul_of_nonneg_right (hC p ⟨hp.1.le, hp.2.le⟩) (betaDensity_nonneg ha hb p)
  · simp [betaPDFReal, hp]

/-- 成功 k 次、失败 l 次的似然把 Beta(a,b) 更新为 Beta(a+k,b+l)。 -/
theorem beta_update (ha : 0 < a) (hb : 0 < b) (k l : ℕ) (p : ℝ) :
    p ^ k * (1 - p) ^ l * betaPDFReal a b p =
      (beta (a + k) (b + l) / beta a b) * betaPDFReal (a + k) (b + l) p := by
  by_cases hp : 0 < p ∧ p < 1
  · have hq := sub_pos.mpr hp.2
    have hpos := beta_pos (show 0 < a + k by positivity) (show 0 < b + l by positivity)
    simp only [betaPDFReal, ite_eq_left hp, show a + k - 1 = a - 1 + k by ring,
      show b + l - 1 = b - 1 + l by ring, Real.rpow_add hp.1, Real.rpow_add hq, Real.rpow_natCast]
    field_simp [hpos.ne', (beta_pos ha hb).ne']
  · simp [betaPDFReal, hp]

private theorem beta_step (ha : 0 < a) (hb : 0 < b) :
    beta (a + 1) b = a / (a + b) * beta a b := by
  unfold beta
  rw [show a + 1 + b = a + b + 1 by ring, Real.Gamma_add_one ha.ne',
    Real.Gamma_add_one (add_pos ha hb).ne', div_mul_div_comm, mul_assoc]

/-- 直接积分得出 Beta(a,b) 的均值。 -/
theorem beta_first_moment (ha : 0 < a) (hb : 0 < b) :
    (∫ p, p * betaPDFReal a b p) = a / (a + b) := by
  have he (p : ℝ) : p * betaPDFReal a b p =
      a / (a + b) * betaPDFReal (a + 1) b p := by
    simpa only [pow_one, pow_zero, mul_one, Nat.cast_one, Nat.cast_zero, add_zero,
      beta_step ha hb, mul_div_cancel_right₀ _ (beta_pos ha hb).ne'] using beta_update ha hb 1 0 p
  simp_rw [he]
  rw [integral_const_mul, betaDensity_integral (by positivity) hb, mul_one]

/-- 对称 Beta(a,a) 先验下，观测序列 x 的边际概率。 -/
noncomputable def priorWeight (a : ℝ) (x : Outcome n) : ℝ :=
  beta (a + successes x) (a + (n - successes x : ℕ)) / beta a a

theorem priorWeight_pos (ha : 0 < a) (x : Outcome n) : 0 < priorWeight a x :=
  div_pos (beta_pos (by positivity) (by positivity)) (beta_pos ha ha)

/-- 对称先验下，给定 x 后的后验均值。 -/
noncomputable def posteriorMean (a : ℝ) (x : Outcome n) : ℝ :=
  ((successes x : ℝ) + a) / (n + 2 * a)

theorem posterior_mass (ha : 0 < a) (x : Outcome n) :
    (∫ p, mass p x * betaPDFReal a a p) = priorWeight a x := by
  simp_rw [mass, bernoulliLikelihood, beta_update ha ha]
  rw [integral_const_mul, betaDensity_integral (by positivity) (by positivity), mul_one]
  rfl

theorem posterior_first_moment (ha : 0 < a) (x : Outcome n) :
    (∫ p, p * (mass p x * betaPDFReal a a p)) = posteriorMean a x * priorWeight a x := by
  have he (p : ℝ) : p * (mass p x * betaPDFReal a a p) =
      priorWeight a x * (p * betaPDFReal (a + successes x) (a + (n - successes x : ℕ)) p) := by
    rw [mass, bernoulliLikelihood, beta_update ha ha, mul_left_comm]
    rfl
  simp_rw [he]
  rw [integral_const_mul, beta_first_moment (by positivity) (by positivity),
    Nat.cast_sub (successes_le x), mul_comm, posteriorMean]
  ring_nf

end Probability.RealValued.Bernoulli
