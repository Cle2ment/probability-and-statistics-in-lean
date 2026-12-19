module

public import Probability.Decision.BayesRisk

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Probability.RealValued.Bernoulli

variable {n : ℕ} {a p : ℝ}

/-- 固定估计规则后，在整个闭参数区间上取最坏风险。 -/
noncomputable def worstRisk (T : Outcome n → ℝ) : ℝ :=
  sSup ((fun p => risk p T) '' Set.Icc (0 : ℝ) 1)

/-- 风险连续，最坏情形确实能在某个参数处达到。 -/
theorem worstRisk_attained (T : Outcome n → ℝ) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1, risk p T = worstRisk T ∧
      ∀ q ∈ Set.Icc (0 : ℝ) 1, risk q T ≤ risk p T := by
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr zero_le_one) (risk_continuous T).continuousOn
  have hg : IsGreatest ((fun q => risk q T) '' Set.Icc (0 : ℝ) 1) (risk p T) := by
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hmax hq
  exact ⟨p, hp, hg.csSup_eq.symm, fun _ hq => hmax hq⟩

theorem risk_le_worstRisk (T : Outcome n → ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    risk p T ≤ worstRisk T := by
  obtain ⟨q, _, he, hmax⟩ := worstRisk_attained T
  exact (hmax p hp).trans_eq he

/-- 任意对称 Beta 先验下，平均风险不超过最坏风险。 -/
theorem bayesRisk_le_worstRisk (ha : 0 < a) (T : Outcome n → ℝ) :
    bayesRisk a T ≤ worstRisk T := by
  calc
    _ ≤ ∫ p, worstRisk T * betaPDFReal a a p := by
      refine integral_mono (integrable_mul_betaDensity ha ha (risk_continuous T))
        (integrable_mul_betaDensity ha ha continuous_const) fun p => ?_
      by_cases hp : 0 < p ∧ p < 1
      · exact mul_le_mul_of_nonneg_right (risk_le_worstRisk T ⟨hp.1.le, hp.2.le⟩)
          (betaDensity_nonneg ha ha p)
      · simp [betaPDFReal, hp]
    _ = _ := by rw [integral_const_mul, betaDensity_integral ha ha, mul_one]

/-- 选择 a = √n/2 时，后验均值正是具有恒定风险的收缩估计。 -/
theorem posteriorMean_eq_shrink (n : ℕ) :
    (posteriorMean (Real.sqrt n / 2) : Outcome n → ℝ) = shrink := by
  funext x
  rw [posteriorMean, shrink, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem shrink_bayesRisk (hn : 0 < n) (ha : 0 < a) :
    bayesRisk a (shrink : Outcome n → ℝ) = minimaxValue n := by
  have he (p : ℝ) : risk p (shrink : Outcome n → ℝ) * betaPDFReal a a p =
      minimaxValue n * betaPDFReal a a p := by
    by_cases hp : 0 < p ∧ p < 1
    · rw [shrink_risk hn ⟨hp.1.le, hp.2.le⟩]
    · simp [betaPDFReal, hp]
  unfold bayesRisk
  simp_rw [he]
  rw [integral_const_mul, betaDensity_integral ha ha, mul_one]

/-- 不要求无偏：用最不利先验的平均风险给所有估计量的最坏风险定下界。 -/
theorem minimax_lower_bound (hn : 0 < n) (T : Outcome n → ℝ) :
    minimaxValue n ≤ worstRisk T := by
  have ha : 0 < Real.sqrt n / 2 := by positivity
  have h := bayesRisk_min ha T
  rw [posteriorMean_eq_shrink, shrink_bayesRisk hn ha] at h
  exact h.trans (bayesRisk_le_worstRisk ha T)

theorem shrink_worstRisk (hn : 0 < n) :
    worstRisk (shrink : Outcome n → ℝ) = minimaxValue n := by
  obtain ⟨p, hp, he, _⟩ := worstRisk_attained (shrink : Outcome n → ℝ)
  exact he.symm.trans (shrink_risk hn hp)

/-- 在所有使用完整有序样本的实值估计量中，收缩估计唯一达到极小极大值。 -/
theorem minimax_iff (hn : 0 < n) (T : Outcome n → ℝ) :
    worstRisk T = minimaxValue n ↔ T = shrink := by
  constructor
  · intro he
    have ha : 0 < Real.sqrt n / 2 := by positivity
    have h := bayesRisk_le_worstRisk ha T
    rw [he, ← shrink_bayesRisk hn ha, ← posteriorMean_eq_shrink n] at h
    exact ((bayesRisk_eq_iff ha T).mp (le_antisymm h (bayesRisk_min ha T))).trans
      (posteriorMean_eq_shrink n)
  · rintro rfl
    exact shrink_worstRisk hn

/-- 平方损失下的极小极大值：先取参数上的上确界，再对所有估计量取下确界。 -/
theorem minimax_eq (hn : 0 < n) :
    (⨅ T : Outcome n → ℝ, worstRisk T) = 1 / (4 * (Real.sqrt n + 1) ^ 2) := by
  have h : IsLeast (Set.range (worstRisk (n := n))) (minimaxValue n) := by
    refine ⟨⟨shrink, shrink_worstRisk hn⟩, ?_⟩
    rintro _ ⟨T, rfl⟩
    exact minimax_lower_bound hn T
  exact h.csInf_eq

/-- 成功频率的最坏风险在 p = 1/2 达到。 -/
theorem frequency_worstRisk (hn : 0 < n) :
    worstRisk (frequency : Outcome n → ℝ) = 1 / (4 * n : ℝ) := by
  obtain ⟨q, hq, he, _⟩ := worstRisk_attained (frequency : Outcome n → ℝ)
  have hm : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have h := risk_le_worstRisk (frequency : Outcome n → ℝ) hm
  rw [frequency_risk hn hm] at h
  rw [← he, frequency_risk hn hq] at h ⊢
  have hu := div_le_div_of_nonneg_right (show q * (1 - q) ≤ 1 / 2 * (1 - 1 / 2) by
    nlinarith [sq_nonneg (q - 1 / 2)]) (Nat.cast_nonneg (α := ℝ) n)
  rw [le_antisymm hu h]
  ring

theorem shrink_strictly_better_worstRisk (hn : 0 < n) :
    worstRisk (shrink : Outcome n → ℝ) < worstRisk (frequency : Outcome n → ℝ) := by
  rw [shrink_worstRisk hn, frequency_worstRisk hn, minimaxValue]
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), Real.sqrt_nonneg (n : ℝ)]

end Probability.RealValued.Bernoulli
