module

public import Probability.Limits.RealMoments
public import Mathlib.Probability.IdentDistrib
import Mathlib.Analysis.MeanInequalities

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Probability.RealValued

/-- 前 n 次观测中取值为 1 的次数。 -/
noncomputable def successCount (x : ℕ → ℝ) (n : ℕ) : ℕ :=
  ((range n).filter fun i => x i = 1).card

/-- n 次独立伯努利试验中，指定的有序样本恰有 k 次成功时的似然。
这不是只观察成功次数时的概率，故没有二项式系数。 -/
noncomputable def bernoulliLikelihood (n k : ℕ) (p : ℝ) : ℝ :=
  p ^ k * (1 - p) ^ (n - k)

variable {n k : ℕ} {p : ℝ}

/-- 样本中两种结果都出现时，以经验频率为权重对两个似然比用严格加权均值不等式。 -/
private theorem interior_likelihood_lt (hk : 0 < k) (hkn : k < n)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hne : p ≠ (k : ℝ) / n) :
    bernoulliLikelihood n k p < bernoulliLikelihood n k ((k : ℝ) / n) := by
  let q := (k : ℝ) / n
  have hn : (0 : ℝ) < n := by exact_mod_cast hk.trans hkn
  have hq : 0 < q := by unfold q; positivity
  have hq' : 0 < 1 - q := sub_pos.mpr ((div_lt_one hn).mpr (by exact_mod_cast hkn))
  have ha := div_nonneg hp.1 hq.le
  have hb := div_nonneg (sub_nonneg.mpr hp.2) hq'.le
  have hdiff : p / q ≠ (1 - p) / (1 - q) := by
    intro h
    apply hne
    change p = q
    nlinarith [(div_eq_div_iff hq.ne' hq'.ne').mp h]
  have h := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos hq hq' ha hb
    (by ring)).mpr hdiff
  rw [mul_div_cancel₀ _ hq.ne', mul_div_cancel₀ _ hq'.ne', add_sub_cancel] at h
  have hpow := pow_lt_one₀ (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _))
    h (show n ≠ 0 from (hk.trans hkn).ne')
  have hqn : q * n = k := div_mul_cancel₀ _ hn.ne'
  have hrn : (1 - q) * n = ((n - k : ℕ) : ℝ) := by
    rw [sub_mul, one_mul, hqn, Nat.cast_sub hkn.le]
  rw [mul_pow, ← Real.rpow_mul_natCast ha, ← Real.rpow_mul_natCast hb, hqn, hrn,
    Real.rpow_natCast, Real.rpow_natCast, div_pow p q, div_pow (1 - p) (1 - q),
    div_mul_div_comm] at hpow
  exact (div_lt_one (mul_pos (pow_pos hq _) (pow_pos hq' _))).mp hpow

/-- 在闭参数区间 [0,1] 上，只要样本非空，任何偏离 k/n 的候选值都严格降低似然。 -/
theorem bernoulliLikelihood_lt (hn : 0 < n) (hk : k ≤ n)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hne : p ≠ (k : ℝ) / n) :
    bernoulliLikelihood n k p < bernoulliLikelihood n k ((k : ℝ) / n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Nat.cast_zero, zero_div] at hne
    simpa [bernoulliLikelihood] using
      pow_lt_one₀ (sub_nonneg.mpr hp.2) (sub_lt_self 1 (lt_of_le_of_ne hp.1 hne.symm)) hn.ne'
  rcases hk.eq_or_lt with rfl | hkn
  · rw [div_self hn'] at hne ⊢
    simpa [bernoulliLikelihood] using pow_lt_one₀ hp.1 (lt_of_le_of_ne hp.2 hne) hn.ne'
  exact interior_likelihood_lt (Nat.pos_of_ne_zero hk0) hkn hp hne

variable {Ω : Type*} {X : ℕ → Ω → ℝ}

/-- 对 0/1 样本，解一阶矩方程得到的样本均值就是成功频率。 -/
theorem average_eq_success_frequency (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (h01 : ∀ i < n, X i ω = 0 ∨ X i ω = 1) :
    average X n ω = (successCount (fun i => X i ω) n : ℝ) / n := by
  rw [average_apply]
  congr 1
  calc
    _ = ∑ i ∈ range n, if X i ω = 1 then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rcases h01 i (mem_range.mp hi) with h | h <;> simp [h]
    _ = _ := by simp [successCount]

/-- 可行参数是全局极大似然估计，当且仅当它等于样本均值。 -/
theorem bernoulli_mle_iff (X : ℕ → Ω → ℝ) (hn : 0 < n) (ω : Ω)
    (h01 : ∀ i < n, X i ω = 0 ∨ X i ω = 1) (p : ℝ) :
    (p ∈ Set.Icc (0 : ℝ) 1 ∧
      IsMaxOn (bernoulliLikelihood n (successCount (fun i => X i ω) n)) (Set.Icc 0 1) p) ↔
      p = average X n ω := by
  let k := successCount (fun i => X i ω) n
  have hk : k ≤ n := by
    simpa only [k, successCount, card_range] using card_filter_le (range n) (fun i => X i ω = 1)
  have hq : (k : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hk)⟩
  rw [average_eq_success_frequency X n ω h01]
  constructor
  · rintro ⟨hp, hmax⟩
    by_contra hne
    exact (bernoulliLikelihood_lt hn hk hp hne).not_ge (hmax hq)
  · rintro rfl
    refine ⟨hq, ?_⟩
    intro t ht
    rcases eq_or_ne t ((k : ℝ) / n) with rfl | hne
    · exact le_rfl
    · exact (bernoulliLikelihood_lt hn hk ht hne).le

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- 从相互独立性推导指定 0/1 样本的联合概率，说明上面优化的函数确为似然。 -/
theorem bernoulli_sample_probability (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hi : iIndepFun X μ) (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hp : μ.real {ω | X 0 ω = 1} = p) (x : ℕ → ℝ) (hx : ∀ i < n, x i = 0 ∨ x i = 1) :
    μ.real {ω | ∀ i < n, X i ω = x i} = bernoulliLikelihood n (successCount x n) p := by
  let A (i : ℕ) := {ω | X i ω = x i}
  have he : {ω | ∀ i < n, X i ω = x i} = ⋂ i ∈ range n, A i := by
    ext ω
    simp [A]
  have hprod : μ (⋂ i ∈ range n, A i) = ∏ i ∈ range n, μ (A i) :=
    hi.meas_biInter (fun i _ => ⟨{x i}, measurableSet_singleton _, rfl⟩)
  have hp' (i : ℕ) : μ.real {ω | X i ω = 1} = p :=
    (congrArg ENNReal.toReal ((hd i).measure_mem_eq (measurableSet_singleton 1))).trans hp
  have ha (i : ℕ) (hi' : i ∈ range n) : μ.real (A i) = if x i = 1 then p else 1 - p := by
    rcases hx i (mem_range.mp hi') with hz | ho
    · have hcomp : A i = {ω | X i ω = 1}ᶜ := by
        ext ω
        rcases h01 i ω with h | h <;> simp [A, hz, h]
      have hm : NullMeasurableSet {ω | X i ω = 1} μ :=
        (hd i).aemeasurable_fst.nullMeasurable (measurableSet_singleton 1)
      rw [hcomp, probReal_compl_eq_one_sub₀ hm, hp', hz]
      simp
    · simpa [A, ho] using hp' i
  rw [he, measureReal_def, hprod, ENNReal.toReal_prod]
  change (∏ i ∈ range n, μ.real (A i)) = _
  rw [prod_congr rfl ha, prod_ite, prod_const, prod_const]
  have hc := card_filter_add_card_filter_not (s := range n) (fun i => x i = 1)
  rw [card_range] at hc
  unfold bernoulliLikelihood successCount
  rw [← Nat.eq_sub_of_add_eq' hc]

end Probability.RealValued
