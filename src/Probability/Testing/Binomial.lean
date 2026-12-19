module

public import Probability.Testing.Order
public import Probability.Bernoulli.Binomial

@[expose] public section

namespace Probability.RealValued.Bernoulli

/-- 参数取闭区间，退化分布也属于模型。 -/
noncomputable def experiment (n : ℕ) : FiniteModel (Set.Icc (0 : ℝ) 1) (Outcome n) where
  weight p := mass p
  nonneg p _ := mul_nonneg (pow_nonneg p.property.1 _)
    (pow_nonneg (sub_nonneg.mpr p.property.2) _)
  total p := mass_sum n p

/-- 比较成功次数不同时的似然。约去公共幂会漏掉端点，故将公共因子保留下来。 -/
theorem count_monotoneRatio (n : ℕ) : Testing.MonotoneRatio (experiment n) successes := by
  intro p q hpq x y hxy
  let i := successes x
  let j := successes y
  let d := j - i
  have h₁ : j = i + d := (Nat.add_sub_of_le hxy).symm
  have h₂ : n - i = n - j + d := by
    have := successes_le y
    unfold d j i
    omega
  have hp := p.property
  have hq := q.property
  have h : (p : ℝ) * (1 - q) ≤ (1 - p) * (q : ℝ) := by
    change (p : ℝ) ≤ q at hpq
    linarith
  have hk := pow_le_pow_left₀ (mul_nonneg hp.1 (sub_nonneg.mpr hq.2)) h d
  have ha : 0 ≤ (p : ℝ)^i * (1 - (p : ℝ))^(n-j) * (q : ℝ)^i * (1 - (q : ℝ))^(n-j) :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hp.1 _)
      (pow_nonneg (sub_nonneg.mpr hp.2) _)) (pow_nonneg hq.1 _))
      (pow_nonneg (sub_nonneg.mpr hq.2) _)
  have hc := mul_le_mul_of_nonneg_left hk ha
  rw [mul_pow, mul_pow] at hc
  change bernoulliLikelihood n j p * bernoulliLikelihood n i q ≤
    bernoulliLikelihood n i p * bernoulliLikelihood n j q
  unfold bernoulliLikelihood
  rw [h₂, show (p : ℝ)^j = (p : ℝ)^i * (p : ℝ)^d by rw [h₁, pow_add],
    show (q : ℝ)^j = (q : ℝ)^i * (q : ℝ)^d by rw [h₁, pow_add], pow_add, pow_add]
  linarith only [hc]

theorem mean_count_mono {n : ℕ} {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hpq : p ≤ q) (f : ℕ → ℝ) (hf : Monotone f) :
    mean p (fun x : Outcome n => f (successes x)) ≤
      mean q (fun x : Outcome n => f (successes x)) :=
  (count_monotoneRatio n).expectation_mono
    (p := ⟨p, hp⟩) (q := ⟨q, hq⟩) hpq f hf

end Probability.RealValued.Bernoulli
