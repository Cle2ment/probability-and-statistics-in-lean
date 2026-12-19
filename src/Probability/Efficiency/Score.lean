module

public import Probability.Bernoulli.Likelihood
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

open Filter
open scoped Topology

namespace Probability.RealValued.Bernoulli

/-- 伯努利样本的得分函数，其中 `k` 是 `n` 次试验中的成功次数。 -/
noncomputable def score (n k : ℕ) (p : ℝ) : ℝ :=
  ((k : ℝ) - n * p) / (p * (1 - p))

variable {n k : ℕ} {p : ℝ}

private theorem likelihood_pos (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 < bernoulliLikelihood n k p :=
  mul_pos (pow_pos hp.1 _) (pow_pos (sub_pos.mpr hp.2) _)

/-- 在开参数区间内，将对数似然展开为两个对数项，求导后通分即得得分。 -/
theorem logLikelihood_hasDerivAt (hk : k ≤ n) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun q => Real.log (bernoulliLikelihood n k q)) (score n k p) p := by
  have hp₀ : p ≠ 0 := hp.1.ne'
  have hp₁ : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have hsub : HasDerivAt (fun q : ℝ => 1 - q) (-1) p :=
    (hasDerivAt_id p).const_sub 1
  have h := ((Real.hasDerivAt_log hp₀).const_mul (k : ℝ)).add
    ((hsub.log hp₁).const_mul ((n - k : ℕ) : ℝ))
  have hscore :
      (k : ℝ) * p⁻¹ + ((n - k : ℕ) : ℝ) * (-1 / (1 - p)) = score n k p := by
    rw [score, Nat.cast_sub hk]
    field_simp [hp₀, hp₁]
    ring
  rw [hscore] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq
  change Real.log (q ^ k * (1 - q) ^ (n - k)) =
    (k : ℝ) * Real.log q + ((n - k : ℕ) : ℝ) * Real.log (1 - q)
  rw [Real.log_mul (pow_ne_zero _ hq.1.ne') (pow_ne_zero _ (sub_pos.mpr hq.2).ne'),
    Real.log_pow, Real.log_pow]

/-- 似然在开参数区间内为正，对其对数取指数并求导，得到似然乘以得分。 -/
theorem likelihood_hasDerivAt (hk : k ≤ n) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (bernoulliLikelihood n k) (bernoulliLikelihood n k p * score n k p) p := by
  have h := (logLikelihood_hasDerivAt hk hp).exp
  rw [Real.exp_log (likelihood_pos hp)] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq
  exact (Real.exp_log (likelihood_pos hq)).symm

end Probability.RealValued.Bernoulli
