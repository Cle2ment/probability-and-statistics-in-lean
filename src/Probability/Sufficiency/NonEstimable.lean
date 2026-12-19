module

public import Probability.Sufficiency.Estimability
public import Probability.Sufficiency.NonPolynomial

public section

namespace Probability.RealValued.Bernoulli

/-- 即使允许估计规则依赖全部观测顺序，固定有限样本仍无法无偏估计以下目标。 -/
theorem sqrt_not_estimable (n : ℕ) : ¬ Estimable n Real.sqrt := by
  rw [estimable_iff]
  rintro ⟨P, _, he⟩
  exact sqrt_not_polynomial P he

theorem log_not_estimable (n : ℕ) : ¬ Estimable n Real.log := by
  rw [estimable_iff]
  rintro ⟨P, _, he⟩
  exact log_not_polynomial P he

theorem exp_not_estimable (n : ℕ) : ¬ Estimable n Real.exp := by
  rw [estimable_iff]
  rintro ⟨P, _, he⟩
  exact exp_not_polynomial P he

end Probability.RealValued.Bernoulli
