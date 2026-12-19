module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

public section

open Polynomial

namespace Probability.RealValued.Bernoulli

private theorem eq_of_eval_eq_on_unit_interval {P Q : ℝ[X]}
    (h : ∀ p ∈ Set.Ioo (0 : ℝ) 1, P.eval p = Q.eval p) : P = Q :=
  P.eq_of_infinite_eval_eq Q ((Set.Ioo_infinite (zero_lt_one : (0 : ℝ) < 1)).mono h)

/-- 若多项式在 `(0, 1)` 上等于平方根，其平方就恒等于一次多项式，次数矛盾。 -/
theorem sqrt_not_polynomial (P : ℝ[X]) : ¬ ∀ p ∈ Set.Ioo (0 : ℝ) 1, P.eval p = Real.sqrt p := by
  intro h
  have hsq : P ^ 2 = X := by
    apply eq_of_eval_eq_on_unit_interval
    intro p hp
    rw [eval_pow, eval_X, h p hp, Real.sq_sqrt hp.1.le]
  have hdeg : 2 * P.natDegree = 1 := by
    simpa only [Polynomial.natDegree_pow, natDegree_X] using congrArg natDegree hsq
  omega

/-- 若多项式在 `(0, 1)` 上等于对数，求导得到 `X * P.derivative = 1`，在零处矛盾。 -/
theorem log_not_polynomial (P : ℝ[X]) : ¬ ∀ p ∈ Set.Ioo (0 : ℝ) 1, P.eval p = Real.log p := by
  intro h
  have hpoly : X * P.derivative = 1 := by
    apply eq_of_eval_eq_on_unit_interval
    intro p hp
    have hd : HasDerivAt (fun q => P.eval q) p⁻¹ p := by
      apply (Real.hasDerivAt_log hp.1.ne').congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq
      exact h q hq
    rw [eval_mul, eval_X, eval_one, (P.hasDerivAt p).unique hd, mul_inv_cancel₀ hp.1.ne']
  have hz := congrArg (fun Q : ℝ[X] => Q.eval 0) hpoly
  simp at hz

/-- 若多项式在 `(0, 1)` 上等于指数函数，则与其导数恒等，只能为零，违反指数的正性。 -/
theorem exp_not_polynomial (P : ℝ[X]) : ¬ ∀ p ∈ Set.Ioo (0 : ℝ) 1, P.eval p = Real.exp p := by
  intro h
  have hpoly : P.derivative = P := by
    apply eq_of_eval_eq_on_unit_interval
    intro p hp
    have hd : HasDerivAt (fun q => P.eval q) (Real.exp p) p := by
      apply (Real.hasDerivAt_exp p).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq
      exact h q hq
    exact ((P.hasDerivAt p).unique hd).trans (h p hp).symm
  by_cases hdeg : P.natDegree = 0
  · have hzero : P = 0 := hpoly.symm.trans (derivative_of_natDegree_zero hdeg)
    obtain ⟨p, hp⟩ := exists_between (zero_lt_one : (0 : ℝ) < 1)
    have heval := h p hp
    rw [hzero, eval_zero] at heval
    exact (Real.exp_pos p).ne' heval.symm
  · have hlt := natDegree_derivative_lt hdeg
    rw [hpoly] at hlt
    exact (lt_irrefl _ hlt)

end Probability.RealValued.Bernoulli
