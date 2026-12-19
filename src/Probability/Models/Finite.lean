module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

@[expose] public section

open Finset

namespace Probability.RealValued

/-- 参数空间不必有限。允许不同参数有不同的支撑集。 -/
structure FiniteModel (Θ Ω : Type*) [Fintype Ω] where
  weight : Θ → Ω → ℝ
  nonneg : ∀ θ x, 0 ≤ weight θ x
  total : ∀ θ, ∑ x, weight θ x = 1

namespace FiniteModel

variable {Θ Ω : Type*} [Fintype Ω] (M : FiniteModel Θ Ω)

noncomputable def expectation (θ : Θ) (T : Ω → ℝ) : ℝ :=
  ∑ x, M.weight θ x * T x

noncomputable def loss (θ : Θ) (T : Ω → ℝ) (c : ℝ) : ℝ :=
  M.expectation θ fun x => (T x - c) ^ 2

end FiniteModel
end Probability.RealValued
