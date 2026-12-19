module

public import Probability.Models.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace Probability.RealValued.Testing

variable {Ω Θ : Type*} [Fintype Ω] [Preorder Θ] (M : FiniteModel Θ Ω) (S : Ω → ℕ)

/-- 用交叉乘积表达似然比的单调性，无须在零质量的样本上作除法。 -/
def MonotoneRatio : Prop :=
  ∀ ⦃p q : Θ⦄, p ≤ q → ∀ ⦃x y : Ω⦄, S x ≤ S y →
    M.weight p y * M.weight q x ≤ M.weight p x * M.weight q y

variable {M S}

/-- 将两份独立样本按相反顺序配对，递增函数的期望差就写成非负项之和。 -/
theorem MonotoneRatio.expectation_mono (h : MonotoneRatio M S)
    {p q : Θ} (hpq : p ≤ q) (f : ℕ → ℝ) (hf : Monotone f) :
    M.expectation p (fun x => f (S x)) ≤ M.expectation q (fun x => f (S x)) := by
  let d (x y : Ω) := M.weight p x * M.weight q y * (f (S y) - f (S x))
  have pair (x y : Ω) (hxy : S x ≤ S y) : 0 ≤ d x y + d y x := by
    have hpos := mul_nonneg (sub_nonneg.mpr (h hpq hxy)) (sub_nonneg.mpr (hf hxy))
    unfold d
    linarith only [hpos]
  have hn : 0 ≤ ∑ x, ∑ y, (d x y + d y x) := by
    refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
    rcases le_total (S x) (S y) with hxy | hyx
    · exact pair x y hxy
    · rw [add_comm]; exact pair y x hyx
  simp only [sum_add_distrib] at hn
  rw [sum_comm (f := fun x y => d y x)] at hn
  have hd : 0 ≤ ∑ x, ∑ y, d x y := by linarith only [hn]
  have he (x : Ω) : ∑ y, d x y =
      M.weight p x * (M.expectation q (fun y => f (S y)) - f (S x)) := by
    simp only [d, FiniteModel.expectation, mul_assoc, ← mul_sum, mul_sub,
      sum_sub_distrib, ← sum_mul, M.total, one_mul]
  simp_rw [he, mul_sub, sum_sub_distrib, ← sum_mul, M.total, one_mul] at hd
  exact sub_nonneg.mp hd

end Probability.RealValued.Testing
