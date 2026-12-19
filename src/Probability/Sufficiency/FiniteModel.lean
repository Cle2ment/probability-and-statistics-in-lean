module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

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

/-- R 表示哪些样本需要给出相同输出。例如同一统计量取值相同，或只相差一次交换。
不要求 R 自身为等价关系，因为等式会自动传递到其等价闭包。 -/
def Respects (R : Ω → Ω → Prop) (T : Ω → ℝ) : Prop :=
  ∀ x y, R x y → T x = T y

/-- 充分性的条件期望表述：同一个分组规则 U 对每个参数都使组内残差正交。 -/
def Projection (R : Ω → Ω → Prop) (T U : Ω → ℝ) : Prop :=
  Respects R U ∧ ∀ θ f, Respects R f →
    M.expectation θ (fun x => (T x - U x) * f x) = 0

def Sufficient (R : Ω → Ω → Prop) : Prop :=
  ∀ T, ∃ U, M.Projection R T U

/-- 逐点完备性：分组规则由其在整个参数族上的期望唯一决定。 -/
def Complete (R : Ω → Ω → Prop) : Prop :=
  ∀ T U, Respects R T → Respects R U →
    (∀ θ, M.expectation θ T = M.expectation θ U) → T = U

variable {M} {R : Ω → Ω → Prop} {T U : Ω → ℝ}

theorem Projection.preserves (h : M.Projection R T U) (θ : Θ) :
    M.expectation θ T = M.expectation θ U := by
  have hz := h.2 θ (fun _ => 1) (fun _ _ _ => rfl)
  simp only [expectation, mul_one, mul_sub, sum_sub_distrib] at hz
  exact sub_eq_zero.mp hz

/-- 对任意参数及目标值成立的勾股恒等式。 -/
theorem Projection.gap (h : M.Projection R T U) (θ : Θ) (c : ℝ) :
    M.loss θ T c - M.loss θ U c = M.loss θ (fun x => T x - U x) 0 := by
  have hz := h.2 θ (fun x => 2 * (U x - c)) (by
    intro x y hxy
    exact congrArg (fun z => 2 * (z - c)) (h.1 x y hxy))
  apply sub_eq_zero.mp
  unfold loss expectation
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  exact Eq.trans (sum_congr rfl (fun x _ => by dsimp; ring)) hz

theorem Projection.raoBlackwell (h : M.Projection R T U) (θ : Θ) (c : ℝ) :
    M.loss θ U c ≤ M.loss θ T c := by
  rw [← sub_nonneg, h.gap]
  exact sum_nonneg fun x _ => mul_nonneg (M.nonneg θ x) (sq_nonneg _)

/-- 在任意有限样本模型中，完备充分分组上的无偏估计不会比其他无偏估计的方差大。
共同的期望取作损失中心，所以两边正是各自的方差。 -/
theorem lehmannScheffe (hs : M.Sufficient R) (hc : M.Complete R) (hu : Respects R U)
    (he : ∀ θ, M.expectation θ T = M.expectation θ U) (θ : Θ) :
    M.loss θ U (M.expectation θ U) ≤ M.loss θ T (M.expectation θ T) := by
  obtain ⟨V, hv⟩ := hs T
  have hVU := hc V U hv.1 hu fun q => (hv.preserves q).symm.trans (he q)
  rw [he θ, ← hVU]
  exact hv.raoBlackwell θ _

end FiniteModel
end Probability.RealValued
