module

public import Probability.Models.Finite
public import Mathlib.Order.Interval.Set.Defs

@[expose] public section

namespace Probability.RealValued.Testing

variable {Ω Θ : Type*}

/-- 随机化检验在每个样本点给出拒绝原假设的概率。 -/
def Valid (φ : Ω → ℝ) : Prop := ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1

/-- 非随机化检验在每个样本点作出确定的决策。 -/
def Nonrandomized (φ : Ω → ℝ) : Prop := ∀ x, φ x = 0 ∨ φ x = 1

variable [Fintype Ω]

/-- 功效是在指定参数下拒绝原假设的概率。 -/
noncomputable def power (M : FiniteModel Θ Ω) (θ : Θ) (φ : Ω → ℝ) : ℝ :=
  M.expectation θ φ

/-- 第一类错误是在原假设为真时拒绝原假设。 -/
noncomputable def typeIError (M : FiniteModel Θ Ω) (θ₀ : Θ) (φ : Ω → ℝ) : ℝ :=
  power M θ₀ φ

/-- 第二类错误是在备择假设为真时未拒绝原假设。 -/
noncomputable def typeIIError (M : FiniteModel Θ Ω) (θ₁ : Θ) (φ : Ω → ℝ) : ℝ :=
  1 - power M θ₁ φ

/-- 水平不超过 `α` 的检验，其第一类错误概率至多为 `α`。 -/
def HasLevel (M : FiniteModel Θ Ω) (θ₀ : Θ) (α : ℝ) (φ : Ω → ℝ) : Prop :=
  Valid φ ∧ typeIError M θ₀ φ ≤ α

/-- 在指定水平下对简单备择最强。 -/
def IsMostPowerful (M : FiniteModel Θ Ω) (θ₀ θ₁ : Θ) (α : ℝ) (φ : Ω → ℝ) : Prop :=
  HasLevel M θ₀ α φ ∧ ∀ ψ, HasLevel M θ₀ α ψ → power M θ₁ ψ ≤ power M θ₁ φ

end Probability.RealValued.Testing
