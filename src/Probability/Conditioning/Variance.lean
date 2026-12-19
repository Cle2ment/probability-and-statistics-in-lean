module

public import Probability.Conditioning.Events
public import Probability.Conditioning.Expectation
public import Mathlib.Probability.CondVar
import Mathlib.Tactic.Ring

@[expose] public section

/-! 一般概率空间的全方差公式，显式要求平方可积。 -/

open MeasureTheory ProbabilityTheory

namespace Probability.RealValued

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : MeasurableSpace Ω} {X : Ω → ℝ}

/-- 全方差由平均组内方差和条件均值的方差组成。 -/
theorem totalVariance (hm : m ≤ mΩ) (hX : MemLp X 2 μ) :
    Var[X; μ] = μ[Var[X; μ | m]] + Var[μ[X | m]; μ] :=
  (integral_condVar_add_variance_condExp hm hX).symm

/-- 当已有信息决定变量时，条件方差几乎处处为零。 -/
theorem conditionalVariance_of_known (hm : m ≤ mΩ) (hX : MemLp X 2 μ)
    (hXm : AEStronglyMeasurable[m] X μ) : Var[X; μ | m] =ᵐ[μ] 0 := by
  have heq : ((X - μ[X | m]) ^ 2 : Ω → ℝ) =ᵐ[μ] 0 := by
    filter_upwards [condExp_of_aestronglyMeasurable' hm hXm (hX.integrable one_le_two)] with x hx
    simp [hx]
  simpa [condVar] using condExp_congr_ae (m := m) heq

end Probability.RealValued

namespace Probability.Distribution

variable {Ω : Type} {ι : Type*} [DecidableEq ι] (p : Distribution Ω)

/-- 分组条件方差是关于组内均值的平方偏差在组内的条件期望。 -/
def groupCondVar (G : Ω → ι) (X : Ω → ℚ) : Ω → ℚ :=
  p.groupCondMean G (fun ω => (X ω - p.groupCondMean G X ω) ^ 2)

/-- 有限分组的全方差公式也允许概率为零的组。 -/
theorem variance_groupCondMean (s : Finset ι) (G : Ω → ι) (hs : ∀ ω, G ω ∈ s) (X : Ω → ℚ) :
    p.variance X = p.mean (p.groupCondVar G X) + p.variance (p.groupCondMean G X) := by
  let M := p.groupCondMean G X
  let R := fun ω => X ω - M ω
  have hR : p.mean R = 0 := by
    dsimp [R, M]
    rw [p.mean_sub, p.mean_groupCondMean s G hs, sub_self]
  have hcov : p.covariance R M = 0 := by
    unfold covariance centered
    rw [hR]
    let Z := fun i => p.condMean X (fun x => G x = i) - p.mean M
    have hrewrite : (fun ω => (R ω - 0) * (M ω - p.mean M)) =
        fun ω => Z (G ω) * X ω - Z (G ω) * M ω := by
      funext ω
      change (X ω - M ω - 0) * Z (G ω) = Z (G ω) * X ω - Z (G ω) * M ω
      ring
    rw [hrewrite, p.mean_sub, p.mean_mul_groupCondMean s G hs X Z, sub_self]
  have hX : (fun ω => R ω + M ω) = X := by
    funext ω
    exact sub_add_cancel (X ω) (M ω)
  calc
    p.variance X = p.variance (fun ω => R ω + M ω) := by rw [hX]
    _ = p.variance R + p.variance M := p.variance_add_of_uncorrelated R M hcov
    _ = p.mean (p.groupCondVar G X) + p.variance M := by
      unfold groupCondVar
      rw [p.mean_groupCondMean s G hs]
      change p.mean (fun ω => (R ω - p.mean R) ^ 2) + p.variance M =
        p.mean (fun ω => R ω ^ 2) + p.variance M
      simp [hR]

end Probability.Distribution
