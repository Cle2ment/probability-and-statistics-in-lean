import Probability.Finite.Basic

namespace Probability.Distribution

-- 两个尾点各占四分之一，均值处的内点占二分之一。
private def sharpDistribution : Distribution Rat where
  rows := [⟨-1, 1 / 4, by decide +kernel⟩, ⟨0, 1 / 2, by decide +kernel⟩,
    ⟨1, 1 / 4, by decide +kernel⟩]
  normalized := by decide +kernel

/-- 切比雪夫不等式中的常数 1 不能减小：任意小于 1 的有理数 `c` 都会使
某个正方差有限分布的上界失效。双侧事件表示绝对偏差至少为 `ε`。 -/
theorem chebyshev_sharp (c : Rat) (hc : c < 1) :
    ∃ (p : Distribution Rat) (X : Rat → Rat) (ε : Rat),
      0 < p.variance X ∧ 0 < ε ∧
      c * p.variance X <
        ε ^ 2 * p.prob (fun ω => p.centered X ω ≤ -ε ∨ ε ≤ p.centered X ω) := by
  -- 对称性使均值为零。取阈值 1，两个边界点都计入尾部，
  -- 而内点不贡献方差，因此尾概率恰好等于方差。
  have hvar : sharpDistribution.variance id = 1 / 2 := by decide +kernel
  have htail :
      sharpDistribution.prob
        (fun ω => sharpDistribution.centered id ω ≤ -1 ∨
          1 ≤ sharpDistribution.centered id ω) = 1 / 2 := by decide +kernel
  refine ⟨sharpDistribution, id, 1, ?_, by decide +kernel, ?_⟩
  · rw [hvar]
    decide +kernel
  · rw [hvar, htail]
    grind

end Probability.Distribution
