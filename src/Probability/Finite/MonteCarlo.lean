import Probability.Finite.Independence
import Probability.Finite.Sample

/-!
把每次模拟的输出看作同一个有限概率空间上的随机变量。
估计目标是它们的共同期望 μ，以下误差概率只涉及有限样本。
-/

namespace Probability.Distribution

variable {Ω : Type} (p : Distribution Ω) {xs : List (Ω → Rat)} {μ v ε δ : Rat}

private theorem square_pos (h : 0 < ε) : 0 < ε ^ 2 := by
  have := Rat.mul_pos h h
  grind

/-- 样本均值偏离目标至少 ε 的概率至多为 v / (nε²)。 -/
theorem sampleMean_tail_le (hn : 0 < xs.length) (hε : 0 < ε)
    (hμ : ∀ X ∈ xs, p.mean X = μ) (hv : ∀ X ∈ xs, p.variance X = v)
    (hcov : xs.Pairwise (fun X Y => p.covariance X Y = 0)) :
    p.prob (fun ω => sampleMean xs ω - μ ≤ -ε ∨ ε ≤ sampleMean xs ω - μ) ≤
      v / (xs.length * ε ^ 2) := by
  have tail := p.chebyshev (sampleMean xs) ε hε
  unfold centered at tail
  rw [p.mean_sampleMean hn hμ, p.variance_sampleMean hn hv hcov] at tail
  have npos := Rat.natCast_pos.mpr hn
  have denom := Rat.mul_pos npos (square_pos hε)
  apply Rat.le_of_mul_le_mul_right _ denom
  rw [Rat.div_mul_cancel (Rat.ne_of_gt denom)]
  have scaled := Rat.mul_le_mul_of_nonneg_right tail (Rat.le_of_lt npos)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt npos)] at scaled
  grind

/-- 蒙特卡洛样本量的充分条件。给定误差 ε 和失败概率预算 δ，
只要 n ≥ v / (δε²)，两两独立的模拟输出就满足目标误差界。 -/
theorem monteCarlo_guarantee (hn : 0 < xs.length) (hε : 0 < ε) (hδ : 0 < δ)
    (hμ : ∀ X ∈ xs, p.mean X = μ) (hv : ∀ X ∈ xs, p.variance X = v)
    (hind : xs.Pairwise p.Independent) (hsize : v / (δ * ε ^ 2) ≤ xs.length) :
    p.prob (fun ω => sampleMean xs ω - μ ≤ -ε ∨ ε ≤ sampleMean xs ω - μ) ≤ δ := by
  have hcov := hind.imp (fun h => h.covariance_eq_zero)
  apply Rat.le_trans (p.sampleMean_tail_le hn hε hμ hv hcov)
  have budget := Rat.mul_pos hδ (square_pos hε)
  have scaled := Rat.mul_le_mul_of_nonneg_right hsize (Rat.le_of_lt budget)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt budget)] at scaled
  have denom := Rat.mul_pos (Rat.natCast_pos.mpr hn) (square_pos hε)
  apply Rat.le_of_mul_le_mul_right _ denom
  rw [Rat.div_mul_cancel (Rat.ne_of_gt denom)]
  grind

end Probability.Distribution
