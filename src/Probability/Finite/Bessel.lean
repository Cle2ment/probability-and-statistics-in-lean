import Probability.Finite.Sample

namespace Probability

variable {Ω : Type}

/-- 相对指定中心的离差平方和。中心可依赖于样本。 -/
def squaredDeviations (xs : List (Ω → Rat)) (center : Ω → Rat) : Ω → Rat :=
  sampleSum (xs.map fun X ω => (X ω - center ω) ^ 2)

/-- 贝塞尔校正后的样本方差，无偏性定理要求至少两个观测。 -/
def sampleVariance (xs : List (Ω → Rat)) (ω : Ω) : Rat :=
  ((xs.length : Rat) - 1)⁻¹ * squaredDeviations xs (sampleMean xs) ω

-- 先固定中心，避免列表归纳时样本均值随列表改变。
private theorem change_center (xs : List (Ω → Rat)) (a b : Ω → Rat) (ω : Ω) :
    squaredDeviations xs a ω = squaredDeviations xs b ω +
      (a ω - b ω) * (xs.length * (a ω + b ω) - 2 * sampleSum xs ω) := by
  unfold squaredDeviations
  induction xs with
  | nil => simp [sampleSum, Rat.zero_mul, Rat.mul_zero, Rat.sub_self, Rat.add_zero]
  | cons X xs ih =>
    simp only [List.map_cons, sampleSum, List.length_cons, Rat.natCast_add]
    rw [ih]
    grind

/-- 用样本均值替代总体均值后，离差平方和减少 n 倍的均值平方误差。 -/
theorem squaredDeviations_sampleMean (xs : List (Ω → Rat)) (hn : 0 < xs.length)
    (μ : Rat) :
    squaredDeviations xs (sampleMean xs) = fun ω =>
      squaredDeviations xs (fun _ => μ) ω - xs.length * (sampleMean xs ω - μ) ^ 2 := by
  funext ω
  have hsum : sampleSum xs ω = xs.length * sampleMean xs ω := by
    have hn' : (xs.length : Rat) ≠ 0 := by simpa [Rat.natCast_eq_zero_iff] using Nat.ne_of_gt hn
    rw [sampleMean, ← Rat.mul_assoc, Rat.mul_inv_cancel _ hn', Rat.one_mul]
  rw [change_center xs (sampleMean xs) (fun _ => μ) ω, hsum]
  grind

namespace Distribution

variable (p : Distribution Ω) {xs : List (Ω → Rat)} {μ v : Rat}

/-- 相对样本均值的离差平方和期望为 (n − 1)v，而非 nv。 -/
theorem mean_squaredDeviations (hn : 0 < xs.length) (hμ : ∀ X ∈ xs, p.mean X = μ)
    (hv : ∀ X ∈ xs, p.variance X = v) (hcov : xs.Pairwise (fun X Y => p.covariance X Y = 0)) :
    p.mean (squaredDeviations xs (sampleMean xs)) = (xs.length - (1 : Rat)) * v := by
  have hpop : p.mean (squaredDeviations xs (fun _ => μ)) = xs.length * v := by
    unfold squaredDeviations
    rw [p.mean_sampleSum (μ := v), List.length_map]
    intro Y hY
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hY
    simpa only [variance, centered, hμ X hX] using hv X hX
  have herror : p.mean (fun ω => (sampleMean xs ω - μ) ^ 2) = v / xs.length := by
    simpa only [variance, centered, p.mean_sampleMean hn hμ] using p.variance_sampleMean hn hv hcov
  rw [squaredDeviations_sampleMean xs hn μ, p.mean_sub, hpop, p.mean_scale, herror]
  have hn' : (xs.length : Rat) ≠ 0 := by simpa [Rat.natCast_eq_zero_iff] using Nat.ne_of_gt hn
  have := Rat.div_mul_cancel (a := v) hn'
  grind

theorem mean_sampleVariance (hn : 1 < xs.length) (hμ : ∀ X ∈ xs, p.mean X = μ)
    (hv : ∀ X ∈ xs, p.variance X = v) (hcov : xs.Pairwise (fun X Y => p.covariance X Y = 0)) :
    p.mean (sampleVariance xs) = v := by
  have hpos : (1 : Rat) < xs.length := Rat.natCast_lt_natCast.mpr hn
  have hne : (xs.length : Rat) - 1 ≠ 0 := by grind
  unfold sampleVariance
  rw [p.mean_scale, p.mean_squaredDeviations (by omega) hμ hv hcov, ← Rat.mul_assoc,
    Rat.inv_mul_cancel _ hne, Rat.one_mul]

end Distribution
end Probability
