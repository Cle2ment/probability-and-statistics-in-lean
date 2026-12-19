module

public import Probability.Multivariate.Transform
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-! 单位正方形上作非线性坐标变换，用矩形的原像求变换后联合律。 -/

open MeasureTheory Set

namespace Probability.Multivariate

/-- 单位区间上的均匀概率测度。 -/
noncomputable def unitUniform : Measure ℝ := volume.restrict (Icc 0 1)

theorem unitUniform_isProbabilityMeasure : IsProbabilityMeasure unitUniform :=
  ⟨by simp [unitUniform, Real.volume_Icc]⟩

/-- 在单位正方形上，将第一坐标平方、第二坐标加倍。给定的阈值范围内，
矩形概率为原像的边长乘积；第二阈值为负时，原像为空。 -/
theorem square_double_rectangle {s t : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (ht₂ : t ≤ 2) :
    (unitUniform.prod unitUniform).map (fun z : ℝ × ℝ ↦ (z.1 ^ 2, 2 * z.2))
      (Iic s ×ˢ Iic t) = ENNReal.ofReal (Real.sqrt s) * ENNReal.ofReal (t / 2) := by
  let _ : IsProbabilityMeasure unitUniform := unitUniform_isProbabilityMeasure
  have hsq : (fun x : ℝ ↦ x ^ 2) ⁻¹' Iic s ∩ Icc 0 1 = Icc 0 (Real.sqrt s) := by
    ext x
    change (x ^ 2 ≤ s ∧ 0 ≤ x ∧ x ≤ 1) ↔ (0 ≤ x ∧ x ≤ Real.sqrt s)
    constructor
    · rintro ⟨hx, hx₀, _⟩
      exact ⟨hx₀, (Real.le_sqrt hx₀ hs₀).mpr hx⟩
    · rintro ⟨hx₀, hx⟩
      exact ⟨(Real.le_sqrt hx₀ hs₀).mp hx, hx₀, hx.trans (Real.sqrt_le_one.mpr hs₁)⟩
  have hdouble : (fun y : ℝ ↦ 2 * y) ⁻¹' Iic t ∩ Icc 0 1 = Icc 0 (t / 2) := by
    ext y
    change (2 * y ≤ t ∧ 0 ≤ y ∧ y ≤ 1) ↔ (0 ≤ y ∧ y ≤ t / 2)
    constructor
    · rintro ⟨hy, hy₀, _⟩
      exact ⟨hy₀, by linarith⟩
    · rintro ⟨hy₀, hy⟩
      exact ⟨by linarith, hy₀, by linarith⟩
  have hm : (fun z : ℝ × ℝ ↦ (z.1 ^ 2, 2 * z.2)) =
      Prod.map (fun x : ℝ ↦ x ^ 2) (fun y : ℝ ↦ 2 * y) := rfl
  rw [hm, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.prod_prod,
    Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.map_apply (by fun_prop) measurableSet_Iic, unitUniform,
    Measure.restrict_apply (measurableSet_Iic.preimage (by fun_prop)),
    Measure.restrict_apply (measurableSet_Iic.preimage (by fun_prop)), hsq, hdouble]
  simp only [Real.volume_Icc, sub_zero]

end Probability.Multivariate
