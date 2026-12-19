module

public import Mathlib.Probability.Independence.Basic

@[expose] public section

/-! 联合律是坐标映射的推前；投影给出边缘律，可测矩形记录共现概率。 -/

open MeasureTheory ProbabilityTheory Set

namespace Probability.Multivariate

variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
variable {μ : Measure Ω} {X : Ω → E} {Y : Ω → F}

/-- 二元随机变量的联合律。 -/
noncomputable def jointLaw (μ : Measure Ω) (X : Ω → E) (Y : Ω → F) : Measure (E × F) :=
  μ.map (fun ω ↦ (X ω, Y ω))

/-- 对可测矩形求联合律，等于两个原事件同时发生的概率。 -/
theorem jointLaw_rectangle (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    {s : Set E} {t : Set F} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    jointLaw μ X Y (s ×ˢ t) = μ (X ⁻¹' s ∩ Y ⁻¹' t) :=
  Measure.map_apply_of_aemeasurable (hX.prodMk hY) (hs.prod ht)

/-- 对联合律作第一坐标投影，消去第二个随机变量。 -/
theorem jointLaw_fst (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    (jointLaw μ X Y).map Prod.fst = μ.map X :=
  measurable_fst.aemeasurable.map_map_of_aemeasurable (hX.prodMk hY)

/-- 对联合律作第二坐标投影，消去第一个随机变量。 -/
theorem jointLaw_snd (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    (jointLaw μ X Y).map Prod.snd = μ.map Y :=
  measurable_snd.aemeasurable.map_map_of_aemeasurable (hX.prodMk hY)

/-- 对向量随机变量选取一组坐标；允许重排、重复及选取空组。 -/
theorem law_select_coordinates {ι κ : Type*} {V : ι → Type*}
    [∀ i, MeasurableSpace (V i)] {Z : Ω → ∀ i, V i} (hZ : AEMeasurable Z μ)
    (j : κ → ι) :
    (μ.map Z).map (fun z k ↦ z (j k)) = μ.map (fun ω k ↦ Z ω (j k)) := by
  have h : Measurable (fun (z : ∀ i, V i) (k : κ) ↦ z (j k)) :=
    Measurable.of_eval (fun k ↦ measurable_pi_apply (j k))
  exact h.aemeasurable.map_map_of_aemeasurable hZ

/-- 独立性等价于联合律是其两个边缘律的乘积。 -/
theorem indepFun_iff_jointLaw_eq_prod [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    (X ⟂ᵢ[μ] Y) ↔ jointLaw μ X Y = ((jointLaw μ X Y).map Prod.fst).prod
      ((jointLaw μ X Y).map Prod.snd) := by
  rw [jointLaw_fst hX hY, jointLaw_snd hX hY]
  exact indepFun_iff_map_prod_eq_prod_map_map hX hY

end Probability.Multivariate
