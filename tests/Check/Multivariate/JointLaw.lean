module

import Probability.Multivariate.JointLaw
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory ProbabilityTheory Probability.Multivariate Set

#print axioms jointLaw_rectangle
#print axioms jointLaw_fst
#print axioms jointLaw_snd
#print axioms law_select_coordinates
#print axioms indepFun_iff_jointLaw_eq_prod

-- 第一坐标恒为 2，而第二坐标在区间内时，矩形包括整个联合律。
example : jointLaw (Measure.dirac (3 : ℝ)) (fun _ ↦ (2 : ℝ)) id
    (Icc 2 2 ×ˢ Icc 0 4) = 1 := by
  rw [jointLaw_rectangle measurable_const.aemeasurable measurable_id.aemeasurable
    measurableSet_Icc measurableSet_Icc, Measure.dirac_apply']
  · norm_num [Set.indicator, mem_preimage]
  · exact (measurable_const measurableSet_Icc).inter (measurable_id measurableSet_Icc)

-- 从两个坐标中重复取第二个，得到集中于 (3,3) 的向量分布。
example :
    ((Measure.dirac (2 : ℝ)).map (fun (x : ℝ) (i : Fin 2) ↦ x + (i.val : ℝ))).map
        (fun (z : Fin 2 → ℝ) (_ : Fin 2) ↦ z 1) =
      Measure.dirac (fun _ : Fin 2 ↦ (3 : ℝ)) := by
  have hm : Measurable (fun x : ℝ ↦ fun i : Fin 2 ↦ x + (i.val : ℝ)) :=
    Measurable.of_eval (fun i ↦ measurable_id.add_const _)
  have hr : Measurable (fun (x : ℝ) (_ : Fin 2) ↦ x + ((1 : Fin 2).val : ℝ)) :=
    Measurable.of_eval (fun _ ↦ measurable_id.add_const _)
  rw [law_select_coordinates hm.aemeasurable, Measure.map_dirac' hr]
  congr 1
  funext i
  norm_num

-- 已知两个边缘律及乘积分解即可恢复独立性。
example {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {ξ : Measure β} [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] :
    (Prod.fst : α × β → α) ⟂ᵢ[ν.prod ξ] (Prod.snd : α × β → β) := by
  apply (indepFun_iff_jointLaw_eq_prod measurable_fst.aemeasurable
    measurable_snd.aemeasurable).mpr
  change (ν.prod ξ).map id = (((ν.prod ξ).map id).map Prod.fst).prod
    (((ν.prod ξ).map id).map Prod.snd)
  simp
