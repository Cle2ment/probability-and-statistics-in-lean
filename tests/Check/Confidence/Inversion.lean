import Probability.Confidence.Inversion

open Probability.RealValued

#print axioms FiniteModel.eventProb_mono
#print axioms FiniteModel.eventProb_compl
#print axioms FiniteModel.eventProb_union_le
#print axioms FiniteModel.coverage_testInversion
#print axioms FiniteModel.coverage_testInversion_ge
#print axioms FiniteModel.lowerTail_superuniform
#print axioms FiniteModel.upperTail_superuniform

-- 从不拒绝的检验反演为整个参数空间。
example {Θ Ω : Type*} [Fintype Ω] (M : FiniteModel Θ Ω) (θ : Θ) :
    M.eventProb θ {x | θ ∈ FiniteModel.testInversion (fun _ _ => False) x} = 1 := by
  rw [M.coverage_testInversion]
  simp [FiniteModel.eventProb]

-- 恒拒绝的检验反演为空集。
example {Θ Ω : Type*} [Fintype Ω] (M : FiniteModel Θ Ω) (θ : Θ) :
    M.eventProb θ {x | θ ∈ FiniteModel.testInversion (fun _ _ => True) x} = 0 := by
  classical
  simp [FiniteModel.eventProb, FiniteModel.testInversion]
