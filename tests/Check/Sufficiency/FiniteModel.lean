import Probability.Sufficiency.CategoricalPair

open Probability

#print axioms RealValued.FiniteModel.Projection.preserves
#print axioms RealValued.FiniteModel.Projection.gap
#print axioms RealValued.FiniteModel.Projection.raoBlackwell
#print axioms RealValued.FiniteModel.lehmannScheffe
#print axioms RealValued.CategoricalPair.project
#print axioms RealValued.CategoricalPair.sufficient
#print axioms RealValued.CategoricalPair.complete
#print axioms RealValued.CategoricalPair.optimal

open Probability.RealValued.CategoricalPair

-- 三类商品中某一类的份额：只读第一件，条件化后得到两件中该类的频率。
private noncomputable def firstHit (x : Fin 3 × Fin 3) : ℝ := if x.1 = 1 then 1 else 0

example : average firstHit (1, 2) = 1 / 2 ∧ average firstHit (2, 1) = 1 / 2 ∧
    average firstHit (0, 2) = 0 ∧ average firstHit (1, 1) = 1 := by
  norm_num [average, firstHit]

private theorem first_mean (q : Law (Fin 3)) :
    (model (Fin 3)).expectation q firstHit = q.prob 1 := by
  unfold RealValued.FiniteModel.expectation
  rw [Fintype.sum_prod_type]
  simp [model, firstHit, ← Finset.mul_sum, q.total]

-- 对每个类别分布都无偏的竞争规则，方差不能低于两件商品中该类的频率。
example (U : Fin 3 × Fin 3 → ℝ)
    (hu : ∀ q, (model (Fin 3)).expectation q U = q.prob 1) (q : Law (Fin 3)) :
    (model (Fin 3)).loss q (average firstHit) (q.prob 1) ≤
      (model (Fin 3)).loss q U (q.prob 1) := by
  have h := optimal firstHit U (fun r => (hu r).trans (first_mean r).symm) q
  rw [← (project firstHit).preserves q, first_mean, hu] at h
  exact h
