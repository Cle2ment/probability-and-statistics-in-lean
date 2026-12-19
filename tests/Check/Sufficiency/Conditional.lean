import Probability.Sufficiency.RaoBlackwell

open Probability

#print axioms RealValued.Bernoulli.conditional_mass
#print axioms RealValued.Bernoulli.classMean_of_count
#print axioms RealValued.Bernoulli.symmetrize_of_count
#print axioms RealValued.Bernoulli.class_residual_sum
#print axioms RealValued.Bernoulli.mean_symmetrize
#print axioms RealValued.Bernoulli.unbiasedFor_id
#print axioms RealValued.Bernoulli.UnbiasedFor.symmetrized
#print axioms RealValued.Bernoulli.residual_orthogonal
#print axioms RealValued.Bernoulli.squared_error_gap
#print axioms RealValued.Bernoulli.risk_gap
#print axioms RealValued.Bernoulli.variance_gap
#print axioms RealValued.Bernoulli.mean_sq_sub_eq_zero_iff
#print axioms RealValued.Bernoulli.raoBlackwell_risk
#print axioms RealValued.Bernoulli.raoBlackwell_variance
#print axioms RealValued.Bernoulli.raoBlackwell_eq_iff

open Probability.RealValued.Bernoulli

-- 已知三次中成功两次，任一相符序列的条件概率为 1/3，与参数无关。
example {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (x : Outcome 3) (hx : successes x = 2) :
    mass p x / (∑ y ∈ countClass 3 2, mass p y) = 1 / 3 := by
  rw [conditional_mass hp x hx]
  norm_num [Nat.choose]

-- 空样本只有一组；常量不因条件化改变。
example (c : ℝ) : symmetrize (fun _ : Outcome 0 => c) = fun _ => c :=
  symmetrize_of_count 0 (fun _ => c)

-- 只看第一次的规则对两个排列给出不同结果，故内部参数处条件化严格改进。
example {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let T : Outcome 2 → ℝ := fun x => if x 0 then 1 else 0
    risk p (symmetrize T) < risk p T := by
  intro T
  refine lt_of_le_of_ne (raoBlackwell_risk ⟨hp.1.le, hp.2.le⟩ T) fun h => ?_
  have he := (raoBlackwell_eq_iff hp T).mp h.symm
  have hx := congrFun he ![true, false]
  have hy := congrFun he ![false, true]
  have hk : successes ![true, false] = successes ![false, true] := by decide
  unfold symmetrize at hx hy
  rw [hk] at hx
  have hbad := hx.trans hy.symm
  norm_num [T] at hbad

-- 即使估计量有偏，闭区间端点仍满足风险不等式。
example {n : ℕ} (T : Outcome n → ℝ) : risk 0 (symmetrize T) ≤ risk 0 T :=
  raoBlackwell_risk (Set.left_mem_Icc.mpr zero_le_one) T
