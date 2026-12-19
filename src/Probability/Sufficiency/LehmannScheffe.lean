module

public import Probability.Sufficiency.RaoBlackwell
public import Probability.Sufficiency.Completeness

@[expose] public section

namespace Probability.RealValued.Bernoulli

variable {n : ℕ} {T U : Outcome n → ℝ} {g : ℝ → ℝ} {p : ℝ}

/-- 一致最小方差无偏：在所有内部参数点，同时与所有无偏估计量比较。 -/
def IsUMVU (g : ℝ → ℝ) (T : Outcome n → ℝ) : Prop :=
  UnbiasedFor g T ∧ ∀ U : Outcome n → ℝ, UnbiasedFor g U →
    ∀ p ∈ Set.Ioo (0 : ℝ) 1, estimatorVariance p T ≤ estimatorVariance p U

/-- 充分性消去排列信息，完备性保证同一目标的所有无偏估计都化为同一个函数。 -/
theorem UnbiasedFor.same_symmetrization (hT : UnbiasedFor g T) (hU : UnbiasedFor g U) :
    symmetrize T = symmetrize U :=
  symmetrize_eq_of_mean_eq T U fun q hq => (hT q hq).trans (hU q hq).symm

/-- Lehmann–Scheffé 定理的伯努利版本。任意无偏估计量经分组平均后即为 UMVU。 -/
theorem lehmannScheffe (hT : UnbiasedFor g T) : IsUMVU g (symmetrize T) := by
  refine ⟨hT.symmetrized, fun U hU q hq => ?_⟩
  rw [hT.same_symmetrization hU]
  exact raoBlackwell_variance ⟨hq.1.le, hq.2.le⟩ U

/-- 在任意一个内部参数处已达到分组均值的方差，就必须在每份样本上相等。 -/
theorem variance_eq_symmetrize_iff (hp : p ∈ Set.Ioo (0 : ℝ) 1) (T : Outcome n → ℝ) :
    estimatorVariance p T = estimatorVariance p (symmetrize T) ↔ T = symmetrize T := by
  rw [← sub_eq_zero, variance_gap, mean_sq_sub_eq_zero_iff hp]

theorem IsUMVU.eq_symmetrize (hT : IsUMVU g T) : T = symmetrize T := by
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  exact (variance_eq_symmetrize_iff hp T).mp
    (le_antisymm (hT.2 _ hT.1.symmetrized _ hp) (raoBlackwell_variance ⟨hp.1.le, hp.2.le⟩ T))

theorem IsUMVU.unique (hT : IsUMVU g T) (hU : IsUMVU g U) : T = U :=
  hT.eq_symmetrize.trans ((hT.1.same_symmetrization hU.1).trans hU.eq_symmetrize.symm)

/-- 只依赖成功次数的无偏估计量无需再做条件化。 -/
theorem umvu_of_count (f : ℕ → ℝ)
    (h : UnbiasedFor g (fun x : Outcome n => f (successes x))) :
    IsUMVU g (fun x : Outcome n => f (successes x)) := by
  simpa only [symmetrize_of_count] using lehmannScheffe h

/-- 给定任意无偏估计，都能构造出唯一的最优规则。 -/
theorem UnbiasedFor.existsUnique_umvu (hT : UnbiasedFor g T) :
    ∃! U : Outcome n → ℝ, IsUMVU g U :=
  ⟨symmetrize T, lehmannScheffe hT, fun _ hU => hU.unique (lehmannScheffe hT)⟩

end Probability.RealValued.Bernoulli
