module

public import Probability.Testing.KarlinRubin
public import Probability.Testing.Threshold
public import Probability.Testing.Binomial

@[expose] public section

namespace Probability.RealValued

namespace Testing

/-- 对任意水平，先在边界分布下选临界值，再用同一条规则对付整个备择。 -/
theorem exists_ump_upper {Ω Θ : Type*} [Fintype Ω] [Preorder Θ]
    {M : FiniteModel Θ Ω} {S : Ω → ℕ} (hm : MonotoneRatio M S)
    (p : Θ) {α : ℝ} (ha : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ z γ, γ ∈ Set.Icc (0 : ℝ) 1 ∧
      M.expectation p (fun x => upperRule (S z) γ (S x)) = α ∧
      IsUMP M (Set.Iic p) (Set.Ioi p) α (fun x => upperRule (S z) γ (S x)) := by
  obtain ⟨_, γ, ⟨z, hz, rfl⟩, hg, he⟩ := exists_upperTailTest M p (fun x => S x) ha
  have heq : upperTailTest (fun x => S x) (S z) γ =
      (fun x => upperRule (S z) γ (S x)) := by
    funext x
    unfold upperTailTest upperRule
    simp only [Nat.cast_lt]
    split_ifs <;> first | rfl | omega
  rw [heq] at he
  exact ⟨z, γ, hg, he, karlinRubin hm z hz hg he⟩

end Testing

namespace Bernoulli

open Testing Finset

/-- 单侧二项检验在原假设边界恰好用完给定水平，比较范围是所有有序样本上的检验。 -/
theorem exact_binomial_ump (n : ℕ) (p : Set.Icc (0 : ℝ) 1) {α : ℝ}
    (ha : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k ≤ n, ∃ γ ∈ Set.Icc (0 : ℝ) 1,
      mean p (fun x : Outcome n => upperRule k γ (successes x)) = α ∧
      IsUMP (experiment n) (Set.Iic p) (Set.Ioi p) α (fun x => upperRule k γ (successes x)) := by
  obtain ⟨z, γ, hg, he, hm⟩ := exists_ump_upper (count_monotoneRatio n) p ha
  exact ⟨successes z, successes_le z, γ, hg, he, hm⟩

/-- 功效分成严格上尾概率与临界点的随机化贡献。 -/
theorem binomial_power (n k : ℕ) (hk : k ≤ n) (γ p : ℝ) :
    mean p (fun x : Outcome n => upperRule k γ (successes x)) =
      (∑ j ∈ range (n + 1) with k < j, (n.choose j : ℝ) * bernoulliLikelihood n j p) +
      γ * ((n.choose k : ℝ) * bernoulliLikelihood n k p) := by
  rw [mean_of_count, sum_filter]
  have he (j : ℕ) : upperRule k γ j =
      (if k < j then (1 : ℝ) else 0) + (if j = k then γ else 0) := by
    unfold upperRule
    split_ifs <;> first | omega | ring
  simp_rw [he, mul_add, mul_ite, mul_one, mul_zero]
  rw [sum_add_distrib, sum_ite_eq' _ k _]
  simp only [mem_range, Nat.lt_succ_of_le hk, ite_true]
  ring

end Bernoulli
end Probability.RealValued
