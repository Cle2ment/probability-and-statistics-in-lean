module

public import Probability.Bernoulli.Experiment
import Mathlib.Data.Finset.Powerset

@[expose] public section

open Finset

namespace Probability.RealValued.Bernoulli

variable {n k : ℕ} {p : ℝ}

/-- 恰有 k 次成功的有序样本。 -/
def countClass (n k : ℕ) : Finset (Outcome n) :=
  univ.filter fun x => successes x = k

theorem mem_countClass (x : Outcome n) (k : ℕ) :
    x ∈ countClass n k ↔ successes x = k := by
  simp [countClass]

/-- 有序样本由成功位置唯一确定；恰有 k 次成功对应选出 k 个位置。 -/
theorem card_countClass (n k : ℕ) : (countClass n k).card = n.choose k := by
  let positions (x : Outcome n) : Finset (Fin n) := univ.filter fun i => x i = true
  let outcome (s : Finset (Fin n)) : Outcome n := fun i => decide (i ∈ s)
  have hpositions (s : Finset (Fin n)) : positions (outcome s) = s := by
    ext i
    simp [positions, outcome]
  calc
    (countClass n k).card = (powersetCard k (univ : Finset (Fin n))).card := by
      refine card_nbij' positions outcome ?_ ?_ ?_ ?_
      · intro x hx
        exact mem_powersetCard.mpr ⟨subset_univ _, (mem_countClass x k).mp hx⟩
      · intro s hs
        apply (mem_countClass (outcome s) k).mpr
        change (positions (outcome s)).card = k
        rw [hpositions]
        exact (mem_powersetCard.mp hs).2
      · intro x _
        funext i
        cases h : x i <;> simp [positions, outcome, h]
      · intro s _
        exact hpositions s
    _ = n.choose k := by rw [card_powersetCard, card_univ, Fintype.card_fin]

/-- 把对有序样本的求和按成功次数分组。 -/
theorem sum_by_successes (f : Outcome n → ℝ) :
    (∑ x, f x) = ∑ k ∈ range (n + 1), ∑ x ∈ countClass n k, f x := by
  have h (x : Outcome n) (_ : x ∈ univ) : successes x ∈ range (n + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (successes_le x))
  exact (sum_fiberwise_of_maps_to h f).symm

/-- 二项分布的质量是同一成功次数下所有有序样本的质量之和。 -/
theorem binomial_mass (n k : ℕ) (p : ℝ) :
    (∑ x ∈ countClass n k, mass p x) = (n.choose k : ℝ) * bernoulliLikelihood n k p := by
  calc
    (∑ x ∈ countClass n k, mass p x) =
        ∑ _x ∈ countClass n k, bernoulliLikelihood n k p := by
      refine sum_congr rfl fun x hx => ?_
      rw [mass, (mem_countClass x k).mp hx]
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_countClass]

/-- 空样本和两个端点同样满足二项概率归一化。 -/
theorem binomial_sum (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * bernoulliLikelihood n k p = 1 := by
  simp_rw [← binomial_mass]
  rw [← sum_by_successes, mass_sum]

/-- 只依赖成功次数的统计量，可直接按二项分布计算期望。 -/
theorem mean_of_count (n : ℕ) (p : ℝ) (g : ℕ → ℝ) :
    mean p (fun x : Outcome n => g (successes x)) =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * bernoulliLikelihood n k p * g k := by
  rw [mean, sum_by_successes]
  refine sum_congr rfl fun k _ => ?_
  calc
    (∑ x ∈ countClass n k, mass p x * g (successes x)) =
        ∑ x ∈ countClass n k, mass p x * g k := by
      refine sum_congr rfl fun x hx => ?_
      rw [(mem_countClass x k).mp hx]
    _ = _ := by rw [← sum_mul, binomial_mass]

end Probability.RealValued.Bernoulli
