module

public import Probability.Testing.Binomial
public import Probability.Testing.Basic

@[expose] public section

open Finset

namespace Probability.RealValued.Bernoulli

/-- 公平硬币的每个有序样本等可能。任何确定性拒绝域的概率都是整数除以 2 的幂。 -/
theorem fair_size {n : ℕ} {φ : Outcome n → ℝ} (h : Testing.Nonrandomized φ) :
    ∃ m : ℕ, mean (1 / 2) φ = (m : ℝ) / 2 ^ n := by
  classical
  refine ⟨(univ.filter fun x => φ x = 1).card, ?_⟩
  have hm (x : Outcome n) : mass (1 / 2) x = 1 / 2 ^ n := by
    rw [mass_eq_product]
    norm_num [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div]
  have hf (x : Outcome n) : φ x = if φ x = 1 then (1 : ℝ) else 0 := by
    rcases h x with hx | hx <;> simp [hx]
  unfold mean
  simp only [hm, ← mul_sum]
  rw [sum_congr rfl (fun x _ => hf x), sum_boole]
  ring

/-- 分母含因子 5，任意固定次数的公平抛掷都不能用确定性规则恰好达到 5%。 -/
theorem fair_no_exact_five_percent {n : ℕ} {φ : Outcome n → ℝ}
    (h : Testing.Nonrandomized φ) : mean (1 / 2) φ ≠ 1 / 20 := by
  obtain ⟨m, hm⟩ := fair_size h
  rw [hm]
  intro he
  have he' := (div_eq_div_iff (by positivity : (2 : ℝ)^n ≠ 0) (by norm_num : (20 : ℝ) ≠ 0)).mp he
  rw [one_mul] at he'
  have hnat : m * 20 = 2 ^ n := by exact_mod_cast he'
  have hd : 5 ∣ 2 ^ n := hnat ▸ dvd_mul_of_dvd_right (by decide : 5 ∣ 20) m
  exact (by decide : ¬ 5 ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow hd)

end Probability.RealValued.Bernoulli
