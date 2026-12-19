module

public import Probability.Sufficiency.LehmannScheffe
public import Probability.Bernoulli.FactorialMoment
import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

namespace Probability.RealValued.Bernoulli

variable {n r : ℕ}

/-- 从 n 个位置中任选 r 个，所选位置全部成功的比例。 -/
noncomputable def powerEstimate (r : ℕ) (x : Outcome n) : ℝ :=
  ((successes x).choose r : ℝ) / n.choose r

theorem mean_powerEstimate (hr : r ≤ n) (p : ℝ) :
    mean p (powerEstimate r : Outcome n → ℝ) = p ^ r := by
  exact (mean_of_count n p (fun k => (k.choose r : ℝ) / n.choose r)).trans
    (binomial_factorial_moment hr p)

/-- 包括零次幂和 r = n 两个边界；唯一性由 IsUMVU.unique 给出。 -/
theorem power_umvu (hr : r ≤ n) :
    IsUMVU (fun p => p ^ r) (powerEstimate r : Outcome n → ℝ) :=
  umvu_of_count (fun k => (k.choose r : ℝ) / n.choose r) fun p _ => mean_powerEstimate hr p

/-- 不用信息量下界，直接由一次阶乘矩与完备性恢复频率的最优性。 -/
theorem frequency_umvu (hn : 0 < n) : IsUMVU id (frequency : Outcome n → ℝ) := by
  have he : (powerEstimate 1 : Outcome n → ℝ) = frequency := by
    funext x
    simp [powerEstimate, frequency]
  rw [← he, show (id : ℝ → ℝ) = (fun p : ℝ => p) by rfl]
  simpa only [pow_one] using (power_umvu (n := n) (r := 1) hn)

theorem powerEstimate_two (x : Outcome n) :
    powerEstimate 2 x = (successes x : ℝ) * (successes x - 1 : ℝ) / (n * (n - 1 : ℝ)) := by
  rw [powerEstimate, Nat.cast_choose_two, Nat.cast_choose_two,
    div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- 伯努利总体方差的无偏估计量。 -/
noncomputable def varianceEstimate (x : Outcome n) : ℝ :=
  (successes x : ℝ) * (n - (successes x : ℝ)) / (n * (n - 1 : ℝ))

theorem varianceEstimate_eq (hn : 2 ≤ n) (x : Outcome n) :
    varianceEstimate x = frequency x - powerEstimate 2 x := by
  have h : (1 : ℝ) < n := by exact_mod_cast hn
  rw [varianceEstimate, frequency, powerEstimate_two]
  field_simp [(sub_pos.mpr h).ne', (zero_lt_one.trans h).ne']
  ring

theorem variance_umvu (hn : 2 ≤ n) :
    IsUMVU (fun p => p * (1 - p)) (varianceEstimate : Outcome n → ℝ) := by
  apply umvu_of_count (fun k => (k : ℝ) * (n - (k : ℝ)) / (n * (n - 1 : ℝ)))
  intro p hp
  change mean p (varianceEstimate : Outcome n → ℝ) = _
  rw [show (varianceEstimate : Outcome n → ℝ) = _ from funext (varianceEstimate_eq hn),
    mean_sub, (frequency_umvu (by omega : 0 < n)).1 p hp, mean_powerEstimate hn, id_eq]
  ring

end Probability.RealValued.Bernoulli
