module

public import Probability.Sufficiency.Completeness
public import Probability.Sufficiency.Examples
public import Probability.Testing.Basic

@[expose] public section

/-! # 伯努利检验功效曲线的可实现性

固定样本量，先用二项分布族的完备性确定每层的拒绝概率均值，
再分别刻画随机化、有序样本非随机化以及仅看成功次数的非随机化检验。
-/

open Finset
open Probability.RealValued.Testing

namespace Probability.RealValued.Bernoulli.Realizability

variable {n : ℕ}

/-- 由给定系数确定的 Bernstein 曲线。系数只在零到样本量之间有意义。 -/
noncomputable def bernsteinCurve (n : ℕ) (a : ℕ → ℝ) (p : ℝ) : ℝ :=
  mean p (fun x : Outcome n => a (successes x))

/-- 把曲线写成二项分布的概率质量对系数的加权和。 -/
theorem bernsteinCurve_eq_sum (n : ℕ) (a : ℕ → ℝ) (p : ℝ) :
    bernsteinCurve n a p =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * bernoulliLikelihood n k p * a k :=
  mean_of_count n p a

/-- 功效曲线等于给定曲线，当且仅当每个可达次数的组内均值等于对应系数。 -/
theorem mean_eq_bernsteinCurve_iff (φ : Outcome n → ℝ) (a : ℕ → ℝ) :
    (∀ p ∈ Set.Ioo (0 : ℝ) 1, mean p φ = bernsteinCurve n a p) ↔
      ∀ k ≤ n, classMean φ k = a k := by
  constructor
  · intro h k hk
    apply sub_eq_zero.mp
    apply count_complete (n := n) (fun j => classMean φ j - a j) _ k hk
    intro p hp
    change mean p (fun x => symmetrize φ x - a (successes x)) = 0
    rw [mean_sub, mean_symmetrize, h p hp, bernsteinCurve, sub_self]
  · intro h p _
    rw [← mean_symmetrize p φ]
    unfold bernsteinCurve
    congr 1
    funext x
    exact h _ (successes_le x)

private theorem classMean_mem_Icc (φ : Outcome n → ℝ) (hφ : Valid φ) {k : ℕ}
    (hk : k ≤ n) : classMean φ k ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  refine ⟨div_nonneg (sum_nonneg fun x _ => (hφ x).1) hpos.le, ?_⟩
  apply (div_le_iff₀ hpos).mpr
  rw [one_mul, ← card_countClass]
  calc
    ∑ x ∈ countClass n k, φ x ≤ ∑ _x ∈ countClass n k, (1 : ℝ) :=
      sum_le_sum fun x _ => (hφ x).2
    _ = _ := by simp

/-- 在完整有序样本上允许随机化时，合法的系数恰好是闭区间内的数。 -/
theorem exists_valid_mean_eq_bernsteinCurve_iff (a : ℕ → ℝ) :
    (∃ φ : Outcome n → ℝ, Valid φ ∧
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, mean p φ = bernsteinCurve n a p) ↔
        ∀ k ≤ n, a k ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · rintro ⟨φ, hφ, h⟩ k hk
    rw [← (mean_eq_bernsteinCurve_iff φ a).mp h k hk]
    exact classMean_mem_Icc φ hφ hk
  · intro h
    exact ⟨fun x => a (successes x), fun x => h _ (successes_le x), fun _ _ => rfl⟩

/-- 对有序样本作确定决策时，每个系数必须是该层可取的拒绝比例。 -/
theorem exists_nonrandomized_mean_eq_bernsteinCurve_iff (a : ℕ → ℝ) :
    (∃ φ : Outcome n → ℝ, Nonrandomized φ ∧
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, mean p φ = bernsteinCurve n a p) ↔
        ∀ k ≤ n, ∃ m : ℕ, m ≤ n.choose k ∧ a k = (m : ℝ) / n.choose k := by
  classical
  constructor
  · rintro ⟨φ, hφ, h⟩ k hk
    let R := (countClass n k).filter fun x => φ x = 1
    refine ⟨R.card, ?_, ?_⟩
    · rw [← card_countClass]
      exact card_le_card (filter_subset _ _)
    · rw [← (mean_eq_bernsteinCurve_iff φ a).mp h k hk, classMean]
      congr 1
      calc
        ∑ x ∈ countClass n k, φ x =
            ∑ x ∈ countClass n k, if φ x = 1 then (1 : ℝ) else 0 := by
          refine sum_congr rfl fun x _ => ?_
          rcases hφ x with hx | hx <;> simp [hx]
        _ = (R.card : ℝ) := by rw [← sum_filter]; simp [R]
  · intro h
    have hex (k : ℕ) : ∃ R : Finset (Outcome n), R ⊆ countClass n k ∧
        (k ≤ n → a k = (R.card : ℝ) / n.choose k) := by
      by_cases hk : k ≤ n
      · obtain ⟨m, hm, ha⟩ := h k hk
        rw [← card_countClass] at hm
        obtain ⟨R, hR, hcard⟩ := exists_subset_card_eq hm
        exact ⟨R, hR, fun _ => by rw [hcard, ha]⟩
      · exact ⟨∅, empty_subset _, fun hk' => (hk hk').elim⟩
    let R (k : ℕ) := Classical.choose (hex k)
    let φ (x : Outcome n) : ℝ := if x ∈ R (successes x) then 1 else 0
    refine ⟨φ, fun x => ?_, (mean_eq_bernsteinCurve_iff φ a).mpr ?_⟩
    · by_cases hx : x ∈ R (successes x) <;> simp [φ, hx]
    · intro k hk
      rw [(Classical.choose_spec (hex k)).2 hk, classMean]
      congr 1
      calc
        ∑ x ∈ countClass n k, φ x =
            ∑ x ∈ countClass n k, if x ∈ R k then (1 : ℝ) else 0 := by
          refine sum_congr rfl fun x hx => ?_
          simp [φ, (mem_countClass x k).mp hx]
        _ = (R k).card := by
          have hsub : R k ⊆ countClass n k := (Classical.choose_spec (hex k)).1
          rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
          simp

/-- 只观察成功次数且不允许随机化时，每层只能全拒绝或全不拒绝。 -/
theorem exists_count_nonrandomized_mean_eq_bernsteinCurve_iff (a : ℕ → ℝ) :
    (∃ g : ℕ → ℝ, Nonrandomized (fun x : Outcome n => g (successes x)) ∧
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, bernsteinCurve n g p = bernsteinCurve n a p) ↔
        ∀ k ≤ n, a k = 0 ∨ a k = 1 := by
  constructor
  · rintro ⟨g, hg, h⟩ k hk
    have he : g k = a k := (classMean_of_count g hk).symm.trans
      ((mean_eq_bernsteinCurve_iff (fun x : Outcome n => g (successes x)) a).mp h k hk)
    have hn : 0 < (countClass n k).card := by
      rw [card_countClass]
      exact Nat.choose_pos hk
    obtain ⟨x, hx⟩ := card_pos.mp hn
    simpa only [(mem_countClass x k).mp hx, he] using hg x
  · intro h
    exact ⟨a, fun x => h _ (successes_le x), fun _ _ => rfl⟩

/-- 倍乘后的伯努利方差无偏估计量给出此二次曲线的 Bernstein 系数。 -/
theorem bernsteinCurve_scaled_variance (hn : 2 ≤ n) (c : ℝ)
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    bernsteinCurve n (fun k => c * ((k : ℝ) * (n - (k : ℝ)) / (n * (n - 1 : ℝ)))) p =
      c * (p * (1 - p)) := by
  change mean p (fun x : Outcome n => c * varianceEstimate x) = _
  rw [mean_scale, (variance_umvu hn).1 p hp]

/-- 由完备性，表示此二次曲线的可达次数系数唯一。 -/
theorem bernsteinCurve_eq_scaled_variance_iff (hn : 2 ≤ n) (a : ℕ → ℝ) (c : ℝ) :
    (∀ p ∈ Set.Ioo (0 : ℝ) 1, bernsteinCurve n a p = c * (p * (1 - p))) ↔
      ∀ k ≤ n, a k = c * ((k : ℝ) * (n - (k : ℝ)) / (n * (n - 1 : ℝ))) := by
  let b (k : ℕ) := c * ((k : ℝ) * (n - (k : ℝ)) / (n * (n - 1 : ℝ)))
  change (∀ p ∈ Set.Ioo (0 : ℝ) 1, bernsteinCurve n a p = c * (p * (1 - p))) ↔
    ∀ k ≤ n, a k = b k
  have hb (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
      bernsteinCurve n b p = c * (p * (1 - p)) := bernsteinCurve_scaled_variance hn c p hp
  have he := mean_eq_bernsteinCurve_iff (fun x : Outcome n => a (successes x)) b
  constructor
  · intro h k hk
    exact (classMean_of_count a hk).symm.trans (he.mp (fun p hp => (h p hp).trans
      (hb p hp).symm) k hk)
  · intro h p hp
    exact (he.mpr (fun k hk => (classMean_of_count a hk).trans (h k hk)) p hp).trans (hb p hp)

/-- 两个整数中点之间没有别的整数，因此两侧的乘积都不超过中点乘积。 -/
private theorem count_mul_sub_le_midpoint (k n : ℕ) :
    (k : ℝ) * ((n : ℝ) - k) ≤
      ((n / 2 : ℕ) : ℝ) * ((n : ℝ) - ((n / 2 : ℕ) : ℝ)) := by
  by_cases hk : k ≤ n / 2
  · have h₁ : (k : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hk
    have h₂ : ((n / 2 : ℕ) : ℝ) + (k : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show n / 2 + k ≤ n by omega)
    have h := mul_nonneg (sub_nonneg.mpr h₁)
      (show 0 ≤ (n : ℝ) - ((n / 2 : ℕ) : ℝ) - k by linarith)
    nlinarith only [h]
  · have h₁ : ((n / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (show n / 2 ≤ k by omega)
    have h₂ : (n : ℝ) ≤ (k : ℝ) + ((n / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ k + n / 2 by omega)
    have h := mul_nonneg (sub_nonneg.mpr h₁)
      (show 0 ≤ (k : ℝ) - ((n : ℝ) - ((n / 2 : ℕ) : ℝ)) by linarith)
    nlinarith only [h]

/-- 系数的最大值出现在整数中点，因而只须检查该层的拒绝概率是否超过一。 -/
theorem exists_valid_mean_eq_scaled_variance_iff (hn : 2 ≤ n) {c : ℝ} (hc : 0 ≤ c) :
    (∃ φ : Outcome n → ℝ, Valid φ ∧
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, mean p φ = c * (p * (1 - p))) ↔
      c * ((n / 2 : ℕ) : ℝ) * ((n : ℝ) - ((n / 2 : ℕ) : ℝ)) ≤
        (n : ℝ) * ((n : ℝ) - 1) := by
  let b (k : ℕ) := c * ((k : ℝ) * (n - (k : ℝ)) / (n * (n - 1 : ℝ)))
  have hb (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
      bernsteinCurve n b p = c * (p * (1 - p)) := bernsteinCurve_scaled_variance hn c p hp
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) :=
    mul_pos (zero_lt_one.trans hn₁) (sub_pos.mpr hn₁)
  have hmid : n / 2 ≤ n := by omega
  have hb_le (k : ℕ) :
      b k ≤ 1 ↔ c * ((k : ℝ) * (n - (k : ℝ))) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    unfold b
    rw [← mul_div_assoc, div_le_iff₀ hden, one_mul]
  have he := exists_valid_mean_eq_bernsteinCurve_iff (n := n) b
  constructor
  · rintro ⟨φ, hv, h⟩
    have hI := he.mp ⟨φ, hv, fun p hp => (h p hp).trans (hb p hp).symm⟩
    simpa only [mul_assoc] using (hb_le (n / 2)).mp (hI _ hmid).2
  · intro h
    have hI (k : ℕ) (hk : k ≤ n) : b k ∈ Set.Icc (0 : ℝ) 1 := by
      have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
      refine ⟨mul_nonneg hc (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hk'))
        hden.le), (hb_le k).mpr ?_⟩
      exact (mul_le_mul_of_nonneg_left (count_mul_sub_le_midpoint k n) hc).trans
        (by simpa only [mul_assoc] using h)
    obtain ⟨φ, hv, hφ⟩ := he.mpr hI
    exact ⟨φ, hv, fun p hp => (hφ p hp).trans (hb p hp)⟩

/-- 相邻样本量 2m−1 和 2m 的最大可行倍数相同，均为 4−2/m。 -/
theorem exists_valid_mean_eq_scaled_variance_adjacent_iff {m : ℕ} (hm : 2 ≤ m)
    {c : ℝ} (hc : 0 ≤ c) :
    ((∃ φ : Outcome (2 * m - 1) → ℝ, Valid φ ∧
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, mean p φ = c * (p * (1 - p))) ↔
      c ≤ 4 - 2 / (m : ℝ)) ∧
    ((∃ φ : Outcome (2 * m) → ℝ, Valid φ ∧
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, mean p φ = c * (p * (1 - p))) ↔
      c ≤ 4 - 2 / (m : ℝ)) := by
  have hm₁ : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hm₀ : (0 : ℝ) < m := zero_lt_one.trans hm₁
  have hodd : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ 2 * m by omega)]
    push_cast
    rfl
  have hmid : (2 * m - 1) / 2 = m - 1 := by omega
  have hmid' : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
  constructor
  · rw [exists_valid_mean_eq_scaled_variance_iff (by omega) hc, hodd, hmid, hmid']
    have hdiff : 2 * (m : ℝ) - 1 - ((m : ℝ) - 1) = m := by ring
    have hden : 0 < ((m : ℝ) - 1) * m := mul_pos (sub_pos.mpr hm₁) hm₀
    rw [hdiff, mul_assoc c, ← le_div_iff₀ hden]
    have hquot : (2 * (m : ℝ) - 1) * (2 * (m : ℝ) - 1 - 1) /
        (((m : ℝ) - 1) * m) = 4 - 2 / (m : ℝ) := by
      field_simp [hm₀.ne', (sub_pos.mpr hm₁).ne']
      ring
    rw [hquot]
  · have hmid : (2 * m) / 2 = m := by omega
    rw [exists_valid_mean_eq_scaled_variance_iff (by omega) hc, hmid]
    push_cast
    have hdiff : 2 * (m : ℝ) - m = m := by ring
    rw [hdiff, mul_assoc c, ← le_div_iff₀ (mul_pos hm₀ hm₀)]
    have hquot : (2 * (m : ℝ)) * (2 * (m : ℝ) - 1) /
        ((m : ℝ) * m) = 4 - 2 / (m : ℝ) := by
      field_simp [hm₀.ne']
      ring
    rw [hquot]

/-- 拼接样本时，两个样本段的成功次数相加。 -/
private theorem successes_append {d : ℕ} (x : Outcome n) (y : Outcome d) :
    successes (Fin.append x y) = successes x + successes y := by
  have he {j : ℕ} (z : Outcome j) :
      successes z = ∑ i, if z i = true then (1 : ℕ) else 0 := by
    rw [successes, card_eq_sum_ones, sum_filter]
  simp only [he, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- 新增观测的总概率为一；忽略这些观测不会改变原检验的均值。 -/
private theorem mean_prefix (d : ℕ) (p : ℝ) (T : Outcome n → ℝ) :
    mean p (fun z : Outcome (n + d) => T (fun i => z (Fin.castAdd d i))) = mean p T := by
  calc
    _ = ∑ x : Outcome n, ∑ y : Outcome d, mass p x * mass p y * T x := by
      unfold mean
      rw [← (Fin.appendEquiv n d).sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      change mass p (Fin.append x y) * T (fun i => Fin.append x y (Fin.castAdd d i)) = _
      simp only [Fin.append_left, mass_eq_product, Fin.prod_univ_add, Fin.append_right]
    _ = mean p T := by
      unfold mean
      refine sum_congr rfl fun x _ => ?_
      simp_rw [mul_assoc, ← mul_sum, ← sum_mul, mass_sum, one_mul]

/-- 每个可达次数至少对应一个有序样本。 -/
private theorem exists_successes {k n : ℕ} (hk : k ≤ n) :
    ∃ x : Outcome n, successes x = k := by
  have hpos : 0 < (countClass n k).card := by
    rw [card_countClass]
    exact Nat.choose_pos hk
  obtain ⟨x, hx⟩ := card_pos.mp hpos
  exact ⟨x, (mem_countClass x k).mp hx⟩

/-- 合法检验的组内均值若为零或一，则组内每个值都是该端点。 -/
private theorem eq_of_classMean_endpoint (T : Outcome n → ℝ) (hv : Valid T)
    (x : Outcome n) {b : ℝ} (hb : b = 0 ∨ b = 1)
    (h : classMean T (successes x) = b) : T x = b := by
  let k := successes x
  have hk : k ≤ n := successes_le x
  have hx : x ∈ countClass n k := (mem_countClass x k).mpr rfl
  have hz := class_residual_sum T hk
  change classMean T k = b at h
  rw [h] at hz
  rcases hb with rfl | rfl
  · simp only [sub_zero] at hz
    exact (sum_eq_zero_iff_of_nonneg (fun y _ => (hv y).1)).mp hz x hx
  · have h₁ : ∑ y ∈ countClass n k, (1 - T y) = 0 := by
      simp_rw [show ∀ y, 1 - T y = -(T y - 1) by intro y; ring]
      rw [sum_neg_distrib, hz, neg_zero]
    exact eq_comm.mp (sub_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun y _ => sub_nonneg.mpr (hv y).2)).mp h₁ x hx))

/-- 同一条曲线若在两个不同样本量都由仅看成功次数的非随机化检验实现，
则在整个内部参数区间恒为零或恒为一。 -/
theorem count_nonrandomized_two_sample_sizes_constant {n m : ℕ} (hnm : n < m)
    (g : ℝ → ℝ)
    (hn : ∃ a : ℕ → ℝ, Nonrandomized (fun x : Outcome n => a (successes x)) ∧
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, bernsteinCurve n a p = g p)
    (hm : ∃ b : ℕ → ℝ, Nonrandomized (fun x : Outcome m => b (successes x)) ∧
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, bernsteinCurve m b p = g p) :
    (∀ p ∈ Set.Ioo (0 : ℝ) 1, g p = 0) ∨
      (∀ p ∈ Set.Ioo (0 : ℝ) 1, g p = 1) := by
  obtain ⟨a, ha, hag⟩ := hn
  obtain ⟨b, hb, hbg⟩ := hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm.le
  have hd : 1 ≤ d := by omega
  let T (z : Outcome (n + d)) := a (successes (fun i => z (Fin.castAdd d i)))
  have hv : Valid T := by
    intro z
    have hz : T z = 0 ∨ T z = 1 := ha (fun i => z (Fin.castAdd d i))
    rcases hz with h | h <;> simp [h]
  have hclass : ∀ k ≤ n + d, classMean T k = b k := by
    apply (mean_eq_bernsteinCurve_iff T b).mp
    intro p hp
    exact (mean_prefix d p (fun x : Outcome n => a (successes x))).trans
      ((hag p hp).trans (hbg p hp).symm)
  have hpoint (z : Outcome (n + d)) : T z = b (successes z) :=
    eq_of_classMean_endpoint T hv z (hb z) (hclass _ (successes_le z))
  obtain ⟨y₀, hy₀⟩ := exists_successes (n := d) (Nat.zero_le d)
  obtain ⟨y₁, hy₁⟩ := exists_successes hd
  -- 前段相差一次成功，后段以相反方向补偿，两个完整样本落在同一层。
  have hadj (k : ℕ) (hk : k < n) : a k = a (k + 1) := by
    obtain ⟨x, hx⟩ := exists_successes (Nat.le_of_lt hk)
    obtain ⟨x', hx'⟩ := exists_successes (Nat.succ_le_of_lt hk)
    have h₁ := hpoint (Fin.append x y₁)
    have h₀ := hpoint (Fin.append x' y₀)
    simp only [T, Fin.append_left, successes_append, hx, hx', hy₀, hy₁, Nat.add_zero]
      at h₁ h₀
    exact h₁.trans h₀.symm
  have hac (k : ℕ) (hk : k ≤ n) : a k = a 0 := by
    induction k with
    | zero => rfl
    | succ k ih => exact (hadj k (by omega)).symm.trans (ih (by omega))
  have hg (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) : g p = a 0 := by
    rw [← hag p hp, bernsteinCurve]
    have he : (fun x : Outcome n => a (successes x)) = fun _ => a 0 :=
      funext fun x => hac _ (successes_le x)
    rw [he, mean_const]
  obtain ⟨x₀, hx₀⟩ := exists_successes (Nat.zero_le n)
  rcases (show a 0 = 0 ∨ a 0 = 1 by simpa only [hx₀] using ha x₀) with h | h
  · exact Or.inl fun p hp => (hg p hp).trans h
  · exact Or.inr fun p hp => (hg p hp).trans h

end Probability.RealValued.Bernoulli.Realizability
