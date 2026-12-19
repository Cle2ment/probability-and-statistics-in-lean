module

public import Probability.Confidence.ClopperPearson
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

@[expose] public section

open Finset

namespace Probability.RealValued.Bernoulli

private theorem continuous_count_mean (n : ℕ) (g : ℕ → ℝ) :
    Continuous (fun p : ℝ => mean p (fun x : Outcome n => g (successes x))) := by
  unfold mean
  refine continuous_finsetSum _ fun x _ => ?_
  unfold mass bernoulliLikelihood
  exact ((continuous_id.pow _).mul ((continuous_const.sub continuous_id).pow _)).mul continuous_const

/-- 下尾概率是参数的连续函数。 -/
theorem continuous_lowerCountTail (n k : ℕ) : Continuous (lowerCountTail n k) :=
  continuous_count_mean n (fun j => if j ≤ k then 1 else 0)

/-- 上尾概率是参数的连续函数。 -/
theorem continuous_upperCountTail (n k : ℕ) : Continuous (upperCountTail n k) :=
  continuous_count_mean n (fun j => if k ≤ j then 1 else 0)

/-- 两个尾事件的并集是整个样本空间；其中恰好 k 次成功的质量计入两个尾部。 -/
theorem one_le_lowerCountTail_add_upperCountTail (n k : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ lowerCountTail n k p + upperCountTail n k p := by
  unfold lowerCountTail upperCountTail mean
  rw [← sum_add_distrib]
  calc
    1 = ∑ x : Outcome n, mass p x := (mass_sum n p).symm
    _ ≤ _ := by
      refine sum_le_sum fun x _ => ?_
      have hm : 0 ≤ mass p x := (experiment n).nonneg ⟨p, hp⟩ x
      rcases le_total (successes x) k with h | h
      · by_cases hh : k ≤ successes x <;> simp [h, hh, hm]
      · by_cases hh : successes x ≤ k <;> simp [h, hh, hm]

private theorem count_mean_eq_one_on_support (n : ℕ) (p : ℝ) (g : ℕ → ℝ)
    (h : ∀ x : Outcome n, mass p x ≠ 0 → g (successes x) = 1) :
    mean p (fun x : Outcome n => g (successes x)) = 1 := by
  unfold mean
  calc
    _ = ∑ x : Outcome n, mass p x := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : mass p x = 0
      · simp [hx]
      · simp [h x hx]
    _ = 1 := mass_sum n p

private theorem lowerCountTail_at_zero (n k : ℕ) : lowerCountTail n k 0 = 1 := by
  unfold lowerCountTail
  refine count_mean_eq_one_on_support n 0 (fun j => if j ≤ k then 1 else 0) fun x hx => ?_
  have hz : successes x = 0 := by
    by_contra hk
    exact hx (by simp [mass, bernoulliLikelihood, zero_pow hk])
  simp [hz]

private theorem upperCountTail_at_one {n k : ℕ} (hkn : k ≤ n) : upperCountTail n k 1 = 1 := by
  unfold upperCountTail
  refine count_mean_eq_one_on_support n 1 (fun j => if k ≤ j then 1 else 0) fun x hx => ?_
  have hn : successes x = n := by
    by_contra hk
    have hd : n - successes x ≠ 0 := Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (successes_le x) hk)
    exact hx (by simp [mass, bernoulliLikelihood, zero_pow hd])
  simp [hn, hkn]

/-- 若参数 1 的下尾已至少为一半，取参数 1；否则连续下尾从参数 0 处的 1
降到一半，而另一尾由两尾概率之和至少为 1 得到同样的下界。 -/
theorem clopperPearson_nonempty {n k : ℕ} {α : ℝ} (hkn : k ≤ n) (hα : α ≤ 1) :
    (clopperPearson n k α).Nonempty := by
  have ha : α / 2 ≤ 1 / 2 := by linarith
  by_cases h : (1 / 2 : ℝ) ≤ lowerCountTail n k 1
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ha.trans h, ?_⟩
    rw [upperCountTail_at_one hkn]
    linarith
  · have ht : (1 / 2 : ℝ) ∈ Set.Icc (lowerCountTail n k 1) (lowerCountTail n k 0) := by
      exact ⟨(lt_of_not_ge h).le, by rw [lowerCountTail_at_zero]; norm_num⟩
    obtain ⟨p, hp, heq⟩ := intermediate_value_Icc' zero_le_one
      (continuous_lowerCountTail n k).continuousOn ht
    refine ⟨p, hp, heq ▸ ha, ha.trans ?_⟩
    have hsum := one_le_lowerCountTail_add_upperCountTail n k hp
    linarith

/-- 两个尾概率的阈值条件均定义闭集。 -/
theorem clopperPearson_isClosed (n k : ℕ) (α : ℝ) :
    IsClosed (clopperPearson n k α) := by
  exact isClosed_Icc.inter
    ((isClosed_le continuous_const (continuous_lowerCountTail n k)).inter
      (isClosed_le continuous_const (continuous_upperCountTail n k)))

/-- 有效成功次数和显著性水平给出非空闭区间，两个端点均落在参数空间内。 -/
theorem clopperPearson_eq_Icc {n k : ℕ} {α : ℝ} (hkn : k ≤ n)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ l u : ℝ, 0 ≤ l ∧ l ≤ u ∧ u ≤ 1 ∧ clopperPearson n k α = Set.Icc l u := by
  have hcompact : IsCompact (clopperPearson n k α) :=
    isCompact_Icc.of_isClosed_subset (clopperPearson_isClosed n k α) fun _ hp => hp.1
  have hne := clopperPearson_nonempty hkn hα.2
  obtain ⟨l, hl, hmin⟩ := hcompact.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨u, hu, hmax⟩ := hcompact.exists_isMaxOn hne continuous_id.continuousOn
  exact ⟨l, u, hl.1.1, hmin hu, hu.1.2,
    Set.Subset.antisymm (fun _ hp => ⟨hmin hp, hmax hp⟩)
      ((clopperPearson_ordConnected n k α).out hl hu)⟩

/-- 空样本的两个尾概率都是 1，因此整个参数区间都被保留。 -/
theorem clopperPearson_empty_sample {α : ℝ} (hα : α ≤ 1) :
    clopperPearson 0 0 α = Set.Icc (0 : ℝ) 1 := by
  rw [clopperPearson_zero 0 (by linarith)]
  ext p
  change (p ∈ Set.Icc (0 : ℝ) 1 ∧ α / 2 ≤ (1 - p) ^ 0) ↔ p ∈ Set.Icc (0 : ℝ) 1
  exact ⟨And.left, fun hp => ⟨hp, by rw [pow_zero]; linarith⟩⟩

end Probability.RealValued.Bernoulli
