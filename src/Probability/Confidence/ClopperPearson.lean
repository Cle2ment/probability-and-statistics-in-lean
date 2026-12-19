module

public import Probability.Confidence.Inversion
public import Probability.Testing.Binomial
public import Mathlib.Order.Interval.Set.OrdConnected

@[expose] public section

open Finset

namespace Probability.RealValued.Bernoulli

/-- 二项分布的下尾概率，含观测到的成功次数。 -/
noncomputable def lowerCountTail (n k : ℕ) (p : ℝ) : ℝ :=
  mean p (fun x : Outcome n => if successes x ≤ k then 1 else 0)

/-- 二项分布的上尾概率，含观测到的成功次数。 -/
noncomputable def upperCountTail (n k : ℕ) (p : ℝ) : ℝ :=
  mean p (fun x : Outcome n => if k ≤ successes x then 1 else 0)

/-- 下尾概率等于从零到观测成功次数的二项质量之和。 -/
theorem lowerCountTail_sum (n k : ℕ) (p : ℝ) :
    lowerCountTail n k p = ∑ j ∈ range (n + 1),
      if j ≤ k then (n.choose j : ℝ) * bernoulliLikelihood n j p else 0 := by
  unfold lowerCountTail
  rw [mean_of_count n p (fun j => if j ≤ k then 1 else 0)]
  simp only [mul_ite, mul_one, mul_zero]

/-- 上尾概率等于从观测成功次数到样本量的二项质量之和。 -/
theorem upperCountTail_sum (n k : ℕ) (p : ℝ) :
    upperCountTail n k p = ∑ j ∈ range (n + 1),
      if k ≤ j then (n.choose j : ℝ) * bernoulliLikelihood n j p else 0 := by
  unfold upperCountTail
  rw [mean_of_count n p (fun j => if k ≤ j then 1 else 0)]
  simp only [mul_ite, mul_one, mul_zero]

private theorem lowerCountTail_eq_event (n k : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    lowerCountTail n k p = (experiment n).eventProb p {x | successes x ≤ k} := by
  classical
  unfold lowerCountTail mean FiniteModel.eventProb
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : successes x ≤ k <;> simp [hx, experiment]

private theorem upperCountTail_eq_event (n k : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    upperCountTail n k p = (experiment n).eventProb p {x | k ≤ successes x} := by
  classical
  unfold upperCountTail mean FiniteModel.eventProb
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : k ≤ successes x <;> simp [hx, experiment]

/-- 将成功次数下尾和上尾的检验反演，两个尾部各分配 α/2。 -/
def clopperPearson (n k : ℕ) (α : ℝ) : Set ℝ :=
  {p | p ∈ Set.Icc (0 : ℝ) 1 ∧ α / 2 ≤ lowerCountTail n k p ∧
    α / 2 ≤ upperCountTail n k p}

theorem lowerCountTail_antitone (n k : ℕ) :
    AntitoneOn (lowerCountTail n k) (Set.Icc (0 : ℝ) 1) := by
  intro p hp q hq hpq
  have h := mean_count_mono (n := n) hp hq hpq
    (fun j => if j ≤ k then (0 : ℝ) else 1) (by
      intro a b hab
      by_cases hb : b ≤ k
      · simp [hb, hab.trans hb]
      · by_cases ha : a ≤ k <;> simp [ha, hb])
  have hmean (r : ℝ) : mean r (fun x : Outcome n => if successes x ≤ k then 0 else 1) =
      1 - lowerCountTail n k r := by
    calc
      _ = mean r (fun x : Outcome n => 1 - (if successes x ≤ k then 1 else 0)) := by
        congr 1
        funext x
        by_cases hx : successes x ≤ k <;> simp [hx]
      _ = _ := by rw [mean_sub, mean_const, lowerCountTail]
  rw [hmean p, hmean q] at h
  linarith only [h]

theorem upperCountTail_monotone (n k : ℕ) :
    MonotoneOn (upperCountTail n k) (Set.Icc (0 : ℝ) 1) := by
  intro p hp q hq hpq
  apply mean_count_mono hp hq hpq (fun j => if k ≤ j then (1 : ℝ) else 0)
  intro a b hab
  by_cases ha : k ≤ a
  · simp [ha, ha.trans hab]
  · by_cases hb : k ≤ b <;> simp [ha, hb]

/-- 参数越大，上尾越大而下尾越小；同时通过两尾检验的参数构成一个区间。 -/
theorem clopperPearson_ordConnected (n k : ℕ) (α : ℝ) :
    (clopperPearson n k α).OrdConnected := by
  refine ⟨?_⟩
  intro p hp q hq r hr
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.1.trans hr.1, hr.2.trans hq.1.2⟩
  exact ⟨hr', hq.2.1.trans (lowerCountTail_antitone n k hr' hq.1 hr.2),
    hp.2.2.trans (upperCountTail_monotone n k hp.1 hr' hr.1)⟩

/-- 真参数的覆盖概率，在全部有序样本上求和。 -/
noncomputable def clopperPearsonCoverage (n : ℕ) (α : ℝ)
    (p : Set.Icc (0 : ℝ) 1) : ℝ :=
  (experiment n).eventProb p {x | (p : ℝ) ∈ clopperPearson n (successes x) α}

/-- 任意有限样本量和闭参数区间内的真参数，覆盖率至少为 1 − α。 -/
theorem clopperPearson_coverage (n : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (p : Set.Icc (0 : ℝ) 1) : 1 - α ≤ clopperPearsonCoverage n α p := by
  let M := experiment n
  let L : Set (Outcome n) := {x | lowerCountTail n (successes x) p < α / 2}
  let U : Set (Outcome n) := {x | upperCountTail n (successes x) p < α / 2}
  have hL : M.eventProb p L ≤ α / 2 := by
    refine (M.eventProb_mono p (B :=
      {x | M.eventProb p {y | successes y ≤ successes x} ≤ α / 2}) ?_).trans
      (M.lowerTail_superuniform p successes (div_nonneg hα (by norm_num)))
    intro x hx
    change (experiment n).eventProb p {y | successes y ≤ successes x} ≤ α / 2
    rw [← lowerCountTail_eq_event n (successes x) p]
    exact hx.le
  have hU : M.eventProb p U ≤ α / 2 := by
    refine (M.eventProb_mono p (B :=
      {x | M.eventProb p {y | successes x ≤ successes y} ≤ α / 2}) ?_).trans
      (M.upperTail_superuniform p successes (div_nonneg hα (by norm_num)))
    intro x hx
    change (experiment n).eventProb p {y | successes x ≤ successes y} ≤ α / 2
    rw [← upperCountTail_eq_event n (successes x) p]
    exact hx.le
  have hreject : M.eventProb p (L ∪ U) ≤ α := by
    calc
      M.eventProb p (L ∪ U) ≤ M.eventProb p L + M.eventProb p U := M.eventProb_union_le p L U
      _ ≤ α / 2 + α / 2 := add_le_add hL hU
      _ = α := by ring
  let reject : Set.Icc (0 : ℝ) 1 → Outcome n → Prop :=
    fun q x => lowerCountTail n (successes x) q < α / 2 ∨
      upperCountTail n (successes x) q < α / 2
  have heq : {x | (p : ℝ) ∈ clopperPearson n (successes x) α} =
      {x | p ∈ FiniteModel.testInversion reject x} := by
    ext x
    simp [FiniteModel.testInversion, reject, clopperPearson, p.property.1, p.property.2, not_lt]
  rw [clopperPearsonCoverage, heq]
  exact M.coverage_testInversion_ge reject p α hreject

/-- 没有成功时，下尾是所有试验均失败的概率。 -/
theorem lowerCountTail_zero (n : ℕ) (p : ℝ) :
    lowerCountTail n 0 p = (1 - p) ^ n := by
  simp [lowerCountTail_sum, bernoulliLikelihood]

/-- 全部成功时，上尾是所有试验均成功的概率。 -/
theorem upperCountTail_all (n : ℕ) (p : ℝ) :
    upperCountTail n n p = p ^ n := by
  rw [upperCountTail_sum]
  calc
    _ = ∑ k ∈ range (n + 1), if k = n then p ^ n else 0 := by
      refine sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
      by_cases h : k = n
      · subst k
        simp [bernoulliLikelihood]
      · simp [h, show ¬ n ≤ k from fun h' => h (le_antisymm hkn h')]
    _ = p ^ n := by simp

private theorem upperCountTail_zero (n : ℕ) (p : ℝ) :
    upperCountTail n 0 p = 1 := by simp [upperCountTail, mean_const]

private theorem lowerCountTail_all (n : ℕ) (p : ℝ) :
    lowerCountTail n n p = 1 := by simp [lowerCountTail, successes_le, mean_const]

/-- 零成功只对参数施加一个上界，由全失败概率确定。 -/
theorem clopperPearson_zero (n : ℕ) {α : ℝ} (hα : α ≤ 2) :
    clopperPearson n 0 α = {p | p ∈ Set.Icc (0 : ℝ) 1 ∧ α / 2 ≤ (1 - p) ^ n} := by
  ext p
  have h : α / 2 ≤ 1 := by linarith
  simp [clopperPearson, lowerCountTail_zero, upperCountTail_zero, h]

/-- 全成功只对参数施加一个下界，由全成功概率确定。 -/
theorem clopperPearson_all (n : ℕ) {α : ℝ} (hα : α ≤ 2) :
    clopperPearson n n α = {p | p ∈ Set.Icc (0 : ℝ) 1 ∧ α / 2 ≤ p ^ n} := by
  ext p
  have h : α / 2 ≤ 1 := by linarith
  simp [clopperPearson, lowerCountTail_all, upperCountTail_all, h]

private theorem clopperPearson_coverage_one_of_support (n : ℕ) (α : ℝ)
    (p : Set.Icc (0 : ℝ) 1) (h : ∀ x : Outcome n, mass p x ≠ 0 →
      (p : ℝ) ∈ clopperPearson n (successes x) α) :
    clopperPearsonCoverage n α p = 1 := by
  classical
  unfold clopperPearsonCoverage FiniteModel.eventProb
  calc
    _ = ∑ x : Outcome n, mass p x := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : mass p x = 0
      · simp [experiment, hx]
      · simp [experiment, h x hx]
    _ = 1 := mass_sum n p

/-- 真参数为 0 时，所有概率质量都集中在零成功，覆盖率为 1。 -/
theorem clopperPearson_coverage_at_zero (n : ℕ) {α : ℝ} (hα : α ≤ 2) :
    clopperPearsonCoverage n α ⟨0, by simp⟩ = 1 := by
  apply clopperPearson_coverage_one_of_support
  intro x hx
  change mass 0 x ≠ 0 at hx
  have hzero : successes x = 0 := by
    by_contra hk
    exact hx (by simp [mass, bernoulliLikelihood, zero_pow hk])
  have h : α / 2 ≤ 1 := by linarith
  change (0 : ℝ) ∈ clopperPearson n (successes x) α
  rw [hzero, clopperPearson_zero n hα]
  simpa

/-- 真参数为 1 时，所有概率质量都集中在全成功，覆盖率为 1。 -/
theorem clopperPearson_coverage_at_one (n : ℕ) {α : ℝ} (hα : α ≤ 2) :
    clopperPearsonCoverage n α ⟨1, by simp⟩ = 1 := by
  apply clopperPearson_coverage_one_of_support
  intro x hx
  change mass 1 x ≠ 0 at hx
  have hall : successes x = n := by
    by_contra hk
    have hd : n - successes x ≠ 0 := by have := successes_le x; omega
    exact hx (by simp [mass, bernoulliLikelihood, zero_pow hd])
  have h : α / 2 ≤ 1 := by linarith
  change (1 : ℝ) ∈ clopperPearson n (successes x) α
  rw [hall, clopperPearson_all n hα]
  simpa

/-- 公平硬币只抛一次时，两种结果都包含真参数，实际覆盖率严格高于 1/2。 -/
theorem clopperPearson_strict_conservatism :
    1 - (1 / 2 : ℝ) <
      clopperPearsonCoverage 1 (1 / 2) ⟨1 / 2, by constructor <;> norm_num⟩ := by
  have heq : clopperPearsonCoverage 1 (1 / 2) ⟨1 / 2, by constructor <;> norm_num⟩ = 1 := by
    apply clopperPearson_coverage_one_of_support
    intro x _
    have h₀ : successes x ≤ 1 := successes_le x
    have h₂ : (1 / 2 : ℝ) ≤ 2 := by norm_num
    change (1 / 2 : ℝ) ∈ clopperPearson 1 (successes x) (1 / 2)
    rcases Nat.eq_zero_or_pos (successes x) with hk | hk
    · rw [hk, clopperPearson_zero 1 h₂]
      norm_num
    · have h₁ : successes x = 1 := by omega
      rw [h₁, clopperPearson_all 1 h₂]
      norm_num
  rw [heq]
  norm_num

end Probability.RealValued.Bernoulli
