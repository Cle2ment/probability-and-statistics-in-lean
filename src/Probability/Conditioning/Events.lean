module

public import Probability.Finite.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
有理数有限分布上的事件条件化。按事件限制期望后再归一化；
零概率事件取零仅是计算约定，不把它解释成新的概率分布。
-/

open scoped BigOperators

namespace Probability.Distribution

variable {Ω : Type} (p : Distribution Ω)

/-- 不归一化的事件限制期望。 -/
def meanOn (X : Ω → ℚ) (B : Ω → Prop) [DecidablePred B] : ℚ :=
  p.mean fun ω => if B ω then X ω else 0

/-- 在事件上归一化的期望；事件概率为零时取零。 -/
def condMean (X : Ω → ℚ) (B : Ω → Prop) [DecidablePred B] : ℚ :=
  p.meanOn X B / p.prob B

/-- 条件概率，按交集概率除以条件事件概率计算。 -/
def condProb (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] : ℚ :=
  p.prob (fun ω => A ω ∧ B ω) / p.prob B

private theorem meanOn_eq_zero {B : Ω → Prop} [DecidablePred B]
    (hB : p.prob B = 0) (X : Ω → ℚ) : p.meanOn X B = 0 := by
  have aux (rows : List (Atom Ω))
      (h : (rows.map (fun r => r.weight * (if B r.outcome then 1 else 0))).sum = 0) :
      (rows.map (fun r => r.weight * (if B r.outcome then X r.outcome else 0))).sum = 0 := by
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      have hn : 0 ≤ (rs.map (fun r => r.weight * (if B r.outcome then 1 else 0))).sum := by
        apply List.sum_nonneg
        intro a ha
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp ha
        split <;> simp [s.nonneg]
      by_cases hr : B r.outcome
      · simp only [List.map_cons, List.sum_cons, ite_eq_left hr, mul_one] at h ⊢
        have hw : r.weight = 0 := by linarith [r.nonneg]
        rw [hw, zero_add] at h
        rw [hw, zero_mul, zero_add, ih h]
      · simp only [List.map_cons, List.sum_cons, ite_eq_right hr, mul_zero, zero_add] at h ⊢
        exact ih h
  exact aux p.rows hB

private theorem meanOn_indicator (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    p.meanOn (fun ω => if A ω then 1 else 0) B = p.prob (fun ω => A ω ∧ B ω) := by
  unfold meanOn prob
  congr 1
  funext ω
  by_cases ha : A ω <;> by_cases hb : B ω <;> simp [ha, hb]

/-- 条件概率是事件指示函数的条件期望。 -/
theorem condProb_eq_condMean_indicator (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    p.condProb A B = p.condMean (fun ω => if A ω then 1 else 0) B := by
  rw [condProb, condMean, meanOn_indicator]

theorem condProb_of_prob_eq_zero (A B : Ω → Prop) [DecidablePred A] [DecidablePred B]
    (hB : p.prob B = 0) : p.condProb A B = 0 := by simp [condProb, hB]

theorem condMean_of_prob_eq_zero (X : Ω → ℚ) (B : Ω → Prop) [DecidablePred B]
    (hB : p.prob B = 0) : p.condMean X B = 0 := by simp [condMean, hB]

/-- 即使条件事件概率为零，乘回该概率仍能恢复未归一化的期望。 -/
theorem prob_mul_condMean (X : Ω → ℚ) (B : Ω → Prop) [DecidablePred B] :
    p.prob B * p.condMean X B = p.meanOn X B := by
  by_cases hB : p.prob B = 0
  · simp [hB, p.meanOn_eq_zero hB X]
  · unfold condMean
    field_simp

/-- 乘法公式无需排除零概率条件事件。 -/
theorem prob_mul_condProb (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    p.prob B * p.condProb A B = p.prob (fun ω => A ω ∧ B ω) := by
  rw [condProb_eq_condMean_indicator, prob_mul_condMean, meanOn_indicator]

private theorem mean_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℚ) :
    p.mean (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, p.mean (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using p.mean_const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, p.mean_add, ih]

private theorem sum_meanOn_fibers {ι : Type*} (s : Finset ι) (G : Ω → ι)
    [DecidableEq ι] (hs : ∀ ω, G ω ∈ s) (X : Ω → ℚ) :
    ∑ i ∈ s, p.meanOn X (fun ω => G ω = i) = p.mean X := by
  unfold meanOn
  rw [← mean_finset_sum]
  congr 1
  funext ω
  simp [hs ω]

/-- 把每个样本映到其所属组的条件均值。 -/
def groupCondMean {ι : Type*} [DecidableEq ι] (G : Ω → ι) (X : Ω → ℚ) (ω : Ω) : ℚ :=
  p.condMean X (fun x => G x = G ω)

/-- 分组条件期望在每个组上保留原变量的未归一化期望。 -/
theorem meanOn_groupCondMean {ι : Type*} [DecidableEq ι] (G : Ω → ι) (X : Ω → ℚ) (i : ι) :
    p.meanOn (p.groupCondMean G X) (fun ω => G ω = i) =
      p.meanOn X (fun ω => G ω = i) := by
  rw [← p.prob_mul_condMean X (fun ω => G ω = i), mul_comm]
  unfold meanOn prob
  rw [← p.mean_scale]
  congr 1
  funext ω
  by_cases h : G ω = i <;> simp [groupCondMean, h]

/-- 对分组条件期望再取期望，得到原期望。 -/
theorem mean_groupCondMean {ι : Type*} [DecidableEq ι] (s : Finset ι) (G : Ω → ι)
    (hs : ∀ ω, G ω ∈ s) (X : Ω → ℚ) : p.mean (p.groupCondMean G X) = p.mean X := by
  rw [← p.sum_meanOn_fibers s G hs (p.groupCondMean G X)]
  simp_rw [p.meanOn_groupCondMean]
  exact p.sum_meanOn_fibers s G hs X

/-- 按组取值的乘子不能区分原变量和它的分组条件期望。 -/
theorem mean_mul_groupCondMean {ι : Type*} [DecidableEq ι] (s : Finset ι) (G : Ω → ι)
    (hs : ∀ ω, G ω ∈ s) (X : Ω → ℚ) (Z : ι → ℚ) :
    p.mean (fun ω => Z (G ω) * X ω) =
      p.mean (fun ω => Z (G ω) * p.groupCondMean G X ω) := by
  have factor (Y : Ω → ℚ) (i : ι) :
      p.meanOn (fun ω => Z (G ω) * Y ω) (fun ω => G ω = i) =
        Z i * p.meanOn Y (fun ω => G ω = i) := by
    unfold meanOn
    rw [← p.mean_scale]
    congr 1
    funext ω
    by_cases h : G ω = i <;> simp [h]
  rw [← p.sum_meanOn_fibers s G hs (fun ω => Z (G ω) * X ω),
    ← p.sum_meanOn_fibers s G hs (fun ω => Z (G ω) * p.groupCondMean G X ω)]
  simp_rw [factor, p.meanOn_groupCondMean]

/-- 当较粗分组由较细分组决定时，连续条件化与直接按较粗分组条件化相同。 -/
theorem groupCondMean_tower {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (G : Ω → ι) (hs : ∀ ω, G ω ∈ s) (H : ι → κ) (X : Ω → ℚ) :
    p.groupCondMean (H ∘ G) (p.groupCondMean G X) = p.groupCondMean (H ∘ G) X := by
  funext ω
  unfold groupCondMean condMean
  congr 1
  have h := p.mean_mul_groupCondMean s G hs X (fun i => if H i = H (G ω) then 1 else 0)
  simpa [meanOn, Function.comp_def, ite_mul, groupCondMean, condMean] using h.symm

/-- 有限分组的条件期望按组概率加权后恢复原期望；允许空组或零概率组。 -/
theorem sum_prob_mul_condMean {ι : Type*} (s : Finset ι) (G : Ω → ι)
    [DecidableEq ι] (hs : ∀ ω, G ω ∈ s) (X : Ω → ℚ) :
    ∑ i ∈ s, p.prob (fun ω => G ω = i) * p.condMean X (fun ω => G ω = i) = p.mean X := by
  simp only [prob_mul_condMean]
  exact p.sum_meanOn_fibers s G hs X

/-- 全概率公式：分组变量的各原像是互斥且穷尽的事件。 -/
theorem totalProbability {ι : Type*} (s : Finset ι) (G : Ω → ι)
    [DecidableEq ι] (hs : ∀ ω, G ω ∈ s) (A : Ω → Prop) [DecidablePred A] :
    ∑ i ∈ s, p.prob (fun ω => G ω = i) * p.condProb A (fun ω => G ω = i) = p.prob A := by
  simp only [condProb_eq_condMean_indicator]
  exact p.sum_prob_mul_condMean s G hs _

/-- 贝叶斯反演只需要分母事件概率非零；作为先验的事件允许概率为零。 -/
theorem bayes (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] (hB : p.prob B ≠ 0) :
    p.condProb A B = p.prob A * p.condProb B A / p.prob B := by
  apply (eq_div_iff hB).2
  rw [mul_comm (p.condProb A B), p.prob_mul_condProb, p.prob_mul_condProb]
  congr 1
  funext ω
  exact propext and_comm

/-- 把全概率公式代入贝叶斯反演的分母。 -/
theorem bayes_fibers {ι : Type*} (s : Finset ι) (G : Ω → ι)
    [DecidableEq ι] (hs : ∀ ω, G ω ∈ s) (A : Ω → Prop) [DecidablePred A]
    (hA : p.prob A ≠ 0) (i : ι) :
    p.condProb (fun ω => G ω = i) A =
      (p.prob (fun ω => G ω = i) * p.condProb A (fun ω => G ω = i)) /
        (∑ j ∈ s, p.prob (fun ω => G ω = j) * p.condProb A (fun ω => G ω = j)) := by
  rw [p.totalProbability s G hs A]
  exact p.bayes _ A hA

end Probability.Distribution
