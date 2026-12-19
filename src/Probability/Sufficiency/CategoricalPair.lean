module

public import Probability.Sufficiency.FiniteModel
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

open Finset

namespace Probability.RealValued.CategoricalPair

/-- 参数遍历有限类别集上的所有概率向量，允许某些类别概率为零。 -/
structure Law (α : Type*) [Fintype α] where
  prob : α → ℝ
  nonneg : ∀ a, 0 ≤ prob a
  total : ∑ a, prob a = 1

variable {α : Type*} [Fintype α]

/-- 从同一个未知类别分布独立抽取两次。 -/
noncomputable def model (α : Type*) [Fintype α] : FiniteModel (Law α) (α × α) where
  weight q x := q.prob x.1 * q.prob x.2
  nonneg q x := mul_nonneg (q.nonneg _) (q.nonneg _)
  total q := by rw [Fintype.sum_prod_type, ← sum_mul_sum, q.total, mul_one]

def swapRel (x y : α × α) : Prop := y = x.swap

noncomputable def average (T : α × α → ℝ) (x : α × α) : ℝ :=
  (T x + T x.swap) / 2

/-- 两个排列等可能，故与任意对称函数相乘后，残差在交换下正负相消。 -/
theorem project (T : α × α → ℝ) : (model α).Projection swapRel T (average T) := by
  constructor
  · rintro x _ rfl
    simp [average, add_comm]
  · intro q f hf
    let d (x : α × α) := q.prob x.1 * q.prob x.2 * ((T x - average T x) * f x)
    have hd (x : α × α) : d x.swap = -d x := by
      unfold d average
      rw [← hf x x.swap rfl]
      simp only [Prod.swap_swap, Prod.fst_swap, Prod.snd_swap]
      ring
    have he : (∑ x : α × α, d x.swap) = ∑ x, d x := (Equiv.prodComm α α).sum_comp d
    simp_rw [hd, sum_neg_distrib] at he
    change ∑ x, d x = 0
    linarith

theorem sufficient (α : Type*) [Fintype α] : (model α).Sufficient swapRel :=
  fun T => ⟨average T, project T⟩

/-- 对角和非对角项都能用只支持在至多两个类别上的分布辨认。 -/
private noncomputable def twoPoint (a b : α) : Law α := by
  classical
  exact {
    prob := fun x => ((if x = a then (1 : ℝ) else 0) + (if x = b then 1 else 0)) / 2
    nonneg := by intro x; split_ifs <;> norm_num
    total := by rw [← sum_div, sum_add_distrib]; simp
  }

private theorem twoPoint_eval (a b : α) (T : α × α → ℝ) :
    (model α).expectation (twoPoint a b) T =
      (T (a,a) + T (a,b) + T (b,a) + T (b,b)) / 4 := by
  classical
  have he (f : α → ℝ) :
      ∑ x, (twoPoint a b).prob x * f x = (f a + f b) / 2 := by
    simp only [twoPoint, div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib]
    simp
  unfold FiniteModel.expectation
  rw [Fintype.sum_prod_type]
  change (∑ x, ∑ y, (twoPoint a b).prob x * (twoPoint a b).prob y * T (x,y)) = _
  simp_rw [mul_assoc, ← mul_sum, he]
  ring

/-- 先用单点分布确定对角线，再用两点均匀分布确定所有非对角输出。 -/
theorem complete (α : Type*) [Fintype α] : (model α).Complete swapRel := by
  intro T U hT hU he
  have hd (a : α) : T (a,a) = U (a,a) := by
    have h := he (twoPoint a a)
    rw [twoPoint_eval, twoPoint_eval] at h
    linarith
  funext ⟨a,b⟩
  have h := he (twoPoint a b)
  rw [twoPoint_eval, twoPoint_eval, hd a, hd b, ← hT (a,b) (b,a) rfl, ← hU (a,b) (b,a) rfl] at h
  linarith

/-- 例如 T 只读第一次的类别得分，最优规则就取两次得分的平均值。 -/
theorem optimal (T U : α × α → ℝ)
    (he : ∀ q, (model α).expectation q U = (model α).expectation q T) (q : Law α) :
    (model α).loss q (average T) ((model α).expectation q (average T)) ≤
      (model α).loss q U ((model α).expectation q U) :=
  FiniteModel.lehmannScheffe (sufficient α) (complete α) (project T).1
    (fun r => (he r).trans ((project T).preserves r)) q

end Probability.RealValued.CategoricalPair
