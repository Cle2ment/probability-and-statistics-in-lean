module

public import Probability.Models.Finite
import Mathlib.Data.Finset.Max

@[expose] public section

open Finset

namespace Probability.RealValued.FiniteModel

variable {Θ Ω : Type*} [Fintype Ω] (M : FiniteModel Θ Ω)

/-- 事件的概率是事件中所有样本的概率质量之和。 -/
noncomputable def eventProb (θ : Θ) (A : Set Ω) : ℝ := by
  classical
  exact ∑ x, if x ∈ A then M.weight θ x else 0

theorem eventProb_mono (θ : Θ) {A B : Set Ω} (h : A ⊆ B) :
    M.eventProb θ A ≤ M.eventProb θ B := by
  classical
  unfold eventProb
  refine sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ A
  · simp [hx, h hx]
  · by_cases hy : x ∈ B <;> simp [hx, hy, M.nonneg θ x]

theorem eventProb_compl (θ : Θ) (A : Set Ω) :
    M.eventProb θ Aᶜ = 1 - M.eventProb θ A := by
  classical
  have h : M.eventProb θ Aᶜ + M.eventProb θ A = 1 := by
    unfold eventProb
    rw [← sum_add_distrib, ← M.total θ]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ A <;> simp [hx]
  exact eq_sub_of_add_eq h

theorem eventProb_union_le (θ : Θ) (A B : Set Ω) :
    M.eventProb θ (A ∪ B) ≤ M.eventProb θ A + M.eventProb θ B := by
  classical
  unfold eventProb
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ A <;> by_cases hy : x ∈ B <;> simp [hx, hy, M.nonneg θ x]

/-- 非随机化检验的反演：保留所有不拒绝的候选参数。 -/
def testInversion (reject : Θ → Ω → Prop) (x : Ω) : Set Θ :=
  {θ | ¬ reject θ x}

/-- 在真参数下，反演所得集合的覆盖概率恰等于一减该检验的拒绝概率。 -/
theorem coverage_testInversion (reject : Θ → Ω → Prop) (θ : Θ) :
    M.eventProb θ {x | θ ∈ testInversion reject x} =
      1 - M.eventProb θ {x | reject θ x} :=
  M.eventProb_compl θ {x | reject θ x}

/-- 各原假设的拒绝概率上界直接给出反演置信集合的覆盖率下界。 -/
theorem coverage_testInversion_ge (reject : Θ → Ω → Prop) (θ : Θ) (α : ℝ)
    (h : M.eventProb θ {x | reject θ x} ≤ α) :
    1 - α ≤ M.eventProb θ {x | θ ∈ testInversion reject x} := by
  rw [M.coverage_testInversion]
  exact sub_le_sub_left h 1

/-- 有限样本中，下尾概率是超均匀的：满足阈值的样本若非空，
它们的统计量最大值给出一个包含这些样本的下尾事件。 -/
theorem lowerTail_superuniform {S : Type*} [LinearOrder S] (θ : Θ) (T : Ω → S)
    {t : ℝ} (ht : 0 ≤ t) :
    M.eventProb θ {x | M.eventProb θ {y | T y ≤ T x} ≤ t} ≤ t := by
  classical
  let A : Set Ω := {x | M.eventProb θ {y | T y ≤ T x} ≤ t}
  change M.eventProb θ A ≤ t
  let values := (univ.filter fun x => x ∈ A).image T
  by_cases h : values.Nonempty
  · obtain ⟨x₀, hx₀, heq⟩ := mem_image.mp (max'_mem values h)
    have hA : x₀ ∈ A := (mem_filter.mp hx₀).2
    refine (M.eventProb_mono θ (B := {y | T y ≤ T x₀}) ?_).trans hA
    intro x hx
    change T x ≤ T x₀
    rw [heq]
    exact le_max' values _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩)
  · have hA (x : Ω) : x ∉ A := fun hx =>
      h ⟨T x, mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩⟩
    simpa [eventProb, hA] using ht

/-- 对统计量取反序，同一超均匀结论适用于上尾。 -/
theorem upperTail_superuniform {S : Type*} [LinearOrder S] (θ : Θ) (T : Ω → S)
    {t : ℝ} (ht : 0 ≤ t) :
    M.eventProb θ {x | M.eventProb θ {y | T x ≤ T y} ≤ t} ≤ t :=
  M.lowerTail_superuniform (S := Sᵒᵈ) θ T ht

end Probability.RealValued.FiniteModel
