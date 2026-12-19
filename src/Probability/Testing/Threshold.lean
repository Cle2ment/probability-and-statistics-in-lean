module

public import Probability.Testing.NeymanPearson
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace Probability.RealValued.Testing

variable {Ω Θ : Type*}

/-- 似然对比为正时拒绝，为负时接受，相等时以概率 `γ` 拒绝。 -/
noncomputable def thresholdTest [Fintype Ω] (M : FiniteModel Θ Ω) (θ₀ θ₁ : Θ)
    (c γ : ℝ) (x : Ω) : ℝ :=
  if c * M.weight θ₀ x < M.weight θ₁ x then 1
  else if M.weight θ₁ x < c * M.weight θ₀ x then 0 else γ

/-- 统计量大于临界值时拒绝，小于时接受，相等时以概率 `γ` 拒绝。 -/
noncomputable def upperTailTest (S : Ω → ℝ) (c γ : ℝ) (x : Ω) : ℝ :=
  if c < S x then 1 else if S x < c then 0 else γ

/-- 边界随机化概率合法时，上尾检验也是合法的。 -/
theorem upperTailTest_valid (S : Ω → ℝ) (c : ℝ) {γ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) : Valid (upperTailTest S c γ) := by
  intro x
  unfold upperTailTest
  split
  · exact ⟨zero_le_one, le_rfl⟩
  · split
    · exact ⟨le_rfl, zero_le_one⟩
    · exact hγ

variable [Fintype Ω]

private noncomputable def strictTail (M : FiniteModel Θ Ω) (θ₀ : Θ) (S : Ω → ℝ) (t : ℝ) : ℝ :=
  ∑ x, if t < S x then M.weight θ₀ x else 0

private noncomputable def weakTail (M : FiniteModel Θ Ω) (θ₀ : Θ) (S : Ω → ℝ) (t : ℝ) : ℝ :=
  ∑ x, if t ≤ S x then M.weight θ₀ x else 0

/-- 取正原假设权重上满足严格尾概率约束的最小统计量取值。 -/
private theorem exists_tail_bracket (M : FiniteModel Θ Ω) (θ₀ : Θ) (S : Ω → ℝ) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ c : ℝ, (∃ x, 0 < M.weight θ₀ x ∧ S x = c) ∧ strictTail M θ₀ S c ≤ α ∧ α ≤ weakTail M θ₀ S c := by
  classical
  let s : Finset ℝ := (Finset.univ.filter fun x => 0 < M.weight θ₀ x).image S
  have hs : ∀ t, t ∈ s ↔ ∃ x, 0 < M.weight θ₀ x ∧ S x = t := by
    intro t
    simp [s]
  have hr : ∀ x, 0 < M.weight θ₀ x → S x ∈ s := fun x hx => (hs _).2 ⟨x, hx, rfl⟩
  have hz : ∀ x, ¬ 0 < M.weight θ₀ x → M.weight θ₀ x = 0 :=
    fun x hx => le_antisymm (le_of_not_gt hx) (M.nonneg θ₀ x)
  have hsne : s.Nonempty := by
    by_contra hn
    have hw : ∀ x, M.weight θ₀ x = 0 := fun x =>
      hz x fun hx => hn ⟨S x, hr x hx⟩
    simpa [hw] using M.total θ₀
  let u := s.max' hsne
  have hu : strictTail M θ₀ S u = 0 := by
    unfold strictTail
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : 0 < M.weight θ₀ x
    · exact ite_eq_right (not_lt_of_ge (Finset.le_max' s _ (hr x hx)))
    · simp [hz x hx]
  let good := s.filter fun t => strictTail M θ₀ S t ≤ α
  have hg : good.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.max'_mem s hsne, hu ▸ hα₀⟩⟩
  let c := good.min' hg
  have hc := Finset.mem_filter.mp (Finset.min'_mem good hg)
  refine ⟨c, (hs c).mp hc.1, hc.2, ?_⟩
  let below := s.filter fun t => t < c
  by_cases hb : below.Nonempty
  · let b := below.max' hb
    have hbmem := Finset.mem_filter.mp (Finset.max'_mem below hb)
    have hbgt : α < strictTail M θ₀ S b := by
      apply lt_of_not_ge
      intro h
      exact (not_lt_of_ge (Finset.min'_le good b (Finset.mem_filter.mpr ⟨hbmem.1, h⟩))) hbmem.2
    have hb_tail : strictTail M θ₀ S b = weakTail M θ₀ S c := by
      unfold strictTail weakTail
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : 0 < M.weight θ₀ x
      · have hcmp : b < S x ↔ c ≤ S x := by
          constructor
          · intro hbr
            apply le_of_not_gt
            intro hrc
            exact (not_lt_of_ge (Finset.le_max' below _ (Finset.mem_filter.mpr
              ⟨hr x hx, hrc⟩))) hbr
          · exact lt_of_lt_of_le hbmem.2
        change (if b < S x then _ else _) = (if c ≤ S x then _ else _)
        simp only [hcmp]
      · simp [hz x hx]
    rw [← hb_tail]
    exact hbgt.le
  · have hall : ∀ x, 0 < M.weight θ₀ x → c ≤ S x := by
      intro x hx
      apply le_of_not_gt
      intro h
      exact hb ⟨S x, Finset.mem_filter.mpr ⟨hr x hx, h⟩⟩
    have hfull : weakTail M θ₀ S c = 1 := by
      unfold weakTail
      rw [← M.total θ₀]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : 0 < M.weight θ₀ x
      · exact ite_eq_left (hall x hx)
      · simp [hz x hx]
    rwa [hfull]

private theorem upperTailTest_expectation (M : FiniteModel Θ Ω) (θ₀ : Θ)
    (S : Ω → ℝ) (c γ : ℝ) :
    M.expectation θ₀ (upperTailTest S c γ) =
      strictTail M θ₀ S c + γ * (weakTail M θ₀ S c - strictTail M θ₀ S c) := by
  unfold FiniteModel.expectation strictTail weakTail
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases lt_trichotomy c (S x) with h | h | h
  · simp [upperTailTest, h, h.le]
  · simp [upperTailTest, h]
    ring
  · simp [upperTailTest, h, not_lt_of_ge h.le, not_le_of_gt h]

/-- 任意实值统计量都可在正原假设权重的样本点选取临界值，
并以适当的边界随机化概率精确达到给定水平。 -/
theorem exists_upperTailTest (M : FiniteModel Θ Ω) (θ₀ : Θ) (S : Ω → ℝ) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ c γ : ℝ, (∃ x, 0 < M.weight θ₀ x ∧ S x = c) ∧
      γ ∈ Set.Icc (0 : ℝ) 1 ∧ M.expectation θ₀ (upperTailTest S c γ) = α := by
  obtain ⟨c, hc, hl, hu⟩ := exists_tail_bracket M θ₀ S hα.1 hα.2
  let a := strictTail M θ₀ S c
  let b := weakTail M θ₀ S c
  change a ≤ α at hl
  change α ≤ b at hu
  obtain ⟨γ, hg, he⟩ : ∃ γ : ℝ, γ ∈ Set.Icc (0 : ℝ) 1 ∧ a + γ * (b - a) = α := by
    rcases (hl.trans hu).lt_or_eq with h | h
    · have hd : 0 < b - a := sub_pos.mpr h
      refine ⟨(α - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hl) hd.le, ?_⟩, ?_⟩
      · exact (div_le_iff₀ hd).mpr (by linarith)
      · rw [div_mul_cancel₀ _ hd.ne']
        linarith
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      linarith
  exact ⟨c, γ, hc, hg, (upperTailTest_expectation M θ₀ S c γ).trans he⟩

private theorem thresholdTest_expectation_eq_upperTailTest (M : FiniteModel Θ Ω) (θ₀ θ₁ : Θ)
    (c γ : ℝ) :
    M.expectation θ₀ (thresholdTest M θ₀ θ₁ c γ) =
      M.expectation θ₀ (upperTailTest (fun x => M.weight θ₁ x / M.weight θ₀ x) c γ) := by
  unfold FiniteModel.expectation
  apply Finset.sum_congr rfl
  intro x _
  by_cases hp : 0 < M.weight θ₀ x
  · simp only [thresholdTest, upperTailTest, lt_div_iff₀ hp, div_lt_iff₀ hp]
  · have hz : M.weight θ₀ x = 0 := le_antisymm (le_of_not_gt hp) (M.nonneg θ₀ x)
    simp only [hz, zero_mul]

/-- 有限模型在任意给定水平上都有恰好达到该水平的最强阈值检验。
临界值有限且非负；原假设权重为零而备择权重为正的样本点必被拒绝。 -/
theorem exists_mostPowerful_threshold (M : FiniteModel Θ Ω) (θ₀ θ₁ : Θ) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ c γ : ℝ, 0 ≤ c ∧ γ ∈ Set.Icc (0 : ℝ) 1 ∧
      M.expectation θ₀ (thresholdTest M θ₀ θ₁ c γ) = α ∧
      IsMostPowerful M θ₀ θ₁ α (thresholdTest M θ₀ θ₁ c γ) ∧
      (∀ x, M.weight θ₀ x = 0 → 0 < M.weight θ₁ x → thresholdTest M θ₀ θ₁ c γ x = 1) := by
  obtain ⟨c, γ, ⟨x, _, hx⟩, hg, hlevel⟩ :=
    exists_upperTailTest M θ₀ (fun x => M.weight θ₁ x / M.weight θ₀ x) hα
  have hc : 0 ≤ c := hx ▸ div_nonneg (M.nonneg θ₁ x) (M.nonneg θ₀ x)
  have hsize : M.expectation θ₀ (thresholdTest M θ₀ θ₁ c γ) = α :=
    (thresholdTest_expectation_eq_upperTailTest M θ₀ θ₁ c γ).trans hlevel
  have hvalid : Valid (thresholdTest M θ₀ θ₁ c γ) := by
    intro x
    unfold thresholdTest
    split
    · exact ⟨zero_le_one, le_rfl⟩
    · split
      · exact ⟨le_rfl, zero_le_one⟩
      · exact hg
  have hhi : ∀ x, c * M.weight θ₀ x < M.weight θ₁ x → thresholdTest M θ₀ θ₁ c γ x = 1 :=
    fun x hx => ite_eq_left hx
  refine ⟨c, γ, hc, hg, hsize, ⟨⟨hvalid, hsize.le⟩, ?_⟩, ?_⟩
  · intro ψ hψ
    apply mostPowerful hc hvalid hψ.1 hhi
    · intro x hx
      simp [thresholdTest, hx, not_lt_of_ge hx.le]
    · exact hψ.2.trans hsize.ge
  · intro x hzero hpos
    exact hhi x (by simpa [hzero] using hpos)

end Probability.RealValued.Testing
