module

public import Probability.Testing.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace Probability.RealValued.Testing

variable {Ω Θ : Type*} [Fintype Ω]

private def contrastGap (M : FiniteModel Θ Ω) (θ₀ θ₁ : Θ) (φ ψ : Ω → ℝ)
    (c : ℝ) (x : Ω) : ℝ :=
  (M.weight θ₁ x - c * M.weight θ₀ x) * (φ x - ψ x)

private theorem contrastGap_nonneg {M : FiniteModel Θ Ω} {θ₀ θ₁ : Θ}
    {φ ψ : Ω → ℝ} {c : ℝ} (hψ : Valid ψ)
    (hhi : ∀ x, c * M.weight θ₀ x < M.weight θ₁ x → φ x = 1)
    (hlo : ∀ x, M.weight θ₁ x < c * M.weight θ₀ x → φ x = 0) (x : Ω) :
    0 ≤ contrastGap M θ₀ θ₁ φ ψ c x := by
  unfold contrastGap
  rcases lt_trichotomy (c * M.weight θ₀ x) (M.weight θ₁ x) with h | h | h
  · rw [hhi x h]
    exact mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr (hψ x).2)
  · rw [h, sub_self, zero_mul]
  · rw [hlo x h]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le) (sub_nonpos.mpr (hψ x).1)

private theorem sum_contrastGap (M : FiniteModel Θ Ω) (θ₀ θ₁ : Θ)
    (φ ψ : Ω → ℝ) (c : ℝ) :
    ∑ x, contrastGap M θ₀ θ₁ φ ψ c x =
      (M.expectation θ₁ φ - M.expectation θ₁ ψ) -
        c * (M.expectation θ₀ φ - M.expectation θ₀ ψ) := by
  unfold FiniteModel.expectation
  simp only [← Finset.sum_sub_distrib]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  unfold contrastGap
  ring

/-- Neyman–Pearson 不等式：似然对比的符号决定拒绝或接受，平局处可随机化。 -/
theorem mostPowerful {M : FiniteModel Θ Ω} {θ₀ θ₁ : Θ} {φ ψ : Ω → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hφ : Valid φ) (hψ : Valid ψ)
    (hhi : ∀ x, c * M.weight θ₀ x < M.weight θ₁ x → φ x = 1)
    (hlo : ∀ x, M.weight θ₁ x < c * M.weight θ₀ x → φ x = 0)
    (hsize : M.expectation θ₀ ψ ≤ M.expectation θ₀ φ) :
    M.expectation θ₁ ψ ≤ M.expectation θ₁ φ := by
  have hv : Valid φ ∧ Valid ψ := ⟨hφ, hψ⟩
  have h := Finset.sum_nonneg (s := Finset.univ) fun x _ => contrastGap_nonneg hv.2 hhi hlo x
  rw [sum_contrastGap] at h
  have hcost := mul_nonneg hc (sub_nonneg.mpr hsize)
  linarith

/-- 同功效的检验在所有严格似然对比点上必须一致；正临界值还迫使第一类错误概率相等。 -/
theorem mostPowerful_eq_conditions {M : FiniteModel Θ Ω} {θ₀ θ₁ : Θ}
    {φ ψ : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (hψ : Valid ψ)
    (hhi : ∀ x, c * M.weight θ₀ x < M.weight θ₁ x → φ x = 1)
    (hlo : ∀ x, M.weight θ₁ x < c * M.weight θ₀ x → φ x = 0)
    (hsize : M.expectation θ₀ ψ ≤ M.expectation θ₀ φ)
    (hpower : M.expectation θ₁ ψ = M.expectation θ₁ φ) :
    (∀ x, M.weight θ₁ x ≠ c * M.weight θ₀ x → ψ x = φ x) ∧
      (0 < c → M.expectation θ₀ ψ = M.expectation θ₀ φ) := by
  have hpoint : ∀ x ∈ Finset.univ, 0 ≤ contrastGap M θ₀ θ₁ φ ψ c x :=
    fun x _ => contrastGap_nonneg hψ hhi hlo x
  have hsum := Finset.sum_nonneg hpoint
  have hcost := mul_nonneg hc (sub_nonneg.mpr hsize)
  have hz : ∑ x, contrastGap M θ₀ θ₁ φ ψ c x = 0 := by
    rw [sum_contrastGap, hpower, sub_self]
    rw [sum_contrastGap, hpower, sub_self] at hsum
    linarith
  constructor
  · intro x hne
    have hx := (Finset.sum_eq_zero_iff_of_nonneg hpoint).mp hz x (Finset.mem_univ x)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr hne)) |>.symm
  · intro hpos
    rw [sum_contrastGap, hpower, sub_self, zero_sub, neg_eq_zero] at hz
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hpos.ne')).symm

/-- 若没有平局，与该检验同样强且第一类错误不更大的检验只能是它本身。 -/
theorem mostPowerful_unique_of_no_ties {M : FiniteModel Θ Ω} {θ₀ θ₁ : Θ}
    {φ ψ : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (hψ : Valid ψ)
    (hhi : ∀ x, c * M.weight θ₀ x < M.weight θ₁ x → φ x = 1)
    (hlo : ∀ x, M.weight θ₁ x < c * M.weight θ₀ x → φ x = 0)
    (hsize : M.expectation θ₀ ψ ≤ M.expectation θ₀ φ)
    (hpower : M.expectation θ₁ ψ = M.expectation θ₁ φ)
    (hne : ∀ x, M.weight θ₁ x ≠ c * M.weight θ₀ x) : ψ = φ :=
  funext fun x => (mostPowerful_eq_conditions hc hψ hhi hlo hsize hpower).1 x (hne x)

end Probability.RealValued.Testing
