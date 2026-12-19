module

public import Probability.Testing.Order
public import Probability.Testing.NeymanPearson

@[expose] public section

namespace Probability.RealValued.Testing

variable {Ω Θ : Type*} [Fintype Ω]

/-- 原假设中每个参数都要满足水平约束；同一个检验在每个备择参数处都最强。 -/
def IsUMP (M : FiniteModel Θ Ω) (H₀ H₁ : Set Θ) (α : ℝ) (φ : Ω → ℝ) : Prop :=
  Valid φ ∧ (∀ p ∈ H₀, M.expectation p φ ≤ α) ∧
    ∀ ψ, Valid ψ → (∀ p ∈ H₀, M.expectation p ψ ≤ α) →
      ∀ q ∈ H₁, M.expectation q ψ ≤ M.expectation q φ

/-- 超过临界值时拒绝，恰好相等时以 γ 的概率拒绝。 -/
noncomputable def upperRule (k : ℕ) (γ : ℝ) (t : ℕ) : ℝ :=
  if k < t then 1 else if t = k then γ else 0

variable {γ α : ℝ}

theorem upperRule_valid (k : ℕ) (hg : γ ∈ Set.Icc (0 : ℝ) 1) :
    Valid (upperRule k γ) := by
  intro t
  unfold upperRule
  split_ifs <;> simp [hg]

theorem upperRule_mono (k : ℕ) (hg : γ ∈ Set.Icc (0 : ℝ) 1) :
    Monotone (upperRule k γ) := by
  intro i j hij
  unfold upperRule
  split_ifs <;> first | omega | exact hg.1 | exact hg.2 | exact zero_le_one | exact le_rfl

variable [Preorder Θ] {M : FiniteModel Θ Ω} {S : Ω → ℕ} {p : Θ}

/-- Karlin–Rubin：临界样本只需在原假设的边界处有正质量。
备择分布即使把质量放在边界分布的支撑集以外，检验仍然最强。 -/
theorem karlinRubin (hm : MonotoneRatio M S) (z : Ω) (hz : 0 < M.weight p z)
    (hg : γ ∈ Set.Icc (0 : ℝ) 1)
    (he : M.expectation p (fun x => upperRule (S z) γ (S x)) = α) :
    IsUMP M (Set.Iic p) (Set.Ioi p) α (fun x => upperRule (S z) γ (S x)) := by
  have hv : Valid (fun x => upperRule (S z) γ (S x)) :=
    fun x => upperRule_valid _ hg _
  refine ⟨hv, fun r hr => (hm.expectation_mono hr _ (upperRule_mono _ hg)).trans he.le, ?_⟩
  intro ψ hψ hsize q hq
  have hpq : p ≤ q := (show p < q from hq).le
  let c := M.weight q z / M.weight p z
  have hc : 0 ≤ c := div_nonneg (M.nonneg q z) hz.le
  refine mostPowerful hc hv hψ ?_ ?_ ((hsize p le_rfl).trans he.ge)
  · intro x hx
    have h : S z < S x := by
      by_contra! hle
      have hcross := hm hpq hle
      apply (not_le.mpr hx)
      unfold c
      rw [div_mul_eq_mul_div, le_div_iff₀ hz]
      simpa only [mul_comm] using hcross
    simp [upperRule, h]
  · intro x hx
    have h : S x < S z := by
      by_contra! hle
      have hcross := hm hpq hle
      apply (not_le.mpr hx)
      unfold c
      rw [div_mul_eq_mul_div, div_le_iff₀ hz]
      simpa only [mul_comm] using hcross
    simp [upperRule, h.not_gt, h.ne]

end Probability.RealValued.Testing
