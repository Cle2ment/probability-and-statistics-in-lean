module

public import Probability.Testing.KarlinRubin
public import Probability.Testing.Binomial

@[expose] public section

namespace Probability.RealValued.Bernoulli

open Testing

theorem mean_one (p : ℝ) (φ : Outcome 1 → ℝ) :
    mean p φ = p * φ (fun _ => true) + (1 - p) * φ (fun _ => false) := by
  unfold mean
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  simp [mass_eq_product, Equiv.funUnique_symm_apply]
  rfl

/-- 只抛一次公平硬币。在任何非平凡水平下，偏向正面和偏向反面的最强规则
彼此冲突，即使允许随机化，双侧问题仍没有一致最强检验。 -/
theorem no_two_sided_ump {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ φ, IsUMP (experiment 1) {⟨1 / 2, by constructor <;> norm_num⟩}
      {p | (p : ℝ) ≠ 1 / 2} α φ := by
  rintro ⟨φ, _, hs, hm⟩
  let b := min (2 * α) 1
  have hb : b ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min (by linarith [ha.1]) zero_le_one, min_le_right _ _⟩
  have hba : α < b := lt_min (by linarith [ha.1]) ha.2
  have hb2 : b ≤ 2 * α := min_le_left _ _
  let ψ (t : Bool) (x : Outcome 1) := if x 0 = t then b else 0
  have hv (t : Bool) : Valid (ψ t) := by
    intro x
    unfold ψ
    split <;> simp [hb]
  have hψ (t : Bool) : mean (1 / 2) (ψ t) ≤ α := by
    rw [mean_one]
    cases t <;> simp [ψ] <;> linarith
  have hh (t : Bool) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hne : p ≠ 1 / 2) :
      mean p (ψ t) ≤ mean p φ := by
    apply hm (ψ t) (hv t) _ ⟨p, hp⟩ hne
    rintro _ rfl
    exact hψ t
  have hx := hh true 1 (by simp) (by norm_num)
  have hy := hh false 0 (by simp) (by norm_num)
  have hz : mean (1 / 2) φ ≤ α := hs _ (Set.mem_singleton _)
  simp only [mean_one] at hx hy hz
  simp [ψ] at hx hy
  linarith

end Probability.RealValued.Bernoulli
