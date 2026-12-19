import Probability.Finite.Basic

/-!
同一概率空间上的有限个观测。列表长度就是样本量，按位置而非按取值区分观测。
以下方差结论只需两两不相关，无须假设相互独立。
-/

namespace Probability

variable {Ω : Type}

/-- 逐点求和。 -/
def sampleSum : List (Ω → Rat) → Ω → Rat
  | [] => fun _ => 0
  | X :: xs => fun ω => X ω + sampleSum xs ω

/-- 算术平均。涉及分母的定理显式要求样本非空。 -/
def sampleMean (xs : List (Ω → Rat)) (ω : Ω) : Rat :=
  (xs.length : Rat)⁻¹ * sampleSum xs ω

namespace Distribution

variable (p : Distribution Ω) {xs : List (Ω → Rat)} {μ v : Rat}

theorem mean_sampleSum (hμ : ∀ X ∈ xs, p.mean X = μ) :
    p.mean (sampleSum xs) = xs.length * μ := by
  induction xs with
  | nil => simp [sampleSum, mean_const, Rat.zero_mul]
  | cons X xs ih =>
    simp only [List.forall_mem_cons] at hμ
    rw [sampleSum, p.mean_add, hμ.1, ih hμ.2, List.length_cons, Rat.natCast_add]
    grind

private theorem covariance_sum_zero (X : Ω → Rat)
    (h : ∀ Y ∈ xs, p.covariance X Y = 0) :
    p.covariance X (sampleSum xs) = 0 := by
  induction xs with
  | nil =>
    simp [sampleSum, covariance, centered, mean_const, Rat.sub_self, Rat.mul_zero]
  | cons Y ys ih =>
    simp only [List.forall_mem_cons] at h
    rw [sampleSum, p.covariance_add_right, h.1, ih h.2, Rat.add_zero]

theorem variance_sampleSum (hv : ∀ X ∈ xs, p.variance X = v)
    (hcov : xs.Pairwise (fun X Y => p.covariance X Y = 0)) :
    p.variance (sampleSum xs) = xs.length * v := by
  induction xs with
  | nil => simp [sampleSum, variance, centered, mean_const, Rat.zero_mul, Rat.sub_self] <;> decide
  | cons X xs ih =>
    simp only [List.forall_mem_cons] at hv
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp hcov
    rw [sampleSum, p.variance_add_of_uncorrelated _ _ (p.covariance_sum_zero X head),
      hv.1, ih hv.2 tail, List.length_cons, Rat.natCast_add]
    grind

theorem mean_sampleMean (hn : 0 < xs.length) (hμ : ∀ X ∈ xs, p.mean X = μ) :
    p.mean (sampleMean xs) = μ := by
  unfold sampleMean
  rw [p.mean_scale, p.mean_sampleSum hμ, ← Rat.mul_assoc,
    Rat.inv_mul_cancel _ (by simpa [Rat.natCast_eq_zero_iff] using Nat.ne_of_gt hn), Rat.one_mul]

theorem variance_sampleMean (hn : 0 < xs.length) (hv : ∀ X ∈ xs, p.variance X = v)
    (hcov : xs.Pairwise (fun X Y => p.covariance X Y = 0)) :
    p.variance (sampleMean xs) = v / xs.length := by
  unfold sampleMean
  rw [p.variance_scale, p.variance_sampleSum hv hcov, Rat.div_def]
  have hn' : (xs.length : Rat) ≠ 0 := by simpa [Rat.natCast_eq_zero_iff] using Nat.ne_of_gt hn
  have := Rat.inv_mul_cancel _ hn'
  grind

end Distribution
end Probability
