import Probability.Testing.Nonexistence
import Probability.Testing.Randomization

open Probability.RealValued Probability.RealValued.Testing Probability.RealValued.Bernoulli

#print axioms Probability.RealValued.Bernoulli.mean_one
#print axioms Probability.RealValued.Bernoulli.no_two_sided_ump
#print axioms Probability.RealValued.Bernoulli.fair_size
#print axioms Probability.RealValued.Bernoulli.fair_no_exact_five_percent

example (φ : Outcome 5 → ℝ) (h : mean (1 / 2) φ = 1 / 20) : ¬ Nonrandomized φ :=
  fun hd => fair_no_exact_five_percent hd h

example : ¬ ∃ φ, IsUMP (experiment 1) {⟨1 / 2, by constructor <;> norm_num⟩}
    {p | (p : ℝ) ≠ 1 / 2} (1 / 20) φ :=
  no_two_sided_ump (by constructor <;> norm_num)
