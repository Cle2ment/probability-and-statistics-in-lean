import Probability

open Probability

#print axioms Distribution.mean_add
#print axioms Distribution.mean_const
#print axioms Distribution.mean_scale
#print axioms Distribution.mean_sub
#print axioms Distribution.mean_centered
#print axioms Distribution.covariance_add_right
#print axioms Distribution.variance_scale
#print axioms Distribution.variance_add
#print axioms Distribution.variance_add_of_uncorrelated
#print axioms Distribution.chebyshev
#print axioms Distribution.chebyshev_sharp
#print axioms Distribution.Independent.covariance_eq_zero
#print axioms Distribution.exists_uncorrelated_not_independent
#print axioms Distribution.exists_pairwise_independent_not_mutually_independent

-- 公平硬币：X 取 0、1 各一半。令 Y = X，检验省略协方差项的后果。
private def coin : Distribution Bool where
  rows := [⟨false, 1/2, by decide +kernel⟩, ⟨true, 1/2, by decide +kernel⟩]
  normalized := by decide +kernel

private def X (b : Bool) : Rat := if b then 1 else 0

#eval s!"D(X+X) = {coin.variance (fun b => X b + X b)}，D(X)+D(X) = {coin.variance X + coin.variance X}"

example : coin.variance X = 1/4 := by decide +kernel

example : coin.variance (fun b => X b + X b) = 1 := by decide +kernel

example : coin.variance (fun b => X b + X b) ≠ coin.variance X + coin.variance X := by
  decide +kernel

-- ε = 1/2 时两种结果都恰好在边界上，因此切比雪夫界取等号。
example :
    (1/2 : Rat) ^ 2 * coin.prob (fun b =>
      coin.centered X b ≤ -(1/2) ∨ 1/2 ≤ coin.centered X b) = coin.variance X := by
  decide +kernel

#print axioms Distribution.mean_sampleSum
#print axioms Distribution.variance_sampleSum
#print axioms Distribution.mean_sampleMean
#print axioms Distribution.variance_sampleMean

-- 同一枚硬币的结果重复记录两次，均值的方差不会减半。
example : coin.variance (sampleMean [X, X]) = 1 / 4 := by decide +kernel

#print axioms squaredDeviations_sampleMean
#print axioms Distribution.mean_squaredDeviations
#print axioms Distribution.mean_sampleVariance

-- 最小可校正样本量 n = 2。两次抛掷只有在结果不同时才产生非零离差。
private def pair : Distribution (Bool × Bool) where
  rows := [⟨(false, false), 1/4, by decide +kernel⟩, ⟨(false, true), 1/4, by decide +kernel⟩,
    ⟨(true, false), 1/4, by decide +kernel⟩, ⟨(true, true), 1/4, by decide +kernel⟩]
  normalized := by decide +kernel

private def flips : List (Bool × Bool → Rat) := [fun ω => X ω.1, fun ω => X ω.2]

example : pair.mean (fun ω => squaredDeviations flips (sampleMean flips) ω / 2) = 1/8 := by
  decide +kernel

example : pair.mean (sampleVariance flips) = 1/4 := by decide +kernel
