import Probability.Finite.Basic

/-!
有限离散分布上的随机变量与事件独立性。
-/

namespace Probability.Distribution

variable {Ω : Type}

/-- 两个随机变量独立，指任意有理值变换的乘积期望都可分解。 -/
def Independent (p : Distribution Ω) (X Y : Ω → Rat) : Prop :=
  ∀ f g : Rat → Rat,
    p.mean (fun ω => f (X ω) * g (Y ω)) =
      p.mean (fun ω => f (X ω)) * p.mean (fun ω => g (Y ω))

/-- 对两变量取中心化变换，独立性立即给出协方差为零。 -/
theorem Independent.covariance_eq_zero {p : Distribution Ω} {X Y : Ω → Rat}
    (h : p.Independent X Y) : p.covariance X Y = 0 := by
  calc
    p.covariance X Y = p.mean (p.centered X) * p.mean (p.centered Y) :=
      h (fun x => x - p.mean X) (fun y => y - p.mean Y)
    _ = 0 := by rw [p.mean_centered, Rat.zero_mul]

/-- 两个事件独立，指交集概率等于各自概率的乘积。 -/
def IndependentEvents (p : Distribution Ω) (A B : Ω → Prop)
    [DecidablePred A] [DecidablePred B] : Prop :=
  p.prob (fun ω => A ω ∧ B ω) = p.prob A * p.prob B

/-- 三事件两两独立，指任意一对都独立。 -/
def PairwiseIndependentEvents (p : Distribution Ω) (A B C : Ω → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C] : Prop :=
  p.IndependentEvents A B ∧ p.IndependentEvents A C ∧ p.IndependentEvents B C

/-- 三事件共同独立，还要求三重交集的概率等于三个边缘概率的乘积。 -/
def MutuallyIndependentEvents (p : Distribution Ω) (A B C : Ω → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C] : Prop :=
  p.PairwiseIndependentEvents A B C ∧
    p.prob (fun ω => A ω ∧ B ω ∧ C ω) = p.prob A * p.prob B * p.prob C

private def uniformThree : Distribution (Fin 3) where
  rows := [⟨0, 1 / 3, by decide +kernel⟩,
    ⟨1, 1 / 3, by decide +kernel⟩,
    ⟨2, 1 / 3, by decide +kernel⟩]
  normalized := by decide +kernel

private def signedValue (ω : Fin 3) : Rat :=
  if ω = 0 then -1 else if ω = 1 then 0 else 1

private def squareValue (ω : Fin 3) : Rat :=
  signedValue ω ^ 2

private def zeroIndicator (r : Rat) : Rat :=
  if r = 0 then 1 else 0

/-- 零协方差不推出独立。均匀取 −1、0、1 的变量与其平方同为零的概率
是 1/3，而各自为零的概率之积是 1/9。 -/
theorem exists_uncorrelated_not_independent :
    ∃ (p : Distribution (Fin 3)) (X Y : Fin 3 → Rat),
      p.covariance X Y = 0 ∧ ¬p.Independent X Y := by
  refine ⟨uniformThree, signedValue, squareValue, ?_, ?_⟩
  · decide +kernel
  · intro h
    have hjoint :
        uniformThree.mean (fun ω => zeroIndicator (signedValue ω) *
          zeroIndicator (squareValue ω)) = 1 / 3 := by decide +kernel
    have hproduct :
        uniformThree.mean (fun ω => zeroIndicator (signedValue ω)) *
          uniformThree.mean (fun ω => zeroIndicator (squareValue ω)) = 1 / 9 := by
      decide +kernel
    have hfactor := h zeroIndicator zeroIndicator
    rw [hjoint, hproduct] at hfactor
    exact (by decide +kernel : (1 / 3 : Rat) ≠ 1 / 9) hfactor

private def fairCoins : Distribution (Bool × Bool) where
  rows := [⟨(false, false), 1 / 4, by decide +kernel⟩,
    ⟨(false, true), 1 / 4, by decide +kernel⟩,
    ⟨(true, false), 1 / 4, by decide +kernel⟩,
    ⟨(true, true), 1 / 4, by decide +kernel⟩]
  normalized := by decide +kernel

private def firstHeads (ω : Bool × Bool) : Prop := ω.1 = true
private def secondHeads (ω : Bool × Bool) : Prop := ω.2 = true
private def differentFaces (ω : Bool × Bool) : Prop := ω.1 ≠ ω.2

private instance : DecidablePred firstHeads := fun ω => inferInstanceAs (Decidable (ω.1 = true))
private instance : DecidablePred secondHeads := fun ω => inferInstanceAs (Decidable (ω.2 = true))
private instance : DecidablePred differentFaces := fun ω => inferInstanceAs (Decidable (ω.1 ≠ ω.2))

/-- 两枚公平硬币的两个正面事件和异或事件两两独立，但不共同独立：
三个事件不可能同时发生，而各自概率之积是 1/8。 -/
theorem exists_pairwise_independent_not_mutually_independent :
    ∃ (p : Distribution (Bool × Bool)) (A B C : Bool × Bool → Prop)
      (dA : DecidablePred A) (dB : DecidablePred B) (dC : DecidablePred C),
        @PairwiseIndependentEvents _ p A B C dA dB dC ∧
          ¬@MutuallyIndependentEvents _ p A B C dA dB dC := by
  refine ⟨fairCoins, firstHeads, secondHeads, differentFaces,
    inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · unfold PairwiseIndependentEvents IndependentEvents
    decide +kernel
  · intro h
    have hjoint :
        fairCoins.prob (fun ω => firstHeads ω ∧ secondHeads ω ∧ differentFaces ω) = 0 := by
      decide +kernel
    have hproduct :
        fairCoins.prob firstHeads * fairCoins.prob secondHeads * fairCoins.prob differentFaces =
          1 / 8 := by decide +kernel
    have hfactor := h.2
    rw [hjoint, hproduct] at hfactor
    exact (by decide +kernel : (0 : Rat) ≠ 1 / 8) hfactor

end Probability.Distribution
