module

public import Std

@[expose] public section

/-!
有限离散概率空间。用有理数精确计算，不对样本点数作上界假设。
同一结果可出现多次，此时它的概率是各行权重之和。
-/

namespace Probability

variable {Ω : Type}

/-- 一行记录一个结果和它的非负权重。 -/
structure Atom (Ω : Type) where
  outcome : Ω
  weight : Rat
  nonneg : 0 ≤ weight

/-- 对未归一化的行求加权和，使期望可以在导入后继续归约计算。 -/
def weightedSum (rows : List (Atom Ω)) (X : Ω → Rat) : Rat :=
  (rows.map fun r => r.weight * X r.outcome).sum

structure Distribution (Ω : Type) where
  rows : List (Atom Ω)
  normalized : (rows.map Atom.weight).sum = 1

namespace Distribution

variable (p : Distribution Ω) (X Y : Ω → Rat)

def mean : Rat := weightedSum p.rows X

def centered (ω : Ω) : Rat := X ω - p.mean X

def variance : Rat := p.mean fun ω => (p.centered X ω) ^ 2

def covariance : Rat := p.mean fun ω => p.centered X ω * p.centered Y ω

theorem mean_add : p.mean (fun ω => X ω + Y ω) = p.mean X + p.mean Y := by
  unfold mean weightedSum
  induction p.rows with
  | nil => simp [Rat.add_zero]
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons]
    grind

theorem mean_const (c : Rat) : p.mean (fun _ => c) = c := by
  have scale (rows : List (Atom Ω)) :
      weightedSum rows (fun _ => c) = (rows.map Atom.weight).sum * c := by
    unfold weightedSum
    induction rows with
    | nil => simp [Rat.zero_mul]
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons, ih, Rat.add_mul]
  unfold mean
  rw [scale, p.normalized, Rat.one_mul]

theorem mean_scale (c : Rat) :
    p.mean (fun ω => c * X ω) = c * p.mean X := by
  unfold mean weightedSum
  induction p.rows with
  | nil => simp [Rat.mul_zero]
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

theorem mean_sub :
    p.mean (fun ω => X ω - Y ω) = p.mean X - p.mean Y := by
  have eq : (fun ω => X ω - Y ω) = (fun ω => X ω + (-1) * Y ω) := by
    funext ω
    grind
  rw [eq, p.mean_add, p.mean_scale]
  grind

theorem mean_centered : p.mean (p.centered X) = 0 := by
  unfold centered
  rw [p.mean_sub, p.mean_const, Rat.sub_self]

theorem covariance_add_right (Z : Ω → Rat) :
    p.covariance X (fun ω => Y ω + Z ω) = p.covariance X Y + p.covariance X Z := by
  unfold covariance centered
  rw [← p.mean_add, p.mean_add Y Z]
  congr 1
  funext ω
  grind

theorem variance_scale (c : Rat) :
    p.variance (fun ω => c * X ω) = c ^ 2 * p.variance X := by
  unfold variance centered
  rw [← p.mean_scale, p.mean_scale X c]
  congr 1
  funext ω
  grind

/-- 和的方差公式。只有协方差为零时，两个方差才可以直接相加。 -/
theorem variance_add :
    p.variance (fun ω => X ω + Y ω) =
      p.variance X + p.variance Y + 2 * p.covariance X Y := by
  unfold variance covariance centered
  rw [p.mean_add X Y]
  -- 固定两个均值，再对样本点求和；子列表本身不必是概率分布。
  generalize p.mean X = μ, p.mean Y = ν
  unfold mean weightedSum
  induction p.rows with
  | nil => simp [Rat.add_zero]
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons]
    grind

theorem variance_add_of_uncorrelated (h : p.covariance X Y = 0) :
    p.variance (fun ω => X ω + Y ω) = p.variance X + p.variance Y := by
  rw [p.variance_add, h]
  simp [Rat.add_zero]

/-- 事件的概率是其指示函数的期望。 -/
def prob (A : Ω → Prop) [DecidablePred A] : Rat :=
  p.mean fun ω => if A ω then 1 else 0

-- 偏差落在尾部时，用平方差分解；不在尾部时，只需平方非负。
private theorem tail_bound (ε z : Rat) (hε : 0 < ε) :
    ε ^ 2 * (if z ≤ -ε ∨ ε ≤ z then (1 : Rat) else 0) ≤ z ^ 2 := by
  split
  · rename_i hz
    rcases hz with left | right
    · have := Rat.mul_nonneg (a := -z - ε) (b := -z + ε) (by grind) (by grind)
      grind
    · have := Rat.mul_nonneg (a := z - ε) (b := z + ε) (by grind) (by grind)
      grind
  · rcases Rat.nonneg_total z with h | h <;> have := Rat.mul_nonneg h h <;> grind

/-- 切比雪夫不等式的无分母形式。用双侧事件写出 |X - E X| ≥ ε。 -/
theorem chebyshev (ε : Rat) (hε : 0 < ε) :
    ε ^ 2 * p.prob (fun ω => p.centered X ω ≤ -ε ∨ ε ≤ p.centered X ω) ≤
      p.variance X := by
  unfold prob variance centered
  generalize p.mean X = μ
  unfold mean weightedSum
  induction p.rows with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := Rat.mul_le_mul_of_nonneg_left (tail_bound ε (X r.outcome - μ) hε) r.nonneg
    grind

end Distribution
end Probability
