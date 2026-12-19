# 概率论与数理统计 · Lean 证明

用 Lean 4 从样本均值的误差界和极限定理出发，推导[未知方差下的置信区间](#总体方差未知时的统计推断)、[双侧均值检验](#双侧均值检验)和[伯努利参数估计](#伯努利参数估计)，并证明[成功频率的最优性](#成功频率的最优性)。

- **有限离散模型**：用有理数表示权重与随机变量，可精确计算反例和取等情形。
- **一般概率空间**：用 Mathlib 的测度、积分和实值随机变量证明[弱大数定律](#弱大数定律)和[中心极限定理](#中心极限定理)。

## 运行

在 Windows 上可用 `scoop install main/elan` 安装工具链管理器，再打开新终端。
首次构建时，在仓库根目录下载所需模块及其依赖的预编译缓存：

```powershell
$env:MATHLIB_CACHE_DIR = Join-Path $PWD ".lake/mathlib-cache"
lake exe cache get Mathlib.Probability.Moments.Variance Mathlib.Probability.StrongLaw Mathlib.MeasureTheory.Function.ConvergenceInMeasure Mathlib.Analysis.SpecificLimits.Basic Mathlib.Probability.CentralLimitTheorem Mathlib.Analysis.SpecialFunctions.Log.Deriv
```

日常验证：

```powershell
lake build
lake env lean tests/Check.lean
```

第一条命令构建证明库，第二条检查用例并列出定理依赖的公理。
`lean-toolchain` 和 `lake-manifest.json` 固定工具链和依赖版本。
若只需清理本项目的构建产物，使用 `lake clean probability-and-statistics`，避免清除依赖的预编译文件。

## 从一个容易写错的等式开始

两个随机变量相加时，和的方差还取决于它们的协方差：

```text
D(X + Y) = D(X) + D(Y) + 2 Cov(X,Y).
```

[Basic.lean](src/Probability/Basic.lean) 用带权结果列表表示分布，权重非负且总和为 1。
相同结果可以出现多次，按各自权重累加。

1. `mean_add` 用列表归纳证明期望的可加性。
2. `variance_add` 先把和的均值拆开，再逐项展开中心化后的平方。
3. `variance_add_of_uncorrelated` 只在协方差为零时消去交叉项，不需要独立性。

[tests/Check.lean](tests/Check.lean) 取一次公平抛硬币的正面指示变量 X，令 Y = X。
此时 D(X) = 1/4，D(X + X) = 1，而 D(X) + D(X) = 1/2。
其中一个 `example` 证明这两者不等。把它的 `≠` 临时改成 `=`，
重跑第二条命令即可看到 Lean 拒绝错误命题；试完请改回。

## 独立性与反例

[Independence.lean](src/Probability/Independence.lean) 用任意有理值变换的乘积期望分解来定义独立性。
取两个中心化变换就得到“独立蕴含协方差为零”。逆命题和另一种常见推断均有反例：

- X 等概率取 −1、0、1，Y = X²。二者协方差为零，但同时为零的概率为 1/3，而非 1/9。
- 独立抛两枚公平硬币。第一枚正面、第二枚正面、两枚结果不同，这三个事件两两独立，
  却不可能同时发生；若相互独立，三者同时发生的概率应为 1/8。

## 切比雪夫不等式

对任意正有理数 ε，`chebyshev` 证明

```text
ε² · P(|X − E X| ≥ ε) ≤ D(X).
```

令 z = X − E X。若 |z| ≥ ε，则 z² ≥ ε²；否则事件的指示函数为 0。
因此每个结果都满足 ε² · 1{|z| ≥ ε} ≤ z²。`tail_bound` 证明这个逐点不等式，
`chebyshev` 再乘上每个结果的非负权重并求和。

边界用例：同一枚硬币取 ε = 1/2，
两个结果到均值的距离都恰为 1/2，尾部概率为 1，两边都等于 1/4。

[Sharpness.lean](src/Probability/Sharpness.lean) 证明常数 1 最优。
令 −1、0、1 的概率依次为 1/4、1/2、1/4，取 ε = 1。尾概率和方差均为 1/2，
所以用任何有理数 c < 1 将右边改成 c · D(X) 都会使不等式失效。

## 为什么样本方差除以 n − 1？

[Sample.lean](src/Probability/Sample.lean) 把每次观测表示成同一概率空间上的一个随机变量。
设 n ≥ 1，各观测有共同均值 μ、共同方差 v，且两两不相关。则样本均值 X̄ 满足
E(X̄) = μ、D(X̄) = v/n。仅将同一个观测复制 n 次不能保证方差缩小。

[Bessel.lean](src/Probability/Bessel.lean) 先证明逐点恒等式：

```text
Σ(Xᵢ − X̄)² = Σ(Xᵢ − μ)² − n(X̄ − μ)²
```

等式右侧两项的期望分别是 nv 和 v。于是当 n ≥ 2 时，离差平方和除以 n − 1 的期望正好是 v。
两次独立抛公平硬币时，除以 n 得到的估计量期望只有 1/8，校正后是 1/4。

## 蒙特卡洛：样本量够不够？

[MonteCarlo.lean](src/Probability/MonteCarlo.lean) 将切比雪夫不等式用于样本均值：

```text
P(|X̄ − μ| ≥ ε) ≤ v / (nε²)      (ε > 0)
```

若模拟输出两两独立、均值和方差分别为 μ 和 v，给定失败概率预算 δ > 0，
则正整数 n 满足 n ≥ v/(δε²) 就足以把上述概率控制在 δ 以内。
这是充分条件，不保证样本量最小。测试中取两次独立抛掷、ε = δ = 1/2，
样本量刚好达到门槛，实际尾概率也恰好为 1/2。

这项保证针对模拟输出的数学模型，不验证随机数生成器的实现。

## 弱大数定律

在一般概率空间上，令 Aₙ 为 X₀ 到 Xₙ₋₁ 的算术平均。我们要证明对每个固定的 ε > 0，
当 n 趋于无穷时，偏差至少为 ε 的概率趋于零。Lean 中的结论是
`TendstoInMeasure μ (average X) atTop (fun _ => m)`，其中 μ 是概率测度，m 是共同均值。
空前缀的平均 A₀ 约定为零，尾界只对 n ≥ 1 使用。

### 从方差到依概率收敛

[RealMoments.lean](src/Probability/RealMoments.lean) 要求每项平方可积、均值相同、
两两不相关，且各项方差有共同上界 V。把和的方差展开为协方差双重求和后，
非对角项全为零。由此得到：

```text
Var(Aₙ) = (Σ_{i=0}^{n−1} Var(Xᵢ)) / n² ≤ V/n
P(|Aₙ − m| ≥ ε) ≤ V/(nε²)
```

[WeakLaw.lean](src/Probability/WeakLaw.lean) 中的 `weakLaw_of_uncorrelated` 用夹逼定理完成极限证明。
`weakLaw_of_independent` 只在消去协方差时使用两两独立。两条定理都不要求同分布。

### 只有一阶矩时

`weakLaw_of_identDistrib` 要求两两独立且同分布，但只要求第一项可积。
它调用 Mathlib 的 `strong_law_ae_real` 得到几乎处处收敛，再推出依概率收敛。
这条路径不提供上面的有限样本误差界。

## 中心极限定理

弱大数定律说明样本均值 Aₙ 接近总体均值 m。误差缩小后，怎样看清它的分布？

[Fluctuations.lean](src/Probability/Fluctuations.lean) 证明，若各项平方可积、两两不相关且方差均为 v，
则对 n ≥ 1 有 Var(√n · (Aₙ − m)) = v。这个等式解释了为什么乘以 √n，但不能单独推出正态极限。

[CentralLimit.lean](src/Probability/CentralLimit.lean) 进一步要求序列**相互独立且同分布**，
并显式要求第一项平方可积。这里的相互独立比弱大数定律用到的两两独立更强。

- `fluctuation_clt` 将 Mathlib 的和式中心极限定理改写为 √n · (Aₙ − m) 依分布收敛到 N(0, v)。
  若 v = 0，极限是集中在零点的概率测度，不做标准化。
- 若 v > 0，令 Zₙ = √n · (Aₙ − m) / √v。`standardized_charFun` 先验证单项标准化后均值为零、二阶矩为一，
  再利用独立性和 Mathlib 的特征函数幂极限定理，证明对每个实数 t，φ_{Zₙ}(t) → exp(−t²/2)。
- `standardized_clt` 用 Lévy 连续性定理推出 Zₙ 依分布收敛到标准正态。
  `standardized_cdf` 进一步利用标准正态在单点处概率为零，得到对每个实数 x，P(Zₙ ≤ x) → Φ(x)。

[验证用例](tests/Check.lean) 取独立同分布的公平硬币正面指示变量，由 X² = X 算出方差 1/4，
因此 2√n · (Aₙ − 1/2) 的分布函数趋于 Φ。这里证明的是极限，不是说有限次抛掷就服从正态分布。

## 总体方差未知时的统计推断

中心极限定理用总体标准差 σ 标准化误差，但实际抽样时通常不知道 σ。
能否用同一份样本估计它，再为总体均值 m 构造置信区间？

[Consistency.lean](src/Probability/Consistency.lean) 定义经验方差并证明其强一致性：

```text
Sₙ² = (1/n) Σ_{i=0}^{n−1} (Xᵢ − Aₙ)² = (1/n) Σ_{i=0}^{n−1} Xᵢ² − Aₙ²
```

这里分母取 n，区别于上面的贝塞尔校正。两两独立、同分布且平方可积时，
分别对 Xᵢ 和 Xᵢ² 应用强大数定律，得到 Aₙ → m、Sₙ² → σ² 几乎处处成立。无需四阶矩。

[Slutsky.lean](src/Probability/Slutsky.lean) 证明：若分子依分布收敛、分母依概率收敛到非零常数，
商就依分布收敛到相应的商。分子和分母不必独立。

[Inference.lean](src/Probability/Inference.lean) 要求相互独立、同分布、平方可积且 σ² > 0。
令 Sₙ 为经验方差的平方根。由 Sₙ/σ 依概率趋于 1 和 Slutsky 定理，得到学生化均值的正态极限。
对固定临界值 z ≥ 0，还证明了双侧区间的覆盖率极限：

```text
√n · (Aₙ − m) / Sₙ  →  N(0, 1)    （依分布收敛）
Iₙ = [Aₙ − zSₙ/√n, Aₙ + zSₙ/√n]
P(m ∈ Iₙ) → P(−z ≤ Z ≤ z),  Z ~ N(0, 1)
```

若右侧为 1 − α，这就是渐近置信水平，不保证每个有限样本量都达到该覆盖率。
当 Sₙ = 0 时，区间只有一个点；Lean 的除零约定却会让学生化统计量等于零。
所以 `meanInterval_coverage` 直接处理事件 |√n · (Aₙ − m)| ≤ zSₙ，不除以 Sₙ。

[验证用例](tests/Check.lean) 还给出伯努利总体的应用：成功概率 p 在 (0, 1) 内，
观测频率为 q 时，区间半宽为 z√(q(1−q))/√n。即使 q 恰好为 0 或 1，区间定义仍然适用。

## 双侧均值检验

要检验 H₀: m = m₀ 对 H₁: m ≠ m₀，给定临界值 z > 0，
[HypothesisTest.lean](src/Probability/HypothesisTest.lean) 将拒绝域定义为

```text
Rₙ = { √n · |Aₙ − m₀| > zSₙ }
```

对每个 n ≥ 1，每份样本都满足：拒绝 H₀ 当且仅当 m₀ 不在上一节的闭区间 Iₙ 中。
等于端点时不拒绝。若 Sₙ > 0，这等价于学生化统计量的绝对值大于 z；
若 Sₙ = 0，则恰在 Aₙ ≠ m₀ 时拒绝。两种情况都无需约定如何解释除零。

[TestLimits.lean](src/Probability/TestLimits.lean) 证明了临界值的存在性和拒绝概率的极限：

- **显著性水平**：对每个 0 < α < 1，存在 z > 0 使 P(−z ≤ Z ≤ z) = 1 − α，
  其中 Z 服从标准正态分布。证明用到中心区间概率的连续性和中间值定理。
- **原假设成立**：相互独立、同分布、平方可积且总体方差为正时，第一类错误率 P(Rₙ) 趋于 α。
  这是对每个满足条件的总体分别成立的极限，不保证有限样本的错误率不超过 α。
- **固定备择成立**：两两独立、同分布且平方可积即可。区间半宽趋于零，而 |Aₙ − m₀| 趋于正数。
  几乎每条样本路径最终都会一直拒绝 H₀，因此功效趋于 1，第二类错误率趋于 0。这里允许总体方差为零。

[验证用例](tests/Check.lean) 对 α = 1/20 选取同一个临界值，验证真实均值与假设值相等时
拒绝概率趋于 5%，不等时趋于 1。证明不把近似值 1.96 当成精确分位数。

## 伯努利参数估计

独立重复试验 n 次，每次成功记为 1，失败记为 0，成功概率为 p。若观察到 k 次成功，
在 n > 0 时，矩估计和极大似然估计给出同一个答案：成功频率 q = k/n。

### 为什么是 k/n？

**矩估计。** [Bernoulli.lean](src/Probability/Bernoulli.lean) 从成功事件的概率出发，
利用 0/1 变量就是该事件的指示函数，证明 E[X] = p。令总体一阶矩等于样本均值，
得到 p = q。

**极大似然估计。** [BernoulliLikelihood.lean](src/Probability/BernoulliLikelihood.lean)
先用相互独立性推导指定有序样本的概率。把样本固定，让候选参数 t 在 [0,1] 上变化：

```text
L(t) = t^k (1−t)^(n−k)
```

当 0 < k < n 时，两个比值 t/q 和 (1−t)/(1−q) 以 q 和 1−q 为权重的算术平均恰为 1。
若 t ≠ q，两比值不同，严格加权算术–几何平均不等式给出 L(t)/L(q) < 1。
若 k = 0 或 k = n，分别在端点 0 或 1 唯一取得最大值。空样本的似然恒为 1，没有唯一解。

例如，指定序列 (1,0,1) 的似然为 t²(1−t)，唯一极大点是 2/3。
若只记录「三次中两次成功」，则概率是 3t²(1−t)。多出的组合系数不改变极大点。

### 估计量的性质

把成功频率作为随机变量 Qₙ，令各项同分布，成功概率为 p。0/1 取值保证平方可积。

| 结论 | 额外条件 |
|---|---|
| E[Qₙ] = p | n > 0，无需独立 |
| Var(Qₙ) = p(1−p)/n | n > 0，两两独立 |
| Qₙ 几乎处处趋于 p | 两两独立 |
| √n(Qₙ−p) 依分布趋于 N(0, p(1−p)) | 相互独立 |
| √n(Qₙ−p)/√(p(1−p)) 依分布趋于标准正态 | 相互独立且 0 < p < 1 |

[验证用例](tests/Check.lean) 检查了一阶矩方程与似然极大条件的等价性，以及 p = 1 时的退化极限。
似然的唯一极大点描述的是固定数据下的参数选择，并不直接证明估计量在所有无偏估计中方差最小。

## 成功频率的最优性

独立抛两次公平硬币。只看第一次是否为正面，也是正面概率的无偏估计，但方差为 1/4。
用两次的正面频率，方差降到 1/8。还能做得更好吗？

[有序样本模型](src/Probability/BernoulliExperiment.lean) 允许估计量 T 使用全部 n 次试验的结果和顺序。
每份布尔序列 x 的概率沿用上一节的似然，所有序列的概率之和为 1。
这里的无偏性要求**同一个** T 对每个 0 < p < 1 都满足 Eₚ[T] = p。
如果只要求在 p = 1/2 时正确，常量 1/2 的方差就是零，下面的下界便不成立。

### 从似然导数到 Fisher 信息量

记 K 为成功次数，Qₙ = K/n。[得分函数](src/Probability/BernoulliScore.lean) 是对数似然的导数：

```text
Uₚ(x) = (d/dp) log Lₓ(p) = (K(x) − np) / (p(1−p))
```

[信息量证明](src/Probability/FisherInformation.lean) 对有限求和逐项求导。
对总概率 1 求导得到 Eₚ[Uₚ] = 0。对无偏性等式求导得到 Eₚ[(T−p)Uₚ] = 1。
成功频率满足 Qₙ − p = p(1−p)Uₚ/n，代入即得 Iₙ(p) = Eₚ[Uₚ²] = n/(p(1−p))。

### 方差下界和取等条件

[CramerRao.lean](src/Probability/CramerRao.lean) 对 n ≥ 1、0 < p < 1 证明了精确等式：

```text
Varₚ(T) − p(1−p)/n = Eₚ[(T − Qₙ)²] ≥ 0
```

因此 Varₚ(T) ≥ 1/Iₙ(p)。成功频率达到下界，且每份有序样本的概率都严格为正。
只要在一个内部参数处取等，T 就必须在每份样本上与成功频率完全一致。

这是伯努利模型的有限样本结论，不需要令 n 趋于无穷，也不比较有偏估计量。
[验证用例](tests/Check.lean) 包括空样本、两次抛掷只看第一次、100 次公平抛掷的方差下界 1/400，
以及只在一点无偏的反例。

## 版权与许可

Copyright (C) 2026 Cle2ment

本项目采用 [WTFPL v2](LICENSE) 许可证。
