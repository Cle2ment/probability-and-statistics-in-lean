# 概率论与数理统计 · Lean 证明

用 Lean 4 证明样本均值的误差界，并说明误差概率为何随样本量增大而趋于零。

- **有限离散模型**：用有理数表示权重与随机变量，可精确计算反例和取等情形。
- **一般概率空间**：用 Mathlib 的测度、积分和实值随机变量证明[弱大数定律](#弱大数定律)。

## 运行

在 Windows 上可用 `scoop install main/elan` 安装工具链管理器，再打开新终端。
首次构建时，在仓库根目录下载所需模块及其依赖的预编译缓存：

```powershell
$env:MATHLIB_CACHE_DIR = Join-Path $PWD ".lake/mathlib-cache"
lake exe cache get Mathlib.Probability.Moments.Variance Mathlib.Probability.StrongLaw Mathlib.MeasureTheory.Function.ConvergenceInMeasure Mathlib.Analysis.SpecificLimits.Basic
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

## 版权与许可

Copyright (C) 2026 Cle2ment

本项目采用 [WTFPL v2](LICENSE) 许可证。
