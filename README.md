# 概率论与数理统计 · Lean 证明

用 Lean 4 从样本均值的误差界和极限定理出发，推导[未知方差下的置信区间](#总体方差未知时的统计推断)、[双侧均值检验](#双侧均值检验)和[伯努利参数估计](#伯努利参数估计)，并比较[最小方差无偏估计](#成功频率的最优性)与[极小极大估计](#平方损失下的极小极大估计)。最后给出[固定样本量下无偏估计存在的充要条件](#有限样本下的无偏可估性)。

- **有限离散模型**：用有理数表示权重与随机变量，可精确计算反例和取等情形。
- **一般概率空间**：用 Mathlib 的测度、积分和实值随机变量证明[弱大数定律](#弱大数定律)和[中心极限定理](#中心极限定理)。

## 按主题查找

[证明总入口](src/Probability.lean) 和 [测试总入口](tests/Check.lean) 只汇总导入。可用 `import Probability` 导入全部证明，也可按主题导入，例如 `import Probability.Decision`。

| 主题 | 证明目录 | 算例、反例与公理检查 |
|---|---|---|
| 有限概率、方差与样本 | [Finite](src/Probability/Finite/) | [Check.Finite](tests/Check/Finite.lean) |
| 大数定律与中心极限定理 | [Limits](src/Probability/Limits/) | [Check.Limits](tests/Check/Limits.lean) |
| 置信区间与假设检验 | [Inference](src/Probability/Inference/) | [Check.Inference](tests/Check/Inference.lean) |
| 伯努利模型、似然与估计 | [Bernoulli](src/Probability/Bernoulli/) | [Check.Bernoulli](tests/Check/Bernoulli.lean) |
| 得分、Fisher 信息量与方差下界 | [Efficiency](src/Probability/Efficiency/) | [Check.Efficiency](tests/Check/Efficiency.lean) |
| 贝叶斯风险与极小极大估计 | [Decision](src/Probability/Decision/) | [Check.Decision](tests/Check/Decision.lean) |
| [充分性、完备性与无偏可估性](#有限样本下的无偏可估性) | [Sufficiency](src/Probability/Sufficiency/) | [Check.Sufficiency](tests/Check/Sufficiency.lean) |
| [一般有限模型与多类别分布](#一般有限模型与多类别分布) | [FiniteModel](src/Probability/Sufficiency/FiniteModel.lean) | [多类别算例](tests/Check/Sufficiency/FiniteModel.lean) |

## 运行

在 Windows 上可用 `scoop install main/elan` 安装工具链管理器，再打开新终端。
首次构建时，在仓库根目录下载所需模块及其依赖的预编译缓存：

```powershell
$env:MATHLIB_CACHE_DIR = Join-Path $PWD ".lake/mathlib-cache"
lake exe cache get Mathlib.Probability.Moments.Variance Mathlib.Probability.StrongLaw Mathlib.MeasureTheory.Function.ConvergenceInMeasure Mathlib.Analysis.SpecificLimits.Basic Mathlib.Probability.CentralLimitTheorem Mathlib.Analysis.SpecialFunctions.Log.Deriv Mathlib.Probability.Distributions.Beta
```

日常验证：

```powershell
lake build
lake test
```

默认的 `lake build` 只构建证明库，`lake test` 构建全部主题测试，检查算例和公理依赖。
单独验证一个主题时，运行对应的测试目标，例如 `lake build Check.Decision`。
修改测试后请用 Lake 重新构建；直接运行 `lake env lean tests/Check.lean` 不会重编译导入的测试文件。

`lean-toolchain` 和 `lake-manifest.json` 固定工具链和依赖版本。
若只需清理本项目的构建产物，使用 `lake clean probability-and-statistics`，避免清除依赖的预编译文件。

## 从一个容易写错的等式开始

两个随机变量相加时，和的方差还取决于它们的协方差：

```math
\mathrm{Var}(X+Y)=\mathrm{Var}(X)+\mathrm{Var}(Y)+2\mathrm{Cov}(X,Y).
```

[Basic.lean](src/Probability/Finite/Basic.lean) 用带权结果列表表示分布，权重非负且总和为 $`1`$。
相同结果可以出现多次，按各自权重累加。

1. `mean_add` 用列表归纳证明期望的可加性。
2. `variance_add` 先把和的均值拆开，再逐项展开中心化后的平方。
3. `variance_add_of_uncorrelated` 只在协方差为零时消去交叉项，不需要独立性。

[验证用例](tests/Check/Finite.lean) 取一次公平抛硬币的正面指示变量 $`X`$，令 $`Y=X`$。
此时 $`\mathrm{Var}(X)=1/4`$，$`\mathrm{Var}(X+X)=1`$，而 $`\mathrm{Var}(X)+\mathrm{Var}(X)=1/2`$。
其中一个 `example` 证明这两者不等。把它的 `≠` 临时改成 `=`，
运行 `lake build Check.Finite` 即可看到 Lean 拒绝错误命题；试完请改回。

## 独立性与反例

[Independence.lean](src/Probability/Finite/Independence.lean) 用任意有理值变换的乘积期望分解来定义独立性。
取两个中心化变换就得到“独立蕴含协方差为零”。逆命题和另一种常见推断均有反例：

- $`X`$ 等概率取 $`-1,0,1`$，令 $`Y=X^2`$。二者协方差为零，但同时为零的概率为 $`1/3`$，而非 $`1/9`$。
- 独立抛两枚公平硬币。第一枚正面、第二枚正面、两枚结果不同，这三个事件两两独立，
  却不可能同时发生；若相互独立，三者同时发生的概率应为 $`1/8`$。

## 切比雪夫不等式

对任意正有理数 $`\varepsilon`$，`chebyshev` 证明

```math
\varepsilon^2\,\mathbb P\bigl(\lvert X-\mathbb E[X]\rvert\ge\varepsilon\bigr)\le\mathrm{Var}(X).
```

令 $`z=X-\mathbb E[X]`$。若 $`\lvert z\rvert\ge\varepsilon`$，则 $`z^2\ge\varepsilon^2`$；否则事件的指示函数为零。
因此每个结果都满足 $`\varepsilon^2\mathbf{1}_{\{\lvert z\rvert\ge\varepsilon\}}\le z^2`$。`tail_bound` 证明这个逐点不等式，
`chebyshev` 再乘上每个结果的非负权重并求和。

边界用例：同一枚硬币取 $`\varepsilon=1/2`$，
两个结果到均值的距离都恰为 $`1/2`$，尾部概率为 $`1`$，两边都等于 $`1/4`$。

[Sharpness.lean](src/Probability/Finite/Sharpness.lean) 证明常数 $`1`$ 最优。
令 $`-1,0,1`$ 的概率依次为 $`1/4,1/2,1/4`$，取 $`\varepsilon=1`$。尾概率和方差均为 $`1/2`$，
所以用任何有理数 $`c<1`$ 将右边改成 $`c\mathrm{Var}(X)`$ 都会使不等式失效。

## 为什么样本方差除以 $`n-1`$？

[Sample.lean](src/Probability/Finite/Sample.lean) 把每次观测表示成同一概率空间上的一个随机变量。
设 $`n\ge 1`$，各观测有共同均值 $`\mu`$、共同方差 $`v`$，且两两不相关。则样本均值 $`\bar X`$ 满足
$`\mathbb E[\bar X]=\mu`$、$`\mathrm{Var}(\bar X)=v/n`$。仅将同一个观测复制 $`n`$ 次不能保证方差缩小。

[Bessel.lean](src/Probability/Finite/Bessel.lean) 先证明逐点恒等式：

```math
\sum_{i=1}^n(X_i-\bar X)^2=\sum_{i=1}^n(X_i-\mu)^2-n(\bar X-\mu)^2.
```

等式右侧两项的期望分别是 $`nv`$ 和 $`v`$。于是当 $`n\ge 2`$ 时，离差平方和除以 $`n-1`$ 的期望正好是 $`v`$。
两次独立抛公平硬币时，除以 $`n`$ 得到的估计量期望只有 $`1/8`$，校正后是 $`1/4`$。

## 蒙特卡洛：样本量够不够？

[MonteCarlo.lean](src/Probability/Finite/MonteCarlo.lean) 将切比雪夫不等式用于样本均值：

```math
\mathbb P\bigl(\lvert\bar X-\mu\rvert\ge\varepsilon\bigr)\le\frac{v}{n\varepsilon^2},\qquad\varepsilon>0.
```

若模拟输出两两独立、均值和方差分别为 $`\mu`$ 和 $`v`$，给定失败概率预算 $`\delta>0`$，
则正整数 $`n`$ 满足 $`n\ge v/(\delta\varepsilon^2)`$ 就足以把上述概率控制在 $`\delta`$ 以内。
这是充分条件，不保证样本量最小。测试中取两次独立抛掷、$`\varepsilon=\delta=1/2`$，
样本量刚好达到门槛，实际尾概率也恰好为 $`1/2`$。

这项保证针对模拟输出的数学模型，不验证随机数生成器的实现。

## 弱大数定律

在一般概率空间上，令 $`A_n`$ 为 $`X_0`$ 到 $`X_{n-1}`$ 的算术平均。我们要证明对每个固定的 $`\varepsilon>0`$，
当 $`n\to\infty`$ 时，偏差至少为 $`\varepsilon`$ 的概率趋于零。Lean 中的结论是
`TendstoInMeasure μ (average X) atTop (fun _ => m)`，其中 $`\mu`$ 是概率测度，$`m`$ 是共同均值。
空前缀的平均 $`A_0`$ 约定为零，尾界只对 $`n\ge 1`$ 使用。

### 从方差到依概率收敛

[RealMoments.lean](src/Probability/Limits/RealMoments.lean) 要求每项平方可积、均值相同、
两两不相关，且各项方差有共同上界 $`V`$。把和的方差展开为协方差双重求和后，
非对角项全为零。由此得到：

```math
\begin{aligned}
\mathrm{Var}(A_n)&=\frac{1}{n^2}\sum_{i=0}^{n-1}\mathrm{Var}(X_i)\le\frac{V}{n},\\ \mathbb P\bigl(\lvert A_n-m\rvert\ge\varepsilon\bigr)&\le\frac{V}{n\varepsilon^2}\longrightarrow 0.
\end{aligned}
```

[WeakLaw.lean](src/Probability/Limits/WeakLaw.lean) 中的 `weakLaw_of_uncorrelated` 用夹逼定理完成极限证明。
`weakLaw_of_independent` 只在消去协方差时使用两两独立。两条定理都不要求同分布。

### 只有一阶矩时

`weakLaw_of_identDistrib` 要求两两独立且同分布，但只要求第一项可积。
它调用 Mathlib 的 `strong_law_ae_real` 得到几乎处处收敛，再推出依概率收敛。
这条路径不提供上面的有限样本误差界。

## 中心极限定理

弱大数定律说明样本均值 $`A_n`$ 接近总体均值 $`m`$。误差缩小后，怎样看清它的分布？

[Fluctuations.lean](src/Probability/Limits/Fluctuations.lean) 证明，若各项平方可积、两两不相关且方差均为 $`v`$，
则对 $`n\ge 1`$ 有 $`\mathrm{Var}(\sqrt n(A_n-m))=v`$。这个等式解释了为什么乘以 $`\sqrt n`$，但不能单独推出正态极限。

[CentralLimit.lean](src/Probability/Limits/CentralLimit.lean) 进一步要求序列**相互独立且同分布**，
并显式要求第一项平方可积。这里的相互独立比弱大数定律用到的两两独立更强。

- `fluctuation_clt` 将 Mathlib 的和式中心极限定理改写为 $`\sqrt n(A_n-m)\xrightarrow{d}\mathcal N(0,v)`$。
  若 $`v=0`$，极限是集中在零点的概率测度，不做标准化。
- 若 $`v>0`$，令 $`Z_n=\sqrt n(A_n-m)/\sqrt v`$。`standardized_charFun` 先验证单项标准化后均值为零、二阶矩为一，
  再利用独立性和 Mathlib 的特征函数幂极限定理，证明对每个实数 $`t`$，$`\varphi_{Z_n}(t)\to\exp(-t^2/2)`$。
- `standardized_clt` 用 Lévy 连续性定理推出 $`Z_n`$ 依分布收敛到标准正态。
  `standardized_cdf` 进一步利用标准正态在单点处概率为零，得到对每个实数 $`x`$，$`\mathbb P(Z_n\le x)\to\Phi(x)`$。

[验证用例](tests/Check/Limits.lean) 取独立同分布的公平硬币正面指示变量，由 $`X^2=X`$ 算出方差 $`1/4`$，
因此 $`2\sqrt n(A_n-1/2)`$ 的分布函数趋于 $`\Phi`$。这里证明的是极限，不是说有限次抛掷就服从正态分布。

## 总体方差未知时的统计推断

中心极限定理用总体标准差 $`\sigma`$ 标准化误差，但实际抽样时通常不知道 $`\sigma`$。
能否用同一份样本估计它，再为总体均值 $`m`$ 构造置信区间？

[Consistency.lean](src/Probability/Inference/Consistency.lean) 定义经验方差并证明其强一致性：

```math
S_n^2=\frac1n\sum_{i=0}^{n-1}(X_i-A_n)^2=\frac1n\sum_{i=0}^{n-1}X_i^2-A_n^2.
```

这里分母取 $`n`$，区别于上面的贝塞尔校正。两两独立、同分布且平方可积时，
分别对 $`X_i`$ 和 $`X_i^2`$ 应用强大数定律，得到 $`A_n\to m`$、$`S_n^2\to\sigma^2`$ 几乎处处成立。无需四阶矩。

[Slutsky.lean](src/Probability/Limits/Slutsky.lean) 证明：若分子依分布收敛、分母依概率收敛到非零常数，
商就依分布收敛到相应的商。分子和分母不必独立。

[MeanInterval.lean](src/Probability/Inference/MeanInterval.lean) 要求相互独立、同分布、平方可积且 $`\sigma^2>0`$。
令 $`S_n`$ 为经验方差的平方根。由 $`S_n/\sigma\xrightarrow{\mathbb P}1`$ 和 Slutsky 定理，得到学生化均值的正态极限。
对固定临界值 $`z\ge 0`$，还证明了双侧区间的覆盖率极限：

```math
\frac{\sqrt n(A_n-m)}{S_n}\xrightarrow{d}\mathcal N(0,1).
```

```math
I_n=\left[A_n-\frac{zS_n}{\sqrt n},\,A_n+\frac{zS_n}{\sqrt n}\right].
```

```math
\mathbb P(m\in I_n)\longrightarrow\mathbb P(-z\le Z\le z),\qquad Z\sim\mathcal N(0,1).
```

若右侧为 $`1-\alpha`$，这就是渐近置信水平，不保证每个有限样本量都达到该覆盖率。
当 $`S_n=0`$ 时，区间只有一个点；Lean 的除零约定却会让学生化统计量等于零。
所以 `meanInterval_coverage` 直接处理事件 $`\lvert\sqrt n(A_n-m)\rvert\le zS_n`$，不除以 $`S_n`$。

[验证用例](tests/Check/Inference.lean) 还给出伯努利总体的应用：成功概率 $`p`$ 在 $`(0,1)`$ 内，
观测频率为 $`q`$ 时，区间半宽为 $`z\sqrt{q(1-q)}/\sqrt n`$。即使 $`q`$ 恰好为 $`0`$ 或 $`1`$，区间定义仍然适用。

## 双侧均值检验

要检验 $`H_0:m=m_0`$ 对 $`H_1:m\ne m_0`$，给定临界值 $`z>0`$，
[HypothesisTest.lean](src/Probability/Inference/HypothesisTest.lean) 将拒绝域定义为

```math
R_n=\bigl\{\sqrt n\,\lvert A_n-m_0\rvert>zS_n\bigr\}.
```

对每个 $`n\ge 1`$，每份样本都满足：拒绝 $`H_0`$ 当且仅当 $`m_0`$ 不在上一节的闭区间 $`I_n`$ 中。
等于端点时不拒绝。若 $`S_n>0`$，这等价于学生化统计量的绝对值大于 $`z`$；
若 $`S_n=0`$，则恰在 $`A_n\ne m_0`$ 时拒绝。两种情况都无需约定如何解释除零。

[TestLimits.lean](src/Probability/Inference/TestLimits.lean) 证明了临界值的存在性和拒绝概率的极限：

- **显著性水平**：对每个 $`0<\alpha<1`$，存在 $`z>0`$ 使 $`\mathbb P(-z\le Z\le z)=1-\alpha`$，
  其中 $`Z`$ 服从标准正态分布。证明用到中心区间概率的连续性和中间值定理。
- **原假设成立**：相互独立、同分布、平方可积且总体方差为正时，第一类错误率 $`\mathbb P(R_n)`$ 趋于 $`\alpha`$。
  这是对每个满足条件的总体分别成立的极限，不保证有限样本的错误率不超过 $`\alpha`$。
- **固定备择成立**：两两独立、同分布且平方可积即可。区间半宽趋于零，而 $`\lvert A_n-m_0\rvert`$ 趋于正数。
  几乎每条样本路径最终都会一直拒绝 $`H_0`$，因此功效趋于 $`1`$，第二类错误率趋于 $`0`$。这里允许总体方差为零。

[验证用例](tests/Check/Inference.lean) 对 $`\alpha=1/20`$ 选取同一个临界值，验证真实均值与假设值相等时
拒绝概率趋于 $`5\%`$，不等时趋于 $`1`$。证明不把近似值 $`1.96`$ 当成精确分位数。

## 伯努利参数估计

独立重复试验 $`n`$ 次，每次成功记为 $`1`$，失败记为 $`0`$，成功概率为 $`p`$。若观察到 $`k`$ 次成功，
在 $`n>0`$ 时，矩估计和极大似然估计给出同一个答案：成功频率 $`q=k/n`$。

### 为什么是 $`k/n`$？

**矩估计。** [Estimation.lean](src/Probability/Bernoulli/Estimation.lean) 从成功事件的概率出发，
利用取值为 $`0`$ 或 $`1`$ 的变量就是该事件的指示函数，证明 $`\mathbb E[X]=p`$。令总体一阶矩等于样本均值，
得到 $`p=q`$。

**极大似然估计。** [Likelihood.lean](src/Probability/Bernoulli/Likelihood.lean)
先用相互独立性推导指定有序样本的概率。把样本固定，让候选参数 $`t`$ 在 $`[0,1]`$ 上变化：

```math
L(t)=t^k(1-t)^{n-k}.
```

当 $`0<k<n`$ 时，两个比值 $`t/q`$ 和 $`(1-t)/(1-q)`$ 以 $`q`$ 和 $`1-q`$ 为权重的算术平均恰为 $`1`$。
若 $`t\ne q`$，两比值不同，严格加权算术–几何平均不等式给出 $`L(t)/L(q)<1`$。
若 $`k=0`$ 或 $`k=n`$，分别在端点 $`0`$ 或 $`1`$ 唯一取得最大值。空样本的似然恒为 $`1`$，没有唯一解。

例如，指定序列 $`(1,0,1)`$ 的似然为 $`t^2(1-t)`$，唯一极大点是 $`2/3`$。
若只记录「三次中两次成功」，则概率是 $`3t^2(1-t)`$。多出的组合系数不改变极大点。

### 估计量的性质

把成功频率作为随机变量 $`Q_n`$，令各项同分布，成功概率为 $`p`$。取值只有 $`0`$ 或 $`1`$，故平方可积。

| 结论 | 额外条件 |
|---|---|
| $`\mathbb E[Q_n]=p`$ | $`n>0`$，无需独立 |
| $`\mathrm{Var}(Q_n)=p(1-p)/n`$ | $`n>0`$，两两独立 |
| $`Q_n\xrightarrow{\mathrm{a.s.}}p`$ | 两两独立 |
| $`\sqrt n(Q_n-p)\xrightarrow{d}\mathcal N(0,p(1-p))`$ | 相互独立 |
| $`\frac{\sqrt n(Q_n-p)}{\sqrt{p(1-p)}}\xrightarrow{d}\mathcal N(0,1)`$ | 相互独立且 $`0<p<1`$ |

[验证用例](tests/Check/Bernoulli.lean) 检查了一阶矩方程与似然极大条件的等价性，以及 $`p=1`$ 时的退化极限。
似然的唯一极大点描述的是固定数据下的参数选择，并不直接证明估计量在所有无偏估计中方差最小。

## 成功频率的最优性

独立抛两次公平硬币。只看第一次是否为正面，也是正面概率的无偏估计，但方差为 $`1/4`$。
用两次的正面频率，方差降到 $`1/8`$。还能做得更好吗？

[有序样本模型](src/Probability/Bernoulli/Experiment.lean) 允许估计量 $`T`$ 使用全部 $`n`$ 次试验的结果和顺序。
每份布尔序列 $`x`$ 的概率沿用上一节的似然，所有序列的概率之和为 $`1`$。
这里的无偏性要求**同一个** $`T`$ 对每个 $`0<p<1`$ 都满足 $`\mathbb E_p[T]=p`$。
如果只要求在 $`p=1/2`$ 时正确，常量 $`1/2`$ 的方差就是零，下面的下界便不成立。

### 从似然导数到 Fisher 信息量

记 $`K`$ 为成功次数，$`Q_n=K/n`$。[得分函数](src/Probability/Efficiency/Score.lean) 是对数似然的导数：

```math
U_p(x)=\frac{d}{dp}\log L_x(p)=\frac{K(x)-np}{p(1-p)}.
```

[信息量证明](src/Probability/Efficiency/FisherInformation.lean) 对有限求和逐项求导。
对总概率 $`1`$ 求导得到 $`\mathbb E_p[U_p]=0`$。对无偏性等式求导得到 $`\mathbb E_p[(T-p)U_p]=1`$。
成功频率满足 $`Q_n-p=p(1-p)U_p/n`$，代入即得 $`I_n(p)=\mathbb E_p[U_p^2]=n/(p(1-p))`$。

### 方差下界和取等条件

[CramerRao.lean](src/Probability/Efficiency/CramerRao.lean) 对 $`n\ge 1`$、$`0<p<1`$ 证明了精确等式：

```math
\mathrm{Var}_p(T)-\frac{p(1-p)}n=\mathbb E_p\bigl[(T-Q_n)^2\bigr]\ge 0.
```

因此 $`\mathrm{Var}_p(T)\ge 1/I_n(p)`$。成功频率达到下界，且每份有序样本的概率都严格为正。
只要在一个内部参数处取等，$`T`$ 就必须在每份样本上与成功频率完全一致。

这是伯努利模型的有限样本结论，不需要令 $`n\to\infty`$，也不比较有偏估计量。
[验证用例](tests/Check/Efficiency.lean) 包括空样本、两次抛掷只看第一次、$`100`$ 次公平抛掷的方差下界 $`1/400`$，
以及只在一点无偏的反例。

## 平方损失下的极小极大估计

只抛一次硬币。成功频率只能取 $`0`$ 或 $`1`$。如果把这两个答案分别改成 $`1/4`$ 和 $`3/4`$，会怎样？

- 当 $`p=1/2`$ 时，均方误差从 $`1/4`$ 降到 $`1/16`$。
- 当 $`p=0`$ 或 $`p=1`$ 时，成功频率原本完全准确，改动后均方误差反而升到 $`1/16`$。

这里改善的是**最坏情形**，并非每个参数点。允许估计量有偏后，比较的是平方损失风险
$`R(p,T)=\mathbb E_p[(T-p)^2]`$，其中既包括方差，也包括偏差的平方。

### 怎样让风险与参数无关？

设 $`n\ge 1`$，$`K`$ 为成功次数。[Risk.lean](src/Probability/Decision/Risk.lean)
将成功频率向 $`1/2`$ 收缩，得到估计量

```math
\widetilde p=\frac{K+\sqrt n/2}{n+\sqrt n}
=\frac{\sqrt n}{\sqrt n+1}Q_n+\frac{1}{\sqrt n+1}\cdot\frac12.
```

把频率的方差和收缩引入的偏差代入，得到

```math
R(p,\widetilde p)
=\frac{p(1-p)+(p-1/2)^2}{(\sqrt n+1)^2}
=\frac{1}{4(\sqrt n+1)^2}.
```

该等式对整个 $`[0,1]`$ 成立，包括两个端点。但风险恒定还不能排除另一个估计量在所有参数处都做得更好。

### 为什么没有更低的最坏风险？

取对称先验 $`p\sim\mathrm{Beta}(a,a)`$，其中 $`a>0`$。记 $`B_a(T)`$ 为按这个先验平均的风险，
$`w_a(x)`$ 为观测到有序样本 $`x`$ 的边际概率。[BetaPrior.lean](src/Probability/Decision/BetaPrior.lean)
证明每个 $`w_a(x)>0`$，并计算出后验均值 $`m_a(x)=(K(x)+a)/(n+2a)`$。
[BayesRisk.lean](src/Probability/Decision/BayesRisk.lean) 逐份样本展开平方，得到

```math
B_a(T)-B_a(m_a)=\sum_{x\in\{0,1\}^n}w_a(x)\bigl(T(x)-m_a(x)\bigr)^2\ge 0.
```

选取 $`a=\sqrt n/2`$，后验均值恰好就是 $`\widetilde p`$。由于平均风险不会超过最坏风险，

```math
\sup_{p\in[0,1]}R(p,T)\ge B_a(T)\ge B_a(\widetilde p)
=\frac{1}{4(\sqrt n+1)^2}.
```

[Minimax.lean](src/Probability/Decision/Minimax.lean) 证明收缩估计达到这个下界：

```math
\inf_{T:\{0,1\}^n\to\mathbb R}\ \sup_{p\in[0,1]} R(p,T)
=\frac{1}{4(\sqrt n+1)^2}.
```

若另一个估计量也达到下界，上面的平均风险差就必须为零。每项权重都严格为正，
因此它在每份样本上的输出都与 $`\widetilde p`$ 相同。这证明了极小极大估计的唯一性，无需假设无偏。

相比之下，成功频率的最坏风险为 $`1/(4n)`$，在 $`p=1/2`$ 处达到。
[验证用例](tests/Check/Decision.lean) 中，$`n=100`$ 时收缩将最坏风险从 $`1/400`$ 降至 $`1/484`$。
空样本不适用上述收缩公式。

## 有限样本下的无偏可估性

假设要估计 $`p^2`$。只抛一次硬币，无论给正反面各指定什么实数，估计量的期望都是
$`p`$ 的一次或常数函数，不可能恒等于 $`p^2`$。抛两次则很简单：仅在两次都成功时取 $`1`$，否则取 $`0`$。
下面把这个问题推广到任意目标 $`g(p)`$：给定 $`n`$ 次独立试验，能否无偏估计它？能的话，怎样做到方差最小？

### 观测顺序能帮忙吗？

[二项计数](src/Probability/Bernoulli/Binomial.lean) 将有序样本按成功次数 $`K`$ 分组。
恰有 $`k`$ 次成功的样本对应从 $`n`$ 个位置中选出 $`k`$ 个位置，每份样本的概率相同。因此

```math
\mathbb P_p(K=k)=\binom nk p^k(1-p)^{n-k}.
```

若 $`0<p<1`$ 且 $`K(x)=k`$，[条件概率](src/Probability/Sufficiency/Conditional.lean) 满足

```math
\mathbb P_p(X=x\mid K=k)=\frac{1}{\binom nk}.
```

这个条件分布不依赖 $`p`$，所以 $`K`$ 是充分统计量。把任意规则 $`T`$ 在同一组内的输出取算术平均，
得到不依赖未知参数的规则 $`T^*`$。例如，两次试验中只看第一次，对 $`(1,0)`$ 和 $`(0,1)`$ 分别报出
$`1`$ 和 $`0`$；分组后两者都报出 $`1/2`$。

[Rao–Blackwell 分解](src/Probability/Sufficiency/RaoBlackwell.lean) 证明分组前后期望不变。
对任意实数中心 $`c`$，平方损失的差额恰好是

```math
\mathbb E_p[(T-c)^2]-\mathbb E_p[(T^*-c)^2]=\mathbb E_p[(T-T^*)^2].
```

取 $`c=p`$ 得到风险差额，取 $`c=\mathbb E_p[T]`$ 得到方差差额。
两者在 $`[0,1]`$ 上均非负，不要求无偏。对内部参数，若同组内有两份样本的输出不同，改进就严格为正。
端点处有些组的概率为零，不能据此推断逐点相等。

### 为什么最优无偏估计唯一？

假设 $`\mathbb E_p[h(K)]=0`$ 对每个 $`0<p<1`$ 都成立。令 $`t=p/(1-p)`$，约去公共因子，得到

```math
\sum_{k=0}^n \binom nk h(k)t^k=0,\qquad t>0.
```

[完备性证明](src/Probability/Sufficiency/Completeness.lean) 利用多项式在无穷多个点为零就恒为零，
逐项推出 $`h(k)=0`$，其中 $`0\le k\le n`$。这只约束能观测到的次数。

任取两个对 $`g(p)`$ 无偏的规则，分组后它们的差满足上述条件，因而给出同一个估计量。
结合方差差额，[Lehmann–Scheffé 定理](src/Probability/Sufficiency/LehmannScheffe.lean)
说明它是唯一的一致最小方差无偏估计量（UMVU）。这里比较的是完整有序样本上的所有无偏规则。

### 哪些目标可以无偏估计？

[可估性定理](src/Probability/Sufficiency/Estimability.lean) 给出了充要条件：

> 固定样本量 $`n`$。存在对所有 $`0<p<1`$ 都无偏的估计量，当且仅当目标在这个区间上
> 与一个次数不超过 $`n`$ 的实多项式相同。区间外的取值无关。

必要性来自每份样本的概率都是次数至多为 $`n`$ 的多项式。反过来，
[阶乘矩恒等式](src/Probability/Bernoulli/FactorialMoment.lean) 为每个 $`0\le r\le n`$ 构造出
$`p^r`$ 的无偏估计量。按多项式系数线性组合，便得到相应目标的唯一 UMVU 估计量：

```math
g(p)=\sum_{r=0}^n a_rp^r
\quad\Longrightarrow\quad
\widehat g(K)=\sum_{r=0}^n a_r\frac{\binom Kr}{\binom nr}.
```

[具体估计量](src/Probability/Sufficiency/Examples.lean) 包括：

| 目标 | 唯一 UMVU 估计量 | 样本量 |
|---|---|---|
| $`p`$ | $`K/n`$ | $`n\ge 1`$ |
| $`p^2`$ | $`\frac{K(K-1)}{n(n-1)}`$ | $`n\ge 2`$ |
| $`p(1-p)`$ | $`\frac{K(n-K)}{n(n-1)}`$ | $`n\ge 2`$ |

所以 $`p^n`$ 可以无偏估计，$`p^{n+1}`$ 则不行。更强的是，$`\sqrt p`$、$`\log p`$ 和 $`e^p`$
在任何固定有限样本量下都[不存在无偏估计量](src/Probability/Sufficiency/NonEstimable.lean)。
[非多项式证明](src/Probability/Sufficiency/NonPolynomial.lean) 分别使用平方后的次数矛盾、
对数的导数和指数函数等于自身导数的性质。这个结论不排除有偏估计，也不涉及随机停止的试验。

分组测试：[条件化与严格改进](tests/Check/Sufficiency/Conditional.lean)、
[最优性与唯一性](tests/Check/Sufficiency/Optimality.lean)、
[空样本与不可估反例](tests/Check/Sufficiency/Estimability.lean)。

## 一般有限模型与多类别分布

[一般有限模型](src/Probability/Sufficiency/FiniteModel.lean) 只要求样本空间有限、每个参数下的权重非负且总和为 $`1`$。
参数空间可以是无限集，不同参数也可以给不同样本赋零概率。

给定一组需要相同输出的样本对，称满足这些等式的规则为分组规则。
若每个估计量 $`T`$ 都有一个不依赖参数的分组规则 $`U`$，对所有分组规则 $`f`$ 和所有参数 $`\theta`$ 满足

```math
\mathbb E_\theta[(T-U)f]=0,
```

就能恢复前面的期望保持与平方损失分解。若全体期望还能唯一确定分组规则，则任意无偏的分组规则
都在每个参数处达到最小方差。这里用的是逐点完备性，不能从某个参数处的零概率事件直接推出逐点相等。

[多类别分布](src/Probability/Sufficiency/CategoricalPair.lean) 给出了一个非伯努利应用。
从任意有限类别集上的同一分布独立抽取两次，要求交换观测次序时输出不变。对应的分组平均是

```math
U(a,b)=\frac{T(a,b)+T(b,a)}{2}.
```

为什么这个分组完备？参数遍历**所有**类别概率向量。先取集中在一个类别上的分布，就能确定所有对角项。
再取任意两类各占一半的分布，扣除已知的对角项后，就能确定这两类对应的非对角项。

[三类别算例](tests/Check/Sufficiency/FiniteModel.lean) 用第一次观测是否属于指定类别来估计它的概率。
分组平均后得到两次观测中该类别的频率，它在所有对每个概率向量都无偏的规则中方差最小。

## 版权与许可

Copyright (C) 2026 Cle2ment

本项目采用 [WTFPL v2](LICENSE) 许可证。
