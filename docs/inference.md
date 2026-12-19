# 极限定理与渐近推断

## 弱大数定律

在一般概率空间上，令 $A_n$ 为 $X_0$ 到 $X_{n-1}$ 的算术平均。我们要证明对每个固定的 $\varepsilon>0$，
当 $n\to\infty$ 时，偏差至少为 $\varepsilon$ 的概率趋于零。Lean 中的结论是
`TendstoInMeasure μ (average X) atTop (fun _ => m)`，其中 $\mu$ 是概率测度， $m$ 是共同均值。
没有观测时，平均值 $A_0$ 约定为零，尾界只对 $n\ge 1$ 使用。

### 从方差到依概率收敛

[RealMoments.lean](../src/Probability/Limits/RealMoments.lean) 要求每项平方可积、均值相同、
两两不相关，且各项方差有共同上界 $V$。把和的方差展开为协方差双重求和后，
非对角项全为零。由此得到：

$$
\mathrm{Var}(A_n)=\frac{1}{n^2}\sum_{i=0}^{n-1}\mathrm{Var}(X_i)\le\frac{V}{n},
$$

$$
\mathbb P\bigl(\lvert A_n-m\rvert\ge\varepsilon\bigr)\le\frac{V}{n\varepsilon^2}\longrightarrow 0.
$$

[WeakLaw.lean](../src/Probability/Limits/WeakLaw.lean) 中的 `weakLaw_of_uncorrelated` 用夹逼定理完成极限证明。
`weakLaw_of_independent` 只在消去协方差时使用两两独立。两条定理都允许各项服从不同的分布。

### 只有一阶矩时

`weakLaw_of_identDistrib` 要求两两独立且同分布，但只要求第一项可积。
它调用 Mathlib 的 `strong_law_ae_real` 得到几乎处处收敛，再推出依概率收敛。
这样能证明收敛，但得不到上面的有限样本误差界。

## 中心极限定理

弱大数定律说明样本均值 $A_n$ 接近总体均值 $m$。当误差越来越小时，该把它放大多少倍，才能看清波动的分布？

[Fluctuations.lean](../src/Probability/Limits/Fluctuations.lean) 证明，若各项平方可积、两两不相关且方差均为 $v$，
则对 $n\ge 1$ 有 $\mathrm{Var}(\sqrt n(A_n-m))=v$。这个等式解释了为什么乘以 $\sqrt n$，但不能单独推出正态极限。

[CentralLimit.lean](../src/Probability/Limits/CentralLimit.lean) 进一步要求序列**相互独立且同分布**，
并显式要求第一项平方可积。这里的相互独立比弱大数定律用到的两两独立更强。

- `fluctuation_clt` 将 Mathlib 的和式中心极限定理改写为 $\sqrt n(A_n-m)\xrightarrow{d}\mathcal N(0,v)$。
  若 $v=0$，极限是集中在零点的概率测度，不做标准化。
- 若 $v>0$，令 $Z_n=\sqrt n(A_n-m)/\sqrt v$。`standardized_charFun` 先验证单项标准化后均值为零、二阶矩为一，
  再利用独立性和 Mathlib 的特征函数幂极限定理，证明对每个实数 $t$， $\varphi_{Z_n}(t)\to\exp(-t^2/2)$。
- `standardized_clt` 用 Lévy 连续性定理推出 $Z_n$ 依分布收敛到标准正态。
  `standardized_cdf` 进一步利用标准正态在单点处概率为零，得到对每个实数 $x$， $\mathbb P(Z_n\le x)\to\Phi(x)$。

[验证用例](../tests/Check/Limits.lean) 取独立同分布的公平硬币正面指示变量，由 $X^2=X$ 算出方差 $1/4$，
因此 $2\sqrt n(A_n-1/2)$ 的分布函数趋于 $\Phi$。这里证明的是极限，不是说有限次抛掷就服从正态分布。

## 总体方差未知时的统计推断

中心极限定理用总体标准差 $\sigma$ 标准化误差，但实际抽样时通常不知道 $\sigma$。
能否用同一份样本估计它，再为总体均值 $m$ 构造置信区间？

[Consistency.lean](../src/Probability/Inference/Consistency.lean) 定义经验方差并证明其强一致性：

$$
S_n^2=\frac1n\sum_{i=0}^{n-1}(X_i-A_n)^2=\frac1n\sum_{i=0}^{n-1}X_i^2-A_n^2.
$$

这里分母取 $n$，与[贝塞尔校正](finite.md)不同。两两独立、同分布且平方可积时，
分别对 $X_i$ 和 $X_i^2$ 应用强大数定律，得到 $A_n\to m$、 $S_n^2\to\sigma^2$ 几乎处处成立。无需四阶矩。

[Slutsky.lean](../src/Probability/Limits/Slutsky.lean) 证明：若分子依分布收敛、分母依概率收敛到非零常数，
商就依分布收敛到相应的商。分子和分母不必独立。

[MeanInterval.lean](../src/Probability/Inference/MeanInterval.lean) 要求相互独立、同分布、平方可积且 $\sigma^2>0$。
令 $S_n$ 为经验方差的平方根。由 $S_n/\sigma\xrightarrow{\mathbb P}1$ 和 Slutsky 定理，得到学生化均值的正态极限。
对固定临界值 $z\ge 0$，还证明了双侧区间的覆盖率极限：

$$
\frac{\sqrt n(A_n-m)}{S_n}\xrightarrow{d}\mathcal N(0,1).
$$

$$
I_n=\left[A_n-\frac{zS_n}{\sqrt n}, A_n+\frac{zS_n}{\sqrt n}\right].
$$

$$
\mathbb P(m\in I_n)\longrightarrow\mathbb P(-z\le Z\le z),\qquad Z\sim\mathcal N(0,1).
$$

若右侧为 $1-\alpha$，这个数就是渐近置信水平。给定有限样本，实际覆盖率可能更低。
当 $S_n=0$ 时，区间缩成一个点。若直接用学生化统计量判断是否覆盖，Lean 的除零约定会让统计量恒为零。
所以 `meanInterval_coverage` 直接处理事件 $\lvert\sqrt n(A_n-m)\rvert\le zS_n$，不除以 $S_n$。

[验证用例](../tests/Check/Inference.lean) 还给出伯努利总体的应用：成功概率 $p$ 在 $(0,1)$ 内，
观测频率为 $q$ 时，区间半宽为 $z\sqrt{q(1-q)}/\sqrt n$。即使 $q$ 恰好为 $0$ 或 $1$，区间定义仍然适用。

## 双侧均值检验

要检验 $H_0:m=m_0$ 对 $H_1:m\ne m_0$，给定临界值 $z>0$，
[HypothesisTest.lean](../src/Probability/Inference/HypothesisTest.lean) 将拒绝域定义为

$$
R_n=\bigl\lbrace\sqrt n\thinspace\lvert A_n-m_0\rvert>zS_n\bigr\rbrace.
$$

对每个 $n\ge 1$，每份样本都满足：拒绝 $H_0$ 当且仅当 $m_0$ 不在上一节的闭区间 $I_n$ 中。
等于端点时不拒绝。若 $S_n>0$，这等价于学生化统计量的绝对值大于 $z$；
若 $S_n=0$，则恰在 $A_n\ne m_0$ 时拒绝。两种情况都无需约定如何解释除零。

[TestLimits.lean](../src/Probability/Inference/TestLimits.lean) 证明了临界值的存在性和拒绝概率的极限：

- **显著性水平**：对每个 $0<\alpha<1$，存在 $z>0$ 使 $\mathbb P(-z\le Z\le z)=1-\alpha$，
  其中 $Z$ 服从标准正态分布。证明用到中心区间概率的连续性和中间值定理。
- **原假设成立**：相互独立、同分布、平方可积且总体方差为正时，第一类错误率 $\mathbb P(R_n)$ 趋于 $\alpha$。
  这是对每个满足条件的总体分别成立的极限，不保证有限样本的错误率不超过 $\alpha$。
- **固定备择成立**：两两独立、同分布且平方可积即可。区间半宽趋于零，而 $\lvert A_n-m_0\rvert$ 趋于正数。
  几乎每条样本路径最终都会一直拒绝 $H_0$，因此功效趋于 $1$，第二类错误率趋于 $0$。这里允许总体方差为零。

[验证用例](../tests/Check/Inference.lean) 对 $\alpha=1/20$ 选取同一个临界值，验证真实均值与假设值相等时
拒绝概率趋于 $0.05$，不等时趋于 $1$。这里用的是精确分位数，而非近似值 $1.96$。

[返回主题索引](../README.md)
