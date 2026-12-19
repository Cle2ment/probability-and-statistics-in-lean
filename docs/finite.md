# 有限概率、方差与抽样

## 两个变量相加，方差也相加吗？

把两次观测相加，不能只把两个方差相加。还要看两次观测如何一起变化：

$$
\mathrm{Var}(X+Y)=\mathrm{Var}(X)+\mathrm{Var}(Y)+2\mathrm{Cov}(X,Y).
$$

[Basic.lean](../src/Probability/Finite/Basic.lean) 用带权结果列表表示分布，权重非负且总和为 $1$。
相同结果可以出现多次，按各自权重累加。

1. `mean_add` 用列表归纳证明期望的可加性。
2. `variance_add` 先把和的均值拆开，再逐项展开中心化后的平方。
3. `variance_add_of_uncorrelated` 只在协方差为零时消去交叉项，不需要独立性。

[验证用例](../tests/Check/Finite.lean) 取一次公平抛硬币的正面指示变量 $X$，令 $Y=X$。
此时 $\mathrm{Var}(X)=1/4$， $\mathrm{Var}(X+X)=1$，而 $\mathrm{Var}(X)+\mathrm{Var}(X)=1/2$。
测试中的 `example` 用 `≠` 记录了这个反例。要看 Lean 如何识别错误，可以临时把 `≠` 改成 `=`，
再运行 `lake build Check.Finite`。试完后记得还原。

## 独立性与反例

[Independence.lean](../src/Probability/Finite/Independence.lean) 用任意有理值变换的乘积期望分解来定义独立性。
取两个中心化变换就得到“独立蕴含协方差为零”。下面两个例子说明，零协方差和两两独立分别能告诉我们多少。

- $X$ 等概率取 $-1,0,1$，令 $Y=X^2$。二者协方差为零，但同时为零的概率为 $1/3$，而非 $1/9$。
- 独立抛两枚公平硬币。第一枚正面、第二枚正面、两枚结果不同，这三个事件两两独立，
  却不可能同时发生；若相互独立，三者同时发生的概率应为 $1/8$。

## 切比雪夫不等式

对任意正有理数 $\varepsilon$，`chebyshev` 证明

$$
\varepsilon^2\thinspace\mathbb P\bigl(\lvert X-\mathbb E[X]\rvert\ge\varepsilon\bigr)\le\mathrm{Var}(X).
$$

令 $z=X-\mathbb E[X]$。若 $\lvert z\rvert\ge\varepsilon$，则 $z^2\ge\varepsilon^2$；否则事件的指示函数为零。
因此每个结果都满足 $\varepsilon^2\mathbf{1}_{\lbrace\lvert z\rvert\ge\varepsilon\rbrace}\le z^2$。`tail_bound` 证明这个逐点不等式，
`chebyshev` 再乘上每个结果的非负权重并求和。

回到前面的公平硬币。取 $\varepsilon=1/2$，
两个结果到均值的距离都恰为 $1/2$，尾部概率为 $1$，两边都等于 $1/4$。

[Sharpness.lean](../src/Probability/Finite/Sharpness.lean) 证明常数 $1$ 最优。
令 $-1,0,1$ 的概率依次为 $1/4,1/2,1/4$，取 $\varepsilon=1$。尾概率和方差均为 $1/2$，
所以用任何有理数 $c<1$ 将右边改成 $c\mathrm{Var}(X)$ 都会使不等式失效。

## 为什么样本方差除以 $n-1$？

[Sample.lean](../src/Probability/Finite/Sample.lean) 把每次观测表示成同一概率空间上的一个随机变量。
设 $n\ge 1$，各观测有共同均值 $\mu$、共同方差 $v$，且两两不相关。则样本均值 $\bar X$ 满足
$\mathbb E[\bar X]=\mu$、 $\mathrm{Var}(\bar X)=v/n$。仅将同一个观测复制 $n$ 次不能保证方差缩小。

[Bessel.lean](../src/Probability/Finite/Bessel.lean) 先证明逐点恒等式：

$$
\sum_{i=1}^n(X_i-\bar X)^2=\sum_{i=1}^n(X_i-\mu)^2-n(\bar X-\mu)^2.
$$

等式右侧两项的期望分别是 $nv$ 和 $v$。于是当 $n\ge 2$ 时，离差平方和除以 $n-1$ 的期望正好是 $v$。
两次独立抛公平硬币时，除以 $n$ 得到的估计量期望只有 $1/8$，校正后是 $1/4$。

## 蒙特卡洛：样本量够不够？

[MonteCarlo.lean](../src/Probability/Finite/MonteCarlo.lean) 将切比雪夫不等式用于样本均值：

$$
\mathbb P\bigl(\lvert\bar X-\mu\rvert\ge\varepsilon\bigr)\le\frac{v}{n\varepsilon^2},\qquad\varepsilon>0.
$$

假设各次模拟的输出两两独立，均值和方差分别为 $\mu$ 和 $v$，给定可接受的失败概率 $\delta>0$，
则正整数 $n$ 满足 $n\ge v/(\delta\varepsilon^2)$ 就足以把上述概率控制在 $\delta$ 以内。
这是充分条件，不保证样本量最小。测试中取两次独立抛掷、 $\varepsilon=\delta=1/2$，
样本量刚好达到门槛，实际尾概率也恰好为 $1/2$。

这个误差界以模拟输出满足上述条件为前提，不能用来判断随机数生成器是否合格。

[返回主题索引](../README.md)
