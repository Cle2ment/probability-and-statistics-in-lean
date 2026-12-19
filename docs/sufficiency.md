# 充分性与无偏估计

## 有限样本下的无偏可估性

想估计 $p^2$，抛一次硬币够吗？无论给正反面各指定什么实数，估计量的期望都是
$p$ 的一次函数或常数，不可能恒等于 $p^2$。抛两次则很简单：仅在两次都成功时取 $1$，否则取 $0$。
更一般地，给定目标 $g(p)$ 和 $n$ 次独立试验，什么时候存在无偏估计？如果存在，哪一个方差最小？

### 观测顺序能帮忙吗？

[二项计数](../src/Probability/Bernoulli/Binomial.lean) 将有序样本按成功次数 $K$ 分组。
恰有 $k$ 次成功的样本对应从 $n$ 个位置中选出 $k$ 个位置，每份样本的概率相同。因此

$$
\mathbb P_p(K=k)=\binom nk p^k(1-p)^{n-k}.
$$

若 $0<p<1$ 且 $K(x)=k$，[条件概率](../src/Probability/Sufficiency/Conditional.lean) 满足

$$
\mathbb P_p(X=x\mid K=k)=\frac{1}{\binom nk}.
$$

这个条件分布不依赖 $p$，所以 $K$ 是充分统计量。把任意规则 $T$ 在同一组内的输出取算术平均，
得到不依赖未知参数的规则 $T^{\ast}$。例如，两次试验中只看第一次，对 $(1,0)$ 和 $(0,1)$ 分别报出
$1$ 和 $0$；分组后两者都报出 $1/2$。

[Rao–Blackwell 分解](../src/Probability/Sufficiency/RaoBlackwell.lean) 证明分组前后期望不变。
对任意实数中心 $c$，平方损失的差额恰好是

$$
\mathbb E_p[(T-c)^2]-\mathbb E_p[(T^{\ast}-c)^2]=\mathbb E_p[(T-T^{\ast})^2].
$$

取 $c=p$ 得到风险差额，取 $c=\mathbb E_p[T]$ 得到方差差额。
两者在 $[0,1]$ 上均非负，不要求无偏。对内部参数，若同组内有两份样本的输出不同，改进就严格为正。
端点处有些组的概率为零，不能据此推断逐点相等。

### 为什么最优无偏估计唯一？

假设 $\mathbb E_p[h(K)]=0$ 对每个 $0<p<1$ 都成立。令 $t=p/(1-p)$，约去公共因子，得到

$$
\sum_{k=0}^n \binom nk h(k)t^k=0,\qquad t>0.
$$

[完备性证明](../src/Probability/Sufficiency/Completeness.lean) 利用多项式在无穷多个点为零就恒为零，
逐项推出 $h(k)=0$，其中 $0\le k\le n$。这只约束能观测到的次数。

任取两个对 $g(p)$ 无偏的规则，分组后它们的差满足上述条件，因而给出同一个估计量。
结合方差差额，[Lehmann–Scheffé 定理](../src/Probability/Sufficiency/LehmannScheffe.lean)
说明它是唯一的一致最小方差无偏估计量（UMVU）。这里比较的是完整有序样本上的所有无偏规则。

### 哪些目标可以无偏估计？

[可估性定理](../src/Probability/Sufficiency/Estimability.lean) 给出了充要条件：

> 固定样本量 $n$。存在对所有 $0<p<1$ 都无偏的估计量，当且仅当目标在这个区间上
> 与一个次数不超过 $n$ 的实多项式相同。区间外的取值无关。

必要性来自每份样本的概率都是次数至多为 $n$ 的多项式。反过来，
[阶乘矩恒等式](../src/Probability/Bernoulli/FactorialMoment.lean) 为每个 $0\le r\le n$ 构造出
$p^r$ 的无偏估计量。按多项式系数线性组合，便得到相应目标的唯一 UMVU 估计量：

$$
g(p)=\sum_{r=0}^n a_rp^r
\quad\Longrightarrow\quad
\widehat g(K)=\sum_{r=0}^n a_r\frac{\binom Kr}{\binom nr}.
$$

[具体估计量](../src/Probability/Sufficiency/Examples.lean) 包括：

| 目标 | 唯一 UMVU 估计量 | 样本量 |
|---|---|---|
| $p$ | $K/n$ | $n\ge 1$ |
| $p^2$ | $\frac{K(K-1)}{n(n-1)}$ | $n\ge 2$ |
| $p(1-p)$ | $\frac{K(n-K)}{n(n-1)}$ | $n\ge 2$ |

所以 $p^n$ 可以无偏估计， $p^{n+1}$ 则不行。更强的是， $\sqrt p$、 $\log p$ 和 $e^p$
在任何固定有限样本量下都[不存在无偏估计量](../src/Probability/Sufficiency/NonEstimable.lean)。
[非多项式证明](../src/Probability/Sufficiency/NonPolynomial.lean) 分别使用平方后的次数矛盾、
对数的导数和指数函数等于自身导数的性质。这个结论不排除有偏估计，也不涉及随机停止的试验。

分组测试：[条件化与严格改进](../tests/Check/Sufficiency/Conditional.lean)、
[最优性与唯一性](../tests/Check/Sufficiency/Optimality.lean)、
[空样本与不可估反例](../tests/Check/Sufficiency/Estimability.lean)。

## 一般有限模型与多类别分布

[一般有限模型](../src/Probability/Models/Finite.lean) 只要求样本空间有限、每个参数下的权重非负且总和为 $1$。
参数空间可以是无限集，不同参数也可以给不同样本赋零概率。

给定一组需要相同输出的样本对，称满足这些等式的规则为分组规则。
若每个估计量 $T$ 都有一个不依赖参数的分组规则 $U$，对所有分组规则 $f$ 和所有参数 $\theta$ 满足

$$
\mathbb E_\theta[(T-U)f]=0,
$$

那么[分组规则的期望和风险](../src/Probability/Sufficiency/FiniteModel.lean)仍满足前面的等式。若全体期望还能唯一确定分组规则，则任意无偏的分组规则
都在每个参数处达到最小方差。这里用的是逐点完备性，不能从某个参数处的零概率事件直接推出逐点相等。

[多类别分布](../src/Probability/Sufficiency/CategoricalPair.lean) 允许一次观测有两种以上的结果。
从任意有限类别集上的同一分布独立抽取两次，要求交换观测次序时输出不变。对应的分组平均是

$$
U(a,b)=\frac{T(a,b)+T(b,a)}{2}.
$$

为什么这个分组完备？参数遍历**所有**类别概率向量。先取集中在一个类别上的分布，就能确定所有对角项。
再取任意两类各占一半的分布，扣除已知的对角项后，就能确定这两类对应的非对角项。

[三类别算例](../tests/Check/Sufficiency/FiniteModel.lean) 用第一次观测是否属于指定类别来估计它的概率。
分组后得到该类别在两次观测中出现的频率。如果要求估计量对每个概率向量都无偏，这个频率的方差最小。

[返回主题索引](../README.md)
