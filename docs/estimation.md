# 伯努利估计与平方损失

## 伯努利参数估计

独立重复试验 $n$ 次，每次成功记为 $1$，失败记为 $0$，成功概率为 $p$。若观察到 $k$ 次成功，
在 $n>0$ 时，矩估计和极大似然估计给出同一个答案：成功频率 $q=k/n$。

### 为什么是 $k/n$？

**矩估计。** [Estimation.lean](../src/Probability/Bernoulli/Estimation.lean) 从成功事件的概率出发，
利用取值为 $0$ 或 $1$ 的变量就是该事件的指示函数，证明 $\mathbb E[X]=p$。令总体一阶矩等于样本均值，
解这个方程，得到 $p=q$。

**极大似然估计。** [Likelihood.lean](../src/Probability/Bernoulli/Likelihood.lean)
先用相互独立性推导指定有序样本的概率。把样本固定，让候选参数 $t$ 在 $[0,1]$ 上变化：

$$
L(t)=t^k(1-t)^{n-k}.
$$

当 $0<k<n$ 时，两个比值 $t/q$ 和 $(1-t)/(1-q)$ 以 $q$ 和 $1-q$ 为权重的算术平均恰为 $1$。
若 $t\ne q$，两比值不同，严格加权算术–几何平均不等式给出 $L(t)/L(q)<1$。
若 $k=0$ 或 $k=n$，分别在端点 $0$ 或 $1$ 唯一取得最大值。空样本的似然恒为 $1$，没有唯一解。

例如，指定序列 $(1,0,1)$ 的似然为 $t^2(1-t)$，唯一极大点是 $2/3$。
若只记录「三次中两次成功」，则概率是 $3t^2(1-t)$。多出的组合系数不改变极大点。

### 估计量的性质

记随机的成功频率为 $Q_n$。假设各次观测同分布，成功概率为 $p$。每次观测只取 $0$ 或 $1$，因此平方可积。

| 结论 | 额外条件 |
|---|---|
| $\mathbb E[Q_n]=p$ | $n>0$，无需独立 |
| $\mathrm{Var}(Q_n)=p(1-p)/n$ | $n>0$，两两独立 |
| $Q_n\xrightarrow{\mathrm{a.s.}}p$ | 两两独立 |
| $\sqrt n(Q_n-p)\xrightarrow{d}\mathcal N(0,p(1-p))$ | 相互独立 |
| $\frac{\sqrt n(Q_n-p)}{\sqrt{p(1-p)}}\xrightarrow{d}\mathcal N(0,1)$ | 相互独立且 $0<p<1$ |

[验证用例](../tests/Check/Bernoulli.lean) 检查了一阶矩方程与似然极大条件的等价性，以及 $p=1$ 时的退化极限。
极大似然回答的是哪一个参数最能解释已经看到的数据。要比较估计量的方差，还得考虑其他可能出现的样本。

## 成功频率的最优性

独立抛两次公平硬币。只用第一次的正面指示变量估计正面概率，估计仍然无偏，但方差为 $1/4$。
用两次的正面频率，方差降到 $1/8$。还能做得更好吗？

[有序样本模型](../src/Probability/Bernoulli/Experiment.lean) 允许估计量 $T$ 使用全部 $n$ 次试验的结果和顺序。
每份布尔序列 $x$ 的概率沿用上一节的似然，所有序列的概率之和为 $1$。
这里的无偏性要求**同一个** $T$ 对每个 $0<p<1$ 都满足 $\mathbb E_p[T]=p$。
如果只要求在 $p=1/2$ 时正确，常量 $1/2$ 的方差就是零，下面的下界便不成立。

### 从似然导数到 Fisher 信息量

记 $K$ 为成功次数， $Q_n=K/n$。[得分函数](../src/Probability/Efficiency/Score.lean) 是对数似然的导数：

$$
U_p(x)=\frac{d}{dp}\log L_x(p)=\frac{K(x)-np}{p(1-p)}.
$$

[信息量证明](../src/Probability/Efficiency/FisherInformation.lean) 对有限求和逐项求导。
对总概率 $1$ 求导得到 $\mathbb E_p[U_p]=0$。对无偏性等式求导得到 $\mathbb E_p[(T-p)U_p]=1$。
成功频率满足 $Q_n-p=p(1-p)U_p/n$，代入即得 $I_n(p)=\mathbb E_p[U_p^2]=n/(p(1-p))$。

### 方差下界和取等条件

[CramerRao.lean](../src/Probability/Efficiency/CramerRao.lean) 对 $n\ge 1$、 $0<p<1$ 证明了精确等式：

$$
\mathrm{Var}_p(T)-\frac{p(1-p)}n=\mathbb E_p\bigl[(T-Q_n)^2\bigr]\ge 0.
$$

因此 $\mathrm{Var}_p(T)\ge 1/I_n(p)$。成功频率达到下界，且每份有序样本的概率都严格为正。
只要在一个内部参数处取等， $T$ 就必须在每份样本上与成功频率完全一致。

这是伯努利模型的有限样本结论，不需要令 $n\to\infty$，也不比较有偏估计量。
[验证用例](../tests/Check/Efficiency.lean) 包括空样本、两次抛掷只看第一次、 $100$ 次公平抛掷的方差下界 $1/400$，
以及只在一点无偏的反例。

## 平方损失下的极小极大估计

只抛一次硬币。成功频率只能取 $0$ 或 $1$。如果把这两个答案分别改成 $1/4$ 和 $3/4$，会怎样？

- 当 $p=1/2$ 时，均方误差从 $1/4$ 降到 $1/16$。
- 当 $p=0$ 或 $p=1$ 时，成功频率原本完全准确，改动后均方误差反而升到 $1/16$。

这种改法牺牲了两端的准确性，换来更小的最坏风险。允许估计量有偏后，比较的是平方损失风险
$R(p,T)=\mathbb E_p[(T-p)^2]$，其中既包括方差，也包括偏差的平方。

### 怎样让风险与参数无关？

设 $n\ge 1$， $K$ 为成功次数。[Risk.lean](../src/Probability/Decision/Risk.lean)
将成功频率向 $1/2$ 收缩，得到估计量

$$
\widetilde p=\frac{K+\sqrt n/2}{n+\sqrt n}
=\frac{\sqrt n}{\sqrt n+1}Q_n+\frac{1}{\sqrt n+1}\cdot\frac12.
$$

把频率的方差和收缩引入的偏差代入，得到

$$
R(p,\widetilde p)
=\frac{p(1-p)+(p-1/2)^2}{(\sqrt n+1)^2}
=\frac{1}{4(\sqrt n+1)^2}.
$$

风险在整个 $[0,1]$ 上都相同。还有没有别的规则，能把最坏风险压得更低？

### 为什么没有更低的最坏风险？

取对称先验 $p\sim\mathrm{Beta}(a,a)$，其中 $a>0$。记 $B_a(T)$ 为按这个先验平均的风险，
$w_a(x)$ 为观测到有序样本 $x$ 的边际概率。[BetaPrior.lean](../src/Probability/Decision/BetaPrior.lean)
证明每个 $w_a(x)>0$，并计算出后验均值 $m_a(x)=(K(x)+a)/(n+2a)$。
[BayesRisk.lean](../src/Probability/Decision/BayesRisk.lean) 逐份样本展开平方，得到

$$
B_a(T)-B_a(m_a)=\sum_{x\in\lbrace0,1\rbrace^n}w_a(x)\bigl(T(x)-m_a(x)\bigr)^2\ge 0.
$$

选取 $a=\sqrt n/2$，后验均值恰好就是 $\widetilde p$。由于平均风险不会超过最坏风险，

$$
\sup_{p\in[0,1]}R(p,T)\ge B_a(T)\ge B_a(\widetilde p)
=\frac{1}{4(\sqrt n+1)^2}.
$$

[Minimax.lean](../src/Probability/Decision/Minimax.lean) 证明收缩估计达到这个下界：

$$
\inf_{T:\lbrace0,1\rbrace^n\to\mathbb R}\ \sup_{p\in[0,1]} R(p,T)
=\frac{1}{4(\sqrt n+1)^2}.
$$

若另一个估计量也达到下界，上面的平均风险差就必须为零。每项权重都严格为正，
因此它在每份样本上的输出都与 $\widetilde p$ 相同。这证明了极小极大估计的唯一性，无需假设无偏。

相比之下，成功频率的最坏风险为 $1/(4n)$，在 $p=1/2$ 处达到。
[验证用例](../tests/Check/Decision.lean) 中， $n=100$ 时收缩将最坏风险从 $1/400$ 降至 $1/484$。
空样本不适用上述收缩公式。

[返回主题索引](../README.md)
