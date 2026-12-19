# 条件概率与条件期望

## 两个方向的条件概率

[有限分组算例](../tests/Check/Conditioning/Events.lean)有四个结果，权重和得分如下：

| 结果 | 概率 | 分组 | 得分 | 事件 $A$ 发生 |
|---|---:|---:|---:|---|
| 0 | $1/4$ | 0 | 0 | 否 |
| 1 | $1/4$ | 0 | 2 | 是 |
| 2 | $1/2$ | 1 | 4 | 是 |
| 3 | $0$ | 2 | 8 | 否 |

如果只知道结果属于组 0，事件 $A$ 发生的概率是 $1/2$。反过来，已知 $A$ 发生，
结果属于组 0 的概率是多少？这时只剩结果 1 和 2，它们的概率之比为 $1:2$，答案是 $1/3$。

记组别为 $G$。先用全概率公式计算 $\mathbb P(A)$，再用贝叶斯公式反推组别：

$$
\mathbb P(A)=\sum_i\mathbb P(G=i)\mathbb P(A\mid G=i)=\frac34,
$$

$$
\mathbb P(G=0\mid A)=\frac{\mathbb P(G=0)\mathbb P(A\mid G=0)}{\mathbb P(A)}=\frac13.
$$

[事件与分组](../src/Probability/Conditioning/Events.lean)用有理数计算。
条件事件概率为零时，程序约定条件概率和条件均值返回零。这样空组对加权和的贡献仍是零，
但不能把这些返回值当成概率分布。贝叶斯反演明确要求分母非零。

## 知道组别后，怎样估计得分？

先在每一组内按权重求平均，再把这个平均数赋给组内的每个结果，就得到条件期望。
表中两个有正概率的组，平均得分分别是 $1$ 和 $4$。它们各占一半，故总平均是 $5/2$。
如果把几个小组合成大组，先求小组均值再按概率加权，与直接求大组均值相同。

在[一般概率空间](../src/Probability/Conditioning/Expectation.lean)上，已知信息由一个子 $\sigma$ 代数表示。
对于可积的 $X$，条件期望在每个已知事件上的积分都与原变量相等。
若 $\mathcal G\subseteq\mathcal H$，先按较细的信息求条件期望再按较粗的信息求一次，几乎处处有

$$
\mathbb E[\mathbb E[X\mid\mathcal H]\mid\mathcal G]=\mathbb E[X\mid\mathcal G].
$$

## 总方差来自哪里？

[另一组算例](../tests/Check/Conditioning/Variance.lean)把四个等概率得分分成两组：
第一组为 $0,2$，第二组为 $4,6$。两组内部的方差都是 $1$，两个组均值 $1,5$ 的方差是 $4$。
合在一起，四个得分的方差是 $5$。

[全方差公式](../src/Probability/Conditioning/Variance.lean)把这个计算推广到平方可积的随机变量：

$$
\mathrm{Var}(X)=\mathbb E[\mathrm{Var}(X\mid\mathcal G)]+\mathrm{Var}(\mathbb E[X\mid\mathcal G]).
$$

若已知信息足以确定 $X$，组内方差几乎处处为零。若完全没有信息，条件均值是常数，第二项为零。

[返回主题索引](../README.md)
