# 常见分布

## 等多久才会成功？

独立重复试验，每次成功的概率为 $p$，记首次成功前的失败次数为 $N$。
第一次就成功时， $N=0$。对于 $0<p\le 1$，[几何分布](../src/Probability/Distributions/Geometric.lean)的右尾为

$$
\mathbb P(N\ge k)=(1-p)^k.
$$

把指数拆开，就有 $\mathbb P(N\ge m+n)=\mathbb P(N\ge m)\mathbb P(N\ge n)$。
若 $p=1$，一次失败都不会出现，不能再以“已经失败一次”为条件作除法。
[公平硬币算例](../tests/Check/Distributions/Geometric.lean)中，首次正面前至少出现三次反面的概率为 $1/8$。

连续时间下，令等待时间 $T$ 服从速率为 $r>0$ 的[指数分布](../src/Probability/Distributions/Exponential.lean)。
对于 $s,t\ge0$，生存概率为 $\mathbb P(T>t)=e^{-rt}$，从而

$$
\mathbb P(T>s+t\mid T>s)=\frac{e^{-r(s+t)}}{e^{-rs}}=e^{-rt}.
$$

例如速率为 $2$ 时，已经等了三个时间单位还没等到，再等超过一个单位的概率仍是 $e^{-2}$。
[等待时间算例](../tests/Check/Distributions/Exponential.lean)也检查了从零开始等待的情形。

## 给定时间内会出现多少次？

假设这段时间内的计数 $N$ 服从参数为 $\lambda\ge0$ 的[泊松分布](../src/Probability/Distributions/Poisson.lean)。
把每个正整数的概率乘以该整数，阶乘就少一项：

$$
(k+1)\mathbb P(N=k+1)=\lambda\mathbb P(N=k).
$$

从 $k=0$ 开始求和，右边等于 $\lambda$。左边的各项非负，级数收敛也就证明了可积性，
于是 $\mathbb E[N]=\lambda$。推导没有除以 $\lambda$，所以[强度为零](../tests/Check/Distributions/Poisson.lean)时也成立。

## 如何把阈值换成概率？

在 $a<b$ 时，把区间 $[a,b]$ 上的长度归一化，就得到[连续均匀分布](../src/Probability/Distributions/Uniform.lean)。
分布函数等于阈值左侧所占的长度比例：

$$
F(x)=\frac{\max(\min(b,x)-a,0)}{b-a}.
$$

以 $[2,6]$ 为例，阈值取 $3$ 得到 $1/4$。
[边界算例](../tests/Check/Distributions/Uniform.lean)验证了阈值在区间外时，公式依然给出 $0$ 或 $1$。

若 $X$ 服从均值为 $m$、方差为 $v>0$ 的[正态分布](../src/Probability/Distributions/Normal.lean)，
先减去均值，再除以标准差，得到标准正态变量。用 $\Phi$ 记它的分布函数，则

$$
\mathbb P(X\le x)=\Phi\left(\frac{x-m}{\sqrt v}\right).
$$

方差为零时不能这样标准化，分布集中于均值一点。
[正态分布算例](../tests/Check/Distributions/Normal.lean)分别检查了方差为 $4$ 和 $0$ 的情形。

[返回主题索引](../README.md)
