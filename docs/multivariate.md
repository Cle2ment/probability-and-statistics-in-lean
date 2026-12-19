# 联合分布与随机变量变换

## 两个边缘分布能确定联合分布吗？

两枚公平硬币各自出现正面的概率都是 $1/2$。若独立抛掷，同时出现正面的概率是 $1/4$；
若第二个记录只是第一个记录的副本，同时出现正面的概率就是 $1/2$。两种记录方式给出相同的边缘分布，却有不同的联合分布。

[联合分布](../src/Probability/Multivariate/JointLaw.lean)记录两个条件同时成立的概率。记它为 $\mu_{X,Y}$，
则对任意可测矩形有

$$
\mu_{X,Y}(A\times B)=\mathbb P(X\in A,\ Y\in B).
$$

投影到单个坐标就得到边缘分布。反过来，联合分布等于两个边缘分布的乘积，当且仅当两个变量独立。
对更多坐标也可以选取、重排或重复某些坐标。[坐标算例](../tests/Check/Multivariate/JointLaw.lean)
把同一个坐标取了两次，得到两个分量总是相等的向量。

## 先变换还是先求分布？

设 $T$ 是可测变换。要求 $T(X,Y)$ 落入集合 $B$ 的概率，只需在原联合分布下计算原像 $T^{-1}(B)$ 的概率。
[变换公式](../src/Probability/Multivariate/Transform.lean)还给出两种写法下可积性的等价关系。
例如[先取差再平方](../tests/Check/Multivariate/Transform.lean)，可以直接在原坐标上算期望。对于可积的复合函数，有

$$
\mathbb E[f(T(X,Y))]=\int f(T(x,y))\mathrm d\mu_{X,Y}(x,y).
$$

从单位正方形内均匀取点 $(U,V)$，将第一坐标平方，第二坐标加倍。
当 $0\le s\le1$ 且 $0\le t\le2$ 时，事件 $U^2\le s$ 且 $2V\le t$ 的原像是一个矩形，
边长分别为 $\sqrt s$ 和 $t/2$。因此

$$
\mathbb P(U^2\le s,\ 2V\le t)=\sqrt s\cdot t/2.
$$

[原像证明](../src/Probability/Multivariate/ContinuousTransform.lean)直接计算面积，无需求逆变换的导数。
取 $s=1/4$ 和 $t=1$ 时，[矩形概率](../tests/Check/Multivariate/ContinuousTransform.lean)为 $1/4$。
若 $s=0$，矩形退化成线段，概率为零。

## 独立和与卷积

取 $T(x,y)=x+y$。若 $X,Y$ 独立，联合分布可以分解。
固定第一个坐标 $x$ 时，第二个坐标必须落在平移后的集合中。
对每个截面的概率再取平均，就得到[卷积公式](../src/Probability/Multivariate/Convolution.lean)：

$$
\mathbb P(X+Y\in B)=\int \mathbb P(x+Y\in B)\mathrm d\mu_X(x).
$$

这条公式不要求密度存在。例如给常量 $2$ 加上常量 $3$，
[点质量](../tests/Check/Multivariate/Convolution.lean)就从 $2$ 移到 $5$。

## 线性组合的方差

对有限个平方可积的实值随机变量，[协方差的双线性](../src/Probability/Multivariate/Covariance.lean)给出

$$
\mathrm{Var}\left(\sum_i a_i X_i\right)=\sum_i\sum_j a_i a_j\mathrm{Cov}(X_i,X_j).
$$

两两不相关时，只剩下对角线上的项。若把同一个变量分别乘以 $1$ 和 $-1$ 再相加，
结果恒为零；[抵消算例](../tests/Check/Multivariate/Covariance.lean)说明忽略交叉项为什么会算错。

[返回主题索引](../README.md)
