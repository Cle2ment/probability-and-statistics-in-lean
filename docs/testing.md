# 最强检验与精确区间

## 五次抛掷，怎样把误报概率定在百分之五？

假设硬币正面朝上的概率是 $p$。独立抛五次，记正面次数为 $K$。
要检验 $H_0:p\le 1/2$ 对 $H_1:p>1/2$，正面越多，拒绝原假设的理由就越充分。
但在 $p=1/2$ 时，只看五次正面会错过一部分拒绝机会，四次就拒绝又会误报太多：

| 拒绝规则 | 公平硬币下的拒绝概率 |
|---|---:|
| 只在五次全为正面时拒绝 | $1/32$ |
| 至少四次正面就拒绝 | $6/32$ |
| 五次正面必拒绝，四次正面时以 $3/25$ 的概率拒绝 | $1/20$ |

第三行只在恰有四次正面时随机化。这样的序列有五种，所以拒绝概率为
$(1+5\cdot 3/25)/32=1/20$。[五次抛掷的算例](../tests/Check/Testing/Binomial.lean)
还验证了这条规则的最优性：只要备择参数大于 $1/2$，其他满足同一水平约束的检验都不会有更高的功效。

如果坚持只用观测结果作决定呢？公平硬币抛 $n$ 次，每份有序样本的概率都是 $1/2^n$。
无论怎样选取拒绝域，其概率只能是 $m/2^n$。由于 $5$ 不整除 $2^n$，
[任何固定样本量](../src/Probability/Testing/Randomization.lean)都无法精确达到 $1/20$。
若只要求不超过这个水平，第一行就是可行的规则。

若把问题反过来，预先指定整条功效曲线，最少需要几次观测才能实现它？
[配套论文](../paper/README.md)从两次与三次抛掷的差异出发，按成功次数分层，比较允许随机化、保留样本顺序和只看成功总数三种情形。

## 怎样比较两个检验？

在[有限模型](../src/Probability/Models/Finite.lean)中，记样本 $x$ 在参数 $\theta$ 下的概率为 $f_\theta(x)$。
检验 $\varphi(x)$ 给出看到这份样本后拒绝原假设的概率。若它只取 $0$ 和 $1$，检验就不需要额外的随机性。
[功效函数](../src/Probability/Testing/Basic.lean)为

$$
\beta_\varphi(\theta)=\sum_x f_\theta(x)\varphi(x).
$$

原假设成立时，功效就是第一类错误概率；备择成立时，第二类错误概率是 $1-\beta_\varphi(\theta)$。
水平为 $\alpha$ 的检验要求在每个原假设参数处，拒绝概率都不超过 $\alpha$。

先比较两个指定分布，记质量函数为 $f_0,f_1$。选定非负临界值 $c$ 后，
若 $f_1(x)>cf_0(x)$ 就拒绝，若 $f_1(x)<cf_0(x)$ 就不拒绝，等号处可以随机化。
这样写还能处理 $f_0(x)=0$ 而 $f_1(x)>0$ 的样本：拒绝它不会增加第一类错误概率。

[Neyman–Pearson 引理](../src/Probability/Testing/NeymanPearson.lean)的关键是逐个样本比较。
设 $\varphi$ 为上述检验， $\psi$ 为竞争规则，则

$$
(f_1(x)-cf_0(x))(\varphi(x)-\psi(x))\ge 0.
$$

对所有样本求和，只要 $\psi$ 的第一类错误概率不更大，它的功效就不会超过 $\varphi$。
若功效相同，两条规则必须在严格不等的样本上给出相同答案。若没有平局，最强检验便是唯一的。

[临界值的构造](../src/Probability/Testing/Threshold.lean)只对原假设下有正概率的样本排列似然比。
找到一个临界值，使严格上尾概率不超过 $\alpha$，而包含边界的上尾概率至少为 $\alpha$。
两者之差就是落在临界值上的概率。调节此处的拒绝概率，就能使检验恰好达到给定水平。
[零权重和水平端点算例](../tests/Check/Testing/NeymanPearson.lean)也覆盖了两个假设完全相同的情形。

## 为什么单侧检验能同时最优？

令 $S$ 是取自然数值的统计量。如果 $p\le q$ 且 $S(x)\le S(y)$，单调似然比条件可写为

$$
f_p(y)f_q(x)\le f_p(x)f_q(y).
$$

[配对求和](../src/Probability/Testing/Order.lean)说明，任何关于 $S$ 的递增函数，其期望都随参数单调不减。
因此对上尾检验，只需在原假设的边界 $p_0$ 控制拒绝概率。对每个 $q>p_0$，
同一条规则又满足 Neyman–Pearson 的比较条件。这就是这里证明的
[Karlin–Rubin 定理](../src/Probability/Testing/KarlinRubin.lean)。

[二项模型](../src/Probability/Testing/Binomial.lean)的成功次数满足上述条件，包括参数为零或一的情形。
[精确单侧检验](../src/Probability/Testing/Exact.lean)选择临界次数 $k$ 和随机化概率 $\gamma$，使

$$
\mathbb P_{p_0}(K>k)+\gamma\mathbb P_{p_0}(K=k)=\alpha.
$$

最优性比较允许竞争规则使用完整的观测顺序。改成双侧备择后，结论就可能失效。
[一次抛掷的反例](../src/Probability/Testing/Nonexistence.lean)取 $H_0:p=1/2$ 和 $H_1:p\ne 1/2$。
当 $p=1$ 时应尽量在正面时拒绝，当 $p=0$ 时又应尽量在反面时拒绝。
对任意 $0<\alpha<1$，两项要求不能同时满足，允许随机化也一样。

## 检验反演与精确二项区间

对每个候选参数做一次非随机化检验，记参数 $\theta$ 对应的拒绝域为 $R_\theta$，把没有被拒绝的参数收进 $C(X)$。
[检验反演](../src/Probability/Confidence/Inversion.lean)直接给出

$$
\mathbb P_\theta(\theta\in C(X))=1-\mathbb P_\theta(X\in R_\theta).
$$

观察到 $k$ 次成功后，[Clopper–Pearson 区间](../src/Probability/Confidence/ClopperPearson.lean)
保留所有同时满足以下两个条件的 $p\in[0,1]$：

$$
\mathbb P_p(K\le k)\ge\alpha/2,\qquad \mathbb P_p(K\ge k)\ge\alpha/2.
$$

两个尾概率都包含观测值。每一侧误拒真参数的概率至多为 $\alpha/2$，所以覆盖率至少为 $1-\alpha$。
这里的“精确”指有限样本保证，不表示覆盖率总是等于名义值。例如只抛一次公平硬币，
取 $\alpha=1/2$，无论正反面，区间都包含 $1/2$，实际覆盖率为 $1$。

随着参数增大，下尾概率不会增大，上尾概率不会减小，而且二者都是连续函数。
[端点证明](../src/Probability/Confidence/Endpoints.lean)说明，当 $0\le k\le n$ 且 $0\le\alpha\le 1$ 时，
这些条件给出非空闭区间。零成功时只需 $(1-p)^n\ge\alpha/2$；全成功时只需 $p^n\ge\alpha/2$。
例如五次全为正面，取 $\alpha=1/20$，区间下端点是 $(1/40)^{1/5}$。数据仍然容许小于一的成功概率。
[没有观测时](../tests/Check/Confidence/Endpoints.lean)，区间就是整个 $[0,1]$。

[返回主题索引](../README.md)
