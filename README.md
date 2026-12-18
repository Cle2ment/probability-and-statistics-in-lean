# 概率论与数理统计 · Lean 证明

在新开的 PowerShell 中进入本目录，运行：

```powershell
lake build
lake env lean tests/Check.lean
```

第一条命令检查通用定理，第二条检查具体反例并列出定理依赖的公理。
若在另一台 Windows 机器上复现，先运行 `scoop install main/elan`，
再打开新终端。elan 按 `lean-toolchain` 选择版本。构建目录是 `.lake/`。

## 从一个容易写错的等式开始

两个随机变量相加时，和的方差还取决于它们的协方差：

```text
D(X + Y) = D(X) + D(Y) + 2 Cov(X,Y).
```

[src/Probability.lean](src/Probability.lean) 用有限个带权结果表示分布，权重非负且总和为 1。
权重和随机变量都取有理数，因此没有浮点舍入。证明对任意长度的表成立，
不涵盖一般实值连续分布。

1. `mean_add` 用列表归纳证明期望的可加性。
2. `variance_add` 先把和的均值拆开，再逐项展开中心化后的平方。
3. `variance_add_of_uncorrelated` 只在协方差为零时消去交叉项，不需要独立性。

[tests/Check.lean](tests/Check.lean) 取一次公平抛硬币的正面指示变量 X，令 Y = X。
此时 D(X) = 1/4，D(X + X) = 1，而 D(X) + D(X) = 1/2。
第三个 `example` 证明这两者不等。把它的 `≠` 临时改成 `=`，
重跑第二条命令即可看到 Lean 拒绝错误命题；试完请改回。

## 切比雪夫不等式

对任意正有理数 ε，`chebyshev` 证明

```text
ε² · P(|X − E X| ≥ ε) ≤ D(X).
```

令 z = X − E X。若 |z| ≥ ε，则 z² ≥ ε²；否则事件的指示函数为 0。
因此每个结果都满足 ε² · 1{|z| ≥ ε} ≤ z²。`tail_bound` 证明这个逐点不等式，
`chebyshev` 再乘上每个结果的非负权重并求和。

最后一个 `example` 检验边界：同一枚硬币取 ε = 1/2，
两个结果到均值的距离都恰为 1/2，尾部概率为 1，两边都等于 1/4。

## 版权与许可

Copyright (C) 2026 Cle2ment

本项目采用 [WTFPL v2](LICENSE) 许可证。
