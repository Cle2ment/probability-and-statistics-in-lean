# 概率论与数理统计 · Lean 证明

独立抛五次硬币，怎样把误报概率恰好控制在百分之五？如果五次都是正面，能否断定硬币一定会正面朝上？
[最强检验与精确区间](docs/testing.md)从这两个问题出发，给出检验规则和置信区间，并说明有限样本能保证什么。

这里的证明用 Lean 4 编写。有限离散算例用有理数精确计算；比较估计量和检验时，
用[有限统计模型](src/Probability/Models/Finite.lean)表示一族随参数变化的概率分布。
一般概率空间上的结论使用 Mathlib 的测度和积分。

## 按主题查找

| 主题与推导 | 证明 | 算例、反例与公理检查 |
|---|---|---|
| [有限概率、方差与抽样](docs/finite.md) | [Finite](src/Probability/Finite/) | [Check.Finite](tests/Check/Finite.lean) |
| [条件概率与条件期望](docs/conditioning.md) | [Conditioning](src/Probability/Conditioning/) | [Check.Conditioning](tests/Check/Conditioning.lean) |
| [常见分布](docs/distributions.md) | [Distributions](src/Probability/Distributions/) | [Check.Distributions](tests/Check/Distributions.lean) |
| [联合分布与随机变量变换](docs/multivariate.md) | [Multivariate](src/Probability/Multivariate/) | [Check.Multivariate](tests/Check/Multivariate.lean) |
| [大数定律与中心极限定理](docs/inference.md) | [Limits](src/Probability/Limits/) | [Check.Limits](tests/Check/Limits.lean) |
| [渐近置信区间与双侧均值检验](docs/inference.md#总体方差未知时的统计推断) | [Inference](src/Probability/Inference/) | [Check.Inference](tests/Check/Inference.lean) |
| [伯努利参数估计](docs/estimation.md) | [Bernoulli](src/Probability/Bernoulli/) | [Check.Bernoulli](tests/Check/Bernoulli.lean) |
| [Fisher 信息量与方差下界](docs/estimation.md#成功频率的最优性) | [Efficiency](src/Probability/Efficiency/) | [Check.Efficiency](tests/Check/Efficiency.lean) |
| [贝叶斯风险与极小极大估计](docs/estimation.md#平方损失下的极小极大估计) | [Decision](src/Probability/Decision/) | [Check.Decision](tests/Check/Decision.lean) |
| [充分性、完备性与无偏可估性](docs/sufficiency.md) | [Sufficiency](src/Probability/Sufficiency/) | [Check.Sufficiency](tests/Check/Sufficiency.lean) |
| [最强检验与单侧二项检验](docs/testing.md) | [Testing](src/Probability/Testing/) | [Check.Testing](tests/Check/Testing.lean) |
| [功效函数的可实现性与最小样本量](paper/README.md) | [Realizability](src/Probability/Testing/Realizability.lean) | [边界算例与公理检查](tests/Check/Testing/Realizability.lean) |
| [检验反演与精确二项区间](docs/testing.md#检验反演与精确二项区间) | [Confidence](src/Probability/Confidence/) | [Check.Confidence](tests/Check/Confidence.lean) |

用 `import Probability` 导入[全部证明](src/Probability.lean)，也可以只导入一个主题，例如 `import Probability.Testing`。
[测试总入口](tests/Check.lean)汇总各主题的检查。

## 论文选读

抛三次硬币，正反面都出现的概率是多少？只抛两次就能无偏估计这个概率，却不能让检验恰好以这个概率拒绝原假设。
《伯努利检验功效函数的 Bernstein 系数判据与最小样本量》从这个例子出发，比较三类检验所需的最小样本量。

| 第 1 页 · 两次与三次抛掷的系数对比 | 第 4 页 · 最小样本量的推导与阶梯图 |
|:---:|:---:|
| [![论文第 1 页：同一条二次曲线的二阶系数越过 1，三阶系数均不超过 1](paper/preview/page-1.png)](paper/preview/page-1.png) | [![论文第 4 页：定理 4 给出最小样本量公式，阶梯图标出各区间的开闭端点](paper/preview/page-4.png)](paper/preview/page-4.png) |

点击上图可放大查看。也可以[阅读全文（PDF）](paper/bernstein.pdf)，或按[定理对照表](paper/README.md#对照证明)查找 Lean 证明。

## 运行

在 Windows 上可用 `scoop install main/elan` 安装工具链管理器，再打开新终端。
首次构建时，在仓库根目录下载所需模块及其依赖的预编译缓存：

```powershell
$env:MATHLIB_CACHE_DIR = Join-Path $PWD ".lake/mathlib-cache"
lake exe cache get Mathlib.Probability.Moments.Variance Mathlib.Probability.StrongLaw Mathlib.MeasureTheory.Function.ConvergenceInMeasure Mathlib.Analysis.SpecificLimits.Basic Mathlib.Probability.CentralLimitTheorem Mathlib.Analysis.SpecialFunctions.Log.Deriv Mathlib.Probability.Distributions.Beta
lake exe cache get Mathlib.Probability.CondVar Mathlib.Probability.Distributions.Poisson.Basic Mathlib.Probability.Distributions.Geometric Mathlib.Probability.Distributions.Uniform Mathlib.Probability.Distributions.Exponential
```

日常验证：

```powershell
lake build
lake test
```

`lake build` 只构建证明库。`lake test` 会编译所有测试，核对算例并列出定理依赖的公理。
单独验证一个主题时，运行对应的测试目标，例如 `lake build Check.Decision`。
修改测试后要重新构建对应的目标。直接运行 `lake env lean tests/Check.lean` 不会重编译导入的测试文件。

`lean-toolchain` 和 `lake-manifest.json` 固定工具链和依赖版本。
若只需清理本项目的构建产物，使用 `lake clean probability-and-statistics`，避免清除依赖的预编译文件。

## 版权与许可

Copyright (C) 2026 Cle2ment

本项目采用 [WTFPL v2](LICENSE) 许可证。
