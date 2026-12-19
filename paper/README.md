# 伯努利检验功效函数的 Bernstein 系数判据与最小样本量

[阅读论文（PDF）](bernstein.pdf) · [正文源码](main.typ) · [排版设置](layout.typ) · [参考文献](references.bib)

同一个二次函数，用两次观测就能无偏估计，却可能要到第三次观测才能作为检验的拒绝概率。论文从这个例子出发，比较三类规则：允许外部随机化、利用完整有序样本作确定决策、只看成功总数作确定决策。文中的“有序检验”和“计数检验”均不允许外部随机化。

## 对照证明

证明按仓库的数学主题组织。除引理 1 外，下表中的定理均在 [Testing/Realizability.lean](../src/Probability/Testing/Realizability.lean) 中，命名空间为 `Probability.RealValued.Bernoulli.Realizability`。

| 正文位置 | Lean 声明或证明依据 |
|---|---|
| 引理 1：无偏可估性 | [Estimability.lean](../src/Probability/Sufficiency/Estimability.lean) 中的 `estimable_iff` 和 `polynomial_estimable_iff` |
| 式（1）及系数唯一性 | `bernsteinCurve_eq_sum`、`mean_eq_bernsteinCurve_iff` |
| 定理 1：随机化检验 | `exists_valid_mean_eq_bernsteinCurve_iff` |
| 定理 1：有序检验 | `exists_nonrandomized_mean_eq_bernsteinCurve_iff` |
| 定理 1：计数检验 | `exists_count_nonrandomized_mean_eq_bernsteinCurve_iff` |
| 定理 2：计数检验的样本量唯一性 | `count_nonrandomized_two_sample_sizes_constant` |
| 式（6）：二次族的系数及其唯一性 | `bernsteinCurve_scaled_variance`、`bernsteinCurve_eq_scaled_variance_iff` |
| 定理 4：式（4）及相邻样本量的共同上界 | `exists_valid_mean_eq_scaled_variance_iff`、`exists_valid_mean_eq_scaled_variance_adjacent_iff` |

定理 2 的正文证明采用升阶公式，Lean 证明则比较两个样本量下同层的决策。幂基整数条件、任意有限样本量的存在性判据、最小样本量取整、两类非随机化检验的二次族分类及随机停止算例均由正文推导，不属于上表的机器验证范围。

## 复现

以下命令均在仓库根目录运行。首次使用 Lean 时，先按[运行说明](../README.md#运行)获取依赖缓存。仓库锁定 Lean 和 Mathlib 版本；论文排版和绘图不参与 Lean 构建。

```sh
lake build Check.Testing.Realizability
```

[测试文件](../tests/Check/Testing/Realizability.lean)检查一个公开定义和十条公开定理的公理依赖，并核对两次试验和三次试验的三个边界算例。运行 `lake build` 和 `lake test` 可检查整个项目。

### 重排论文

版式参考[《应用概率统计》投稿指南](https://aps.ecnu.edu.cn/submission-guidelines)和[《数学通报》排版要求](https://shxtb.bnu.edu.cn/tgxz/c8ba72666efa4759a692e68e8b168a3d.htm)。正文采用 A4 单栏黑白排版，表格使用三线表，参考文献按引用顺序编号。此处保留独立论文版式，不使用期刊刊头或卷期信息。

两幅矢量图已随文提供，直接编译即可，无需先运行 Python。当前 PDF 使用 Typst 0.15.1、思源宋体和思源黑体排版。若字体不同，换行和分页可能改变。

```sh
typst compile paper/main.typ paper/bernstein.pdf
```

### 重绘插图

[绘图脚本](figures.py)从解析式生成[图 1](figures/coefficients.pdf)和[图 2](figures/threshold.pdf)，不依赖外部数据。重绘会更新这两份图文件，随后需重新编译正文。

```sh
uv run --no-project --with matplotlib==3.11.2 python paper/figures.py
```

脚本用有理数运算检查二至六十阶的系数与门槛、四百等分网格的 399 个内点、99 个跳点，以及表 2 中随机化检验一列的八个取值。上述核算不依赖绘图时的浮点近似。需要另存 SVG 和 600 dpi PNG 时，在命令末尾加 `--export`。
