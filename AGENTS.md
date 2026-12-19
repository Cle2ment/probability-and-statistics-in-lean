# Lean 证明维护指南

## 证明与示例

- 通用定义和定理放在 `src/`，具体算例、反例和公理检查放在 `tests/`。新增证明模块时，确保 `src/Probability.lean` 直接或间接导入它。
- 区分两个模型：有限离散计算使用有理数，一般概率空间使用 `Probability.RealValued` 和 Mathlib。实值方差结论显式要求平方可积；不要用实值方差有限替代该条件。
- 保留待证命题的强度。若发现反例，先说明缺失的条件，不要为通过构建而弱化结论。提交的证明不得使用 `sorry`、`admit` 或自设公理。
- 文档和注释用中文，直接解释数学定义和证明思路。示例应能在仓库内独立复现，不引用本机路径、私人资料或机构信息。
- Markdown 文档中的公式用 LaTeX，行内用 `$...$`，独立公式用单独成行的 `$$` 包围。Lean 代码和终端命令保留原样。

## 验证

首次构建按 README 的运行说明获取 Mathlib 缓存。日常在仓库根目录依次运行：

```sh
lake build
lake env lean tests/Check.lean
```

默认构建不执行第二条命令。新增公开定理时，在 `tests/Check.lean` 中加入 `#print axioms`，核对输出中没有 `sorryAx` 或未解释的新公理。涉及不等式时，优先补充取等或边界用例。

提交前检查差异，按独立变更拆分提交。保留 `lean-toolchain` 和 `lake-manifest.json`，排除 `.lake/` 及编译产物。
