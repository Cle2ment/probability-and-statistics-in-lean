# Lean 证明维护指南

## 模块与测试

- 新增内容先按 README 的主题表选归属。证明放在 `src/Probability/<主题>/`，算例、反例和公理检查放在 `tests/Check/<主题>.lean`。按数学职责划分，不按开发阶段编号。
- `src/Probability.lean`、`tests/Check.lean` 只导入各自的主题入口。新证明接入 `src/Probability/<主题>.lean`；证明之间直接导入所需模块，避免反向依赖总入口。
- 一个测试文件涉及多个独立主题时，拆到 `tests/Check/<主题>/`，原文件只汇总导入。新增主题时同步接入两侧总入口并更新 README 链接。

## 证明与示例

- 区分两个模型：有限离散计算使用有理数，一般概率空间使用 `Probability.RealValued` 和 Mathlib。实值方差结论显式要求平方可积；不要用实值方差有限替代该条件。
- 保留待证命题的强度。若发现反例，先说明缺失的条件，不要为通过构建而弱化结论。提交的证明不得使用 `sorry`、`admit` 或自设公理。
- 文档和注释用中文，直接解释数学定义和证明思路。示例应能在仓库内独立复现，不引用本机路径、私人资料或机构信息。
- Markdown 公式用标准 LaTeX 定界符：行内 `$...$`、独立公式单独成行的 `$$`。行内公式开头与前面的中文标点间留一个半角空格，不加反引号。Lean 代码和命令保留原样。
- 兼容 GitHub 渲染：方差、协方差和分布名用 `\mathrm{Var}`、`\mathrm{Cov}`、`\mathrm{Beta}` 等直立体写法。集合括号用 `\lbrace` 和 `\rbrace`，星号用 `\ast`；避免 Markdown 先行转义。改公式后同时核对本地预览和 GitHub 的公式内容，不只数公式个数。

## 验证

首次构建按 README 的运行说明获取 Mathlib 缓存。日常在仓库根目录依次运行：

```sh
lake build
lake test
```

默认构建不执行测试。局部验证用 `lake build Check.<主题>`。新增公开定理时，在对应主题的测试中加入 `#print axioms`，核对输出中没有 `sorryAx` 或未解释的新公理。涉及不等式时，优先补充取等或边界用例。

提交前检查差异，按独立变更拆分提交。保留 `lean-toolchain` 和 `lake-manifest.json`，排除 `.lake/` 及编译产物。
