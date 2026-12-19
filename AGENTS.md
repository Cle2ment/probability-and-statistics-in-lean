# Lean 证明维护指南

## 模块与测试

- 按 README 中的主题归档。证明放在 `src/Probability/<主题>/`，算例、反例和公理检查放在 `tests/Check/<主题>.lean` 或同名目录。目录和提交说明用数学主题命名。
- `src/Probability.lean`、`tests/Check.lean` 只导入各自的主题入口。新证明接入 `src/Probability/<主题>.lean`；证明之间直接导入所需模块，避免反向依赖总入口。
- 测试文件涉及多个独立问题时，拆到 `tests/Check/<主题>/`，原文件只保留导入。新增主题时更新证明和测试的总入口，在 `docs/` 写推导，并从 README 链接到相应文档。

## 证明与示例

- 有限离散算例用有理数。实值有限模型复用 `Probability.RealValued.FiniteModel`，一般概率空间用 Mathlib 的测度和积分。涉及实值方差的定理要明确平方可积条件，不能只要求方差有限。
- 遇到反例，先说明命题缺少什么条件，不要为通过构建而弱化结论。提交的证明不得使用 `sorry`、`admit` 或自设公理。
- 文档和注释用中文，直接解释数学定义和证明思路。示例应能在仓库内独立复现，不引用本机路径、私人资料或机构信息。
- Markdown 公式用标准 LaTeX 定界符：行内 `$...$`、独立公式单独成行的 `$$`。行内公式开头与前面的中文标点间留一个半角空格，不加反引号。Lean 代码和命令保留原样。
- 兼容 GitHub 渲染：方差、协方差和分布名用 `\mathrm{Var}`、`\mathrm{Cov}`、`\mathrm{Beta}` 等直立体写法。集合括号用 `\lbrace` 和 `\rbrace`，星号用 `\ast`；避免 Markdown 先行转义。修改后逐条比对本地与 GitHub 的公式内容，不能只核对数量。

## 验证

首次构建按 README 的运行说明获取 Mathlib 缓存。日常在仓库根目录依次运行：

```sh
lake build
lake test
```

默认构建不执行测试。局部验证用 `lake build Check.<主题>`。新增公开定理时，在对应主题的测试中加入 `#print axioms`，核对输出中没有 `sorryAx` 或未解释的新公理。涉及不等式时，优先补充取等或边界用例。

提交前检查差异，按独立变更拆分提交。保留 `lean-toolchain` 和 `lake-manifest.json`，排除 `.lake/` 及编译产物。
