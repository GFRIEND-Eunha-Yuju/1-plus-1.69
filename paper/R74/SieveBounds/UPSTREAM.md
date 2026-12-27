## 公开依赖的范围

在 [baa685d](https://github.com/GFRIEND-Eunha-Yuju/1-plus-1.69/commit/baa685d23e67d51759f9a71f4c7fa6125d025a91)，按 [R73 的静态导入扫描](../../R73/public_branch_producer_graph_20261227.md) 从 R74PairGrid 和 AuditSieveBounds74 出发，分别能追到 724 和 762 个已跟踪的 Lean 文件。两条路径都在下列四个项目导入处离开公开源码树。

- `GoldbachBelowTwo.Lower170.Wire.AllRows.PresieveLower`
- `GoldbachBelowTwo.Sieve.BuchstabFunctions.Monotonicity`
- `GoldbachBelowTwo.Sieve.Linear.BuchstabSeries.EulerMascheroniIntegral`
- `Vendor.GoldbachLean.LeanLab.PNTPort.BVMax.Uncond`

核验环境中四个模块均有源码和编译对象。沿这些源文件的单行 import 递归列举两个项目命名空间，在当次模块搜索路径中按第一个同名编译对象定位同目录的源码，得到 85 个 GoldbachBelowTwo 和 114 个 Vendor 模块。清单排除了 Mathlib 和 Batteries。用 [源文件清单](external-lean.sha256) 比对源码，或用 [编译对象清单](external-olean.sha256) 辨认该次缓存。将列表路径分别相对于各自共同根目录运行 `sha256sum -c` 即可核对。没有把这些外部文件复制进发布目录。

该清单记录文件身份。同目录存在源码和对象并不能证明后者是由前者编译出的。要做独立全量复现，仍须取得所列外部依赖，在无项目缓存环境中从源代码重建。四个导入的缺失也不等于新增四条数学假设。
