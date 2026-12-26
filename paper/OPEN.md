# 证明边界与下一步

**1+1.699998 的无条件主定理仍开放。** [最新 Lean 结果](MIXED.md) 对每个充分大的偶数证明完整筛和 S > 60.91243913292 Hₙ，Joint.Pooled 参数降至 1.85744223。单首档有符号和已证明 F < 1.11971445122 Hₙ，证明 F ≤ 0.73315721247 Hₙ 即足以推出目标计数。

## 定理 3.12 的有符号筛

[前一阶段结果与复核命令](BARRIER.md) 给出三组输入的实际进度。可选 [Transfer52.article](Route52/Transfer52.lean) 的七项改进方案，或用 [Relax52.article](Route52/Relax52.lean) 在不同容差之间选择。两种都还需要对每个达阈值的偶数证明相应的逐行下界、五个秩与十九个收费区间上界、严格非对角排除对上界。

[清理后的解析条件](Article169.lean#L391) 本身仍然开放。采用 [0.499](THIN.md) 和 [0.4999](WIDER.md) 变截断并整项扣除 switched 的两种充分条件均已被反驳。请勿再把 External51.Margin、Wider51.Surplus 或 Wider51.Margin 作为待证输入。两种方案的充分大分布估计仍成立。

[较早的合并方案](SIEVE.md) 为 [Joint46](Article169.lean)。未证的三组输入是 Joint.Pooled、Joint.Groups、Pricing.Upper，另有显式预算约束。逐行方案给出了两套满足预算的数值分配和[精确行目标](rows.tsv)。这两种分配的适用性仍有赖于解析估计。下文保留早先的 HighEstimates 方案，供比较。

## 定理 3.12 的原始估计接口

[HighEstimates](Article169.lean) 是未解决的**条件**。同一个偶数 N、同一个固定权 W、同一归一化 H 上需要下列界。它们都没有作为外部公理写进项目。

1. [RowEstimates](Article169/Rows.lean) 要求给出每个行标识对应的误差 d。每行的带符号素数和至少为 (price/70000000000000000 − d) H。还需证明按行权累加的误差不超过 18·10⁷ er。包含一项粗筛、190 个标记行和其中八行替换。数值表的求和与筛分析产生各行下界是两个不同问题。
2. [Angular](Article169/Rows.lean) 要求在非素数且非两个素数乘积的余数上，正部总损失至多为 (P + A + 18 ep) H。32,044 个角域模式的解析估计、标记子区间和积分误差还需落实。对至多两个素因子的余数已有独立的 [cap](Article169/Weight.lean)。
3. [highB](Article169/Truncation.lean) 只计算小因子满足 log r > 0.41175 log N 的排除对。待证界为 (6.633776680679 log(500000/349999) + eb) H。其余排除对已用单射和低乘积截断单独支付。
4. 需在同一证明中使 er + ep + eb + 10⁻¹⁵⁰ ≤ [fee](Article169/Signed.lean)。误差参数允许在三项间重新分配。若直接控制整个 B，可使用 [Tables.AnalyticInput](Article169/Rows.lean)。更宽松的总预算可直接使用 [transfer](Article169/Signed.lean) 核对剩余数值余量。

这些条件均要求从 E₇(14000) 开始对每一个偶数成立。存在一个未指定阈值的充分大定理，不能替代这项证明。

## 定理 4.1

[all_even](Article169/AllEven.lean) 的四项输入按 L = log N 划分如下。

|范围|条件|当前证据|
|---|---|---|
|4 ≤ N ≤ 4·10¹⁸|PublishedFinite|Oliveira e Silva、Herzog、Pardi，[Math. Comp. 83 (2014), 2033–2060](https://doi.org/10.1090/S0025-5718-2013-02787-1)。按同行评审准入规则可引用。Lean 保留显式参数，未重做该规模的计算。|
|42.83 ≤ L < 980|CellEstimates|已检查 1,904 个闭格的有序覆盖和向外取整后的数值。每格仍需从筛法证明对应的加权可用和、排除和界。|
|980 ≤ L ≤ 4600|BridgeEstimates|三角权的上限、计算常数、指数误差已证明。三角权下筛和排除上筛仍需证明。|
|L ≥ 4600|TailEstimates|常数权转换与价格扣减已证明。无权平方自由下界及排除对的上界仍需证明。|

每格以 S ≥ (最大权)·H 为共同尺度，须有 freeSum ≥ lo·S 且 wedgeSum ≤ hi·S。lo、hi 分别由补充程序中的基准和基准乘排除比例向下、向上取整至 10⁻¹⁸ 得到。这个共同尺度保留了比例比较的含义。程序重建的最小格为 [68, 68.0625]。Lean 内核对数表做整数运算，未在内核内重演生成每一格的解析论证。详见[重算记录](verification/cells.txt)。

## 旧条件路线

[原入口](../support/R03/MixedFinal.lean) 在第 56 行使用 exact_article73。[证明体](article73/Article73.lean#L90) 从迹公式得到标量公式和局部数据，再经 bands65、py_of_scalar63、books65 汇入 exact_direct62。它的结论没有显式阈值或计数下界。

本次补入 406 个历史 Lean 源模块。它们包括 Article73 的项目内依赖以及其他同批支持模块。[外部导入](verification/legacy-external.txt) 是该增补集之外的导入清单，包含标准库和未随本次增补提供的上游模块。见 [Article73 公理记录](verification/article73.txt)。其中 SeedMeasure60 文件内的 admit 是带完整证明体的引理名称，见[声明](article73/SeedMeasure60.lean#L54)。

历史部分以已有的冻结上游对象为基础，重编了 [7 个模块](verification/core.txt)。没有对全部 406 个文件进行从零构建。新论文项目的默认构建不导入这部分，两个项目不互相充当数学前提。


[展开版](bridges/DirectArticle45.lean) 重新构造了 Check45.target 和 Check45.exact_target。[检查程序](bridges/Lock45.lean) 对比两条声明与 JournalR44 原声明的完整类型，遍历两棵证明的依赖，拒绝旧目标、exact_article73、exact_mixed23 和 mixed23_b170。该审计检查证明体中的依赖。为比较类型仍会导入旧模块。见[运行记录](verification/Lock45.txt)和[公理记录](verification/DirectArticle45.txt)。两条结论仍带七个非 GRH 参数和一个 Dirichlet GRH 参数，详见[历史输入表](../docs/PeerInputs.md)。

如已有配套上游环境，把含 JournalR44 的完整路径加入 LEAN_PATH，在 bridges 目录依次运行以下命令。Nero 接口核对另需让 Lean 能找到本目录已构建的 Article169 与 Nero 的两个 Core 模块。

```sh
LEAN_PATH=".:$LEAN_PATH" lean -o DirectArticle45.olean DirectArticle45.lean
LEAN_PATH=".:$LEAN_PATH" lean Lock45.lean
lean Identity45.lean
```
