# 哥德巴赫问题的相对因子界 · Lean 4 条件形式化

**1+1.699998 的无条件主定理仍开放。** [R66 至 R69](paper/R66/README.md) 对每个充分大的偶数证明完整筛和大于 63.549675117915 Hₙ，正权候选数大于 0.608264787976764 Hₙ。Joint.Pooled 的筛误差参数为 1.710929119554。正权候选仍可能有三、四因子补数。[逐偶数计数下界](paper/R66/Coupled69.lean#L108) 保留联合误差项，[原文计数定理](paper/R66/Coupled69.lean#L133) 仍需证明每个达到阈值的偶数满足 Sufficient69。

[三行联合核算](paper/R66/Rows68.lean#L105) 已证明两种删行方案的权重恒等式，并给出直接下筛所需的其余行补偿。

[R64 的 Lean 证明与缺口](paper/R64/README.md) 对每个充分大的偶数证明完整筛和 S > 62.147104524651 Hₙ，并给出 Joint.Pooled 参数 1.788849708069。逐行路线已得到 181 或 180 行的有符号预算。亏损、角度和排除三项数值条件仍待证。参见[上一版估计](paper/MIXED.md)。

**[R65 的逐行预算](paper/R65/README.md)** 已证明三个合并行与 13 个细行的精确关系。每组角度误差系数从 0.64 放宽至 0.75。新下界保留逐偶数总误差，仍需证明该误差得到支付。

本仓库给出 **1+1.69719243072854** 和 **1+1.699998** 两个条件结论的 Lean 推导。仓库名 `1-plus-1.69` 是项目简称，**精确的 1+1.69 仍未证明**。

假设[七项文献输入](docs/PeerInputs.md)和 Dirichlet GRH 成立。对每个充分大的偶数 N，存在素数 p，使 N−p 是素数，或 N−p 等于两个素数 r、q 的乘积，其中 r 比 q 小。较强结论给出严格的整数幂界

$$
r^{100000000000000} \lt q^{69719243072854}.
$$

文献原文与 Lean 定义的对应经过人工核对。Lean 检查从显式参数到结论的推理。七项参数仍保留在定理签名中，因此只以 GRH 为前提的证明仍然开放。新推导本身尚未经过独立同行评审。

## 原文的显式计数与全偶数定理

[单独的 Mathlib 项目](paper/README.md) 对照 Zenodo 24739367 现有 336 个 Lean 模块，覆盖计数拆分、显式幂塔、190 行总和、1,904 格覆盖和从筛估计到主结论的推导。**无条件定理仍未闭合。** [原文路线的剩余输入](paper/OPEN.md) 和下文的七项文献输入加 GRH 分开核验。

**两套变截断方案的充分条件已被反驳。** [反例族与新估计](paper/BARRIER.md) 给出幂为 0.499 和 0.4999 时的反证。原文的 §3.12 仍然开放。另有[更新的逐行预算](paper/targets52.tsv)，七项价格改进已足够推出条件计数定理。所有方案都还缺解析估计。

[统一截断证明](paper/THIN.md) 已证明统一截断模型的正下界。另在[可选模块](paper/External51.lean)中，无条件的 Bombieri–Vinogradov 定理给出充分大时的分布误差界。变截断后的净余量以及原文阈值上的分布误差仍需证明。[count51 和 exponent51](paper/Article169.lean#L431) 保留 Analytic51 参数。

[逐偶数筛和预算](paper/SIEVE.md) 给出合并全部行权后的无条件有限下界。它可能为负。要得到原文计数常数，还需对每个达到阈值的偶数证明合并筛下界、角域上界和严格排除对上界。可在 [逐行清单](paper/rows.tsv) 查看另一方案中每行的精确目标。

[历史证明体](paper/article73/Article73.lean#L90) 和[展开版](paper/bridges/DirectArticle45.lean) 现已提供。[依赖检查](paper/verification/Lock45.txt) 验证展开版未调用旧目标或 exact_article73。下文的模块数量和冻结对象记录对应原 R44 快照。

## 从哪里读起

|声明|结论|
|---|---|
|[JournalR44.target](lean/JournalR44.lean#L170)|设 b = 349999/500000。存在素数 p，使 N−p 为素数，或 N−p = rq，r、q 都是素数且 r ≤ q^b。|
|[JournalR44.exact_target](lean/JournalR44.lean#L173)|同样的参数给出更强的指数 0.69719243072854。乘积分支还给出严格整数幂不等式。|
|[JournalR44.trace](lean/JournalR44.lean#L164)|由混合尖点迹公式、大筛、谱隙和计数律推出 Concrete23。|
|[JournalR44.data](lean/JournalR44.lean#L166)|再用同尖点的迹公式得到 T17Data 与 F07Data。两个数值结论均不需要这个额外专门化。|

命名空间为 `GoldbachBelowTwo.Hydra051.Independent.R44`。见[七项输入与出处](docs/PeerInputs.md)、[迹公式与系数转换](lean/TraceR44.lean)、[谱空间](lean/SpectrumR44.lean)、[最终接合](lean/FinalR44.lean)。采用 mixed23 路线，未逐个消除旧 TrackG6Final 筛法路线的假设。

## 源码范围

- `lean/` 保存 R44 归档的 43 个模块。保留原始声明、导入、检查及公理打印命令。
- `checks/` 保存[公理检查](checks/Axioms44.lean)和[定义打印](checks/Read44.lean)两个入口。
- `support/` 按历史批次保存 1,611 个关联 Lean 源文件，包括 R03 下的 17 个 R75 模块。目录名表示来源，Lean 模块名与原导入一致。历史源码没有全部从头复编。
- 此目录是一份增量源码快照。它不包含 Mathlib、完整的上游 Goldbach 项目、已编译对象或运行环境。缺少外部导入时无法独立运行 lake build。[导入清单](docs/external-modules.txt)记录扫描到的外部模块，[对象哈希](docs/external-oleans.sha256)记录其中 29 个项目模块。更早的传递依赖需沿用上游环境。

## 核验

在本目录执行 `python3 -B verify.py` 即可核对清单、相对链接、定理参数和已有记录。另可运行 `sha256sum -c SHA256SUMS`。有原上游环境时，`python3 -B verify.py --check-imports` 可额外对照 LEAN_PATH 中的[59 个 R44 直接导入](docs/r44-imports.sha256)和外部项目对象。文件核验本身不会执行 Lean。

本次在空输出目录复制上述 45 个本轮源文件，按 import 顺序重新编译，固定之前各批次依赖并从 LEAN_PATH 排除原 R44 目录。编译器为 Lean 4.36.0（`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`），Mathlib 为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。上游工作树基准为 `e4d77937efc3876add04fae27839ea2f99710dc3`，单独检出该提交不能重建全部导入。

[编译与引用检查](docs/verification.txt)记录了 45 个文件的编译结果、九项递归检查、1,527 条引用、定理签名和参数使用情况。[公理清单](docs/axioms.tsv)覆盖 108 条声明，其中一条私有引理由本模块编译时检查。公理清单与定理额外参数是两类不同的检查。

## 勘误与原文差异 · Errata and deviations

按来源列出的[差异清单](docs/ERRATA-AND-DEVIATIONS.md)和[专门化说明](docs/PeerInputs.md)记录谱基选择、归一化、截断和计数变量。本文未对原刊提出勘误。

## R71 analytic-estimate snapshot

paper/R71 contains the latest verified local Lean estimates for the b=0.699998 route. The snapshot is an audited progress record. Its README states the remaining Joint.Pooled, Sharp54.bill, spill, and final ledger gaps.
