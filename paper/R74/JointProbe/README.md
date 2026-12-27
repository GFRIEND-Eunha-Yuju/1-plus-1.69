# 联合筛的误差参数与计数判据

**已证** 对所有充分大的偶数 N 有 `Joint.Pooled N 1.699998`。这里的参数是筛误差。计数中的指数为 `b170 = 349999 / 500000`。**仍开放** 从显式阈值 `E 7 14000` 开始，对每个偶数证明 `3439258 / 10^12 * H N < (D b170 N : ℝ)`。

## 探针与筛下界

[PooledProbe74](PooledProbe74.lean#L25) 打印 `Joint.full_lower`、`Joint.Pooled`、旧的行估计和计数所需参数。[JointRankAudit74](JointRankAudit74.lean) 通过独立导入，分别用 `Pool74.pooled`、[R74PairGrid.target](../SieveBounds/R74PairGrid.lean) 与 `JointRank74.target` 检查相同的最终量词。精确类型和定义见 [types.txt](types.txt)。

记 H 为 `H N`，S 为 `Budget64.S N`，E 为 `Charge55.totalErr N`。

* 对任意 N 和权函数，完整截断达到所有 Bonferroni 下界中的最大值。[full_max 与 pooled_iff](PooledProbe74.lean#L78) 给出 `Joint.Pooled N er ↔ (R - 18 * er) * H N ≤ Budget64.S N`。
* 对 H 非负的 N，较小的误差可以放宽到较大的误差。在阈值以上，全部可行参数正好是 `[Budget64.rowFee N, +∞)`。[reverse_fails](PooledProbe74.lean#L104) 取端点和端点减一排除了通用逆向推理。它没有否定任何给定的正参数。
* 四对保留项和 144 格三阶矩界来自 [SieveBounds](../SieveBounds/README.md)。沿用其未舍入下界，[JointRank74.pooled](JointRank74.lean#L37) 同时覆盖所有 `er ≥ 1.62782898738267356134`，对充分大的偶数成立。逐点的 [pointwise](JointRank74.lean#L17) 保留 `E ≤ 0.00276915932938307454 H`。消去该输入使用 `Prefix54.eventual`，没有给出它的显式起点。

## 统一费用后的改进

[MarkedRank74.same_cost](MarkedRank74.lean#L61) 采用 [RankBalance74](../Envelope/RankBalance74.lean) 的同一个费用定义。将 `Rank70.short_raw`、`R71A15.mixed_with_low`、`R71A13.triples_with_log_finer` 与 [QuarticEnvelope74.bound](../Envelope/QuarticEnvelope74.lean) 结合，保留对数项和低重数贡献。在 `threshold ≤ N` 且 N 为偶数时，无需前缀假设即可得到

    0.6240239589690363122510436 H
      + 0.6266453657530950042826383 H / log N
      - RankBalance74.cost N < D b170 N.

相同费用下，与 `RankBalance74.actual` 相比，主系数提高 `0.0000263117067529000000001`。这仍保留实际损失。

[MarkedReduction74](MarkedReduction74.lean) 采用另一种费用 `Reduction74.cost`。其充分条件是

    Reduction74.cost N + (34.7307399 + 41/566 + 589/2547) E
      ≤ 0.6185805002077493122510436 H
        + 0.6266453657530950042826383 H / log N
        + MarkedRank74.saved N.

与 `Reduction74.Remaining` 相比，许可量至少增加 `0.0005740008426243122510436 H`。两种费用的常数不可直接比较。

## 哪一项还需要证明

[Retained74](Retained74.lean) 进一步保留面板剩余、未用费用、三阶矩余量和秩费用差额。对同一个 N，分别计算 `direct N` 与 `row N`。前者由秩计数给出，后者由筛和扣除角度与排除费用给出。联合估计在消去共同三阶项后，受这两条下界的最大值控制。[two_routes](Retained74.lean#L86) 已证明加入第三条不会增大最大值。

[printed_of_two](RetainedAudit74.lean#L13) 还需要对每个阈值以上的偶数证明下列两式中至少一个，选择可随 N 改变。

    3439258 / 10^12 * H N ≤ Retained74.direct N
    3439258 / 10^12 * H N ≤ Retained74.row N

这是充分条件。当前结果没有证明该析取，也没有证明其为文章计数结论的必要条件。所有已列结果均未使用 GRH。

## 复核

使用 Lean 4.36.0，编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。[项目配置](../../lakefile.toml) 锁定 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。本次缓存没有可解析的 Git HEAD。七个新增模块由源码编译并通过逐模块普通 leanchecker 重放。三个检查文件共打印 54 个声明的[公理依赖](axioms.txt)，均为 propext、Classical.choice、Quot.sound。上游复用现有编译对象，未重建全库。

在本目录运行 `bash replay.sh`。需先将 Lean 的 bin 目录加入 PATH，并将上游模块和 Mathlib 已编译目录加入 LEAN_PATH。使用 `BUILD` 指定尚不存在的外部输出目录。三个检查文件为 PooledProbe74、JointRankAudit74、RetainedAudit74。上游依赖以 [inputs.sha256](inputs.sha256) 的源码指纹定位。复现脚本不会清理已有输出。

### 上游来源

27 份直接输入的源码与公开分支的 [c15a91de](https://github.com/GFRIEND-Eunha-Yuju/1-plus-1.69/tree/c15a91de376d58118ddb9fbd38af3a15861bac1f/paper) 逐一核对了 Git 对象哈希。五个费用和筛估计模块来自 [Joint](../Joint)，四对保留项来自 [SieveBounds](../SieveBounds)，三阶矩取自 [TripleGrid](../TripleGrid)，四阶矩取自 [Envelope](../Envelope)。如有同名模块，复核时只使用对应指纹的一份。输入指纹核对的范围为源码，未覆盖全部上游编译对象。
