# 首带四阶矩、两条筛下界与实际计数

基于公开分支的 [29ac1e5](https://github.com/GFRIEND-Eunha-Yuju/1-plus-1.69/tree/29ac1e5b9e0aea07e89f7a008137ecc65b539e18/paper/R74)。本目录的计数不等式适用于阈值以上的每个偶数，并保留了实际费用。**文章的无条件计数下界仍开放。** 下文的 `e` 是筛误差，余因子指数始终为 `b170 = 349999 / 500000`。

## 系数核对

记 `S = Budget64.S N`，`H = H N`，`E = Charge55.totalErr N`。取完整 Bonferroni 截断时，`Joint.Pooled N e` 等价于 `(R - 18e) H ≤ S`。所以减小误差需要提高下界。[prior](GridEnvelope74.lean#L22) 按原类型检查下表四个入口。

| 入口 | 已证明的结论 | 限制 |
|---|---|---|
| [R64A01.pooled](../../R64/R64A01.lean#L92) | `e = 1.7893256407541` | 需要逐点均匀性 |
| [Pool64.pooled](../../R64/Pool64.lean#L52) | `e = 1.788849708069` | 同上 |
| [Strong66.pooled](../../R66/Strong66.lean#L50) | `e = 1.710929119554` | 同上 |
| [R70A06.balance](../../R71/R70A06.lean#L572) | 实际计数下界，分母为 27.2389292 | 带有 `-Coupled69.cost N`，不能倒推筛和的下界 |

[QuarticEnvelope74](QuarticEnvelope74.lean#L23) 沿用 [R74Quartic](../Marked/R74Quartic.lean) 的递推、覆盖和权重。由 `S12.preGen_error` 将核函数的附加误差从 10⁻⁶ 收紧至 10⁻³⁰。在 `threshold ≤ N`、`Even N` 下得到

    Quartic70.fourth N ≤ 0.0018127252336441469372391 H + 3.9 E.

[GridEnvelope74.raw](GridEnvelope74.lean#L32) 将此界代入 [Triples74Refund.combined](../TripleGrid/Triples74Refund.lean)，保留对数和带标记的误差项。两笔退款在上游已合并，不能再加一次。记

    c = 63.5765475436374609321480013881224660584 − 404.54593981000418 / 10^139
    e = (R − c) / 18.

[lower 和 pooled](GridEnvelope74.lean#L46) 在另给 `Prefix54.Uniform N` 时证明 `c H < S` 和 `Joint.Pooled N e`。[eventual](GridEnvelope74.lean#L60) 使用 `Prefix54.eventual` 对所有充分大的偶数消去此条件，同时给出相同的行费用上界。它没有给出均匀性开始成立的显式起点。[精确有理数比较](GridEnvelope74.lean#L66) 给出

    1.709436207013508510186208891136053472 < e
    e < 1.709436207013508510186208891136053473.

## 目标误差 1.699998

此时需要 `S ≥ (44622504688916429880849833 / 700000000000000000000000) H`。上面统一下界的系数还差约 0.16988772624315318。这一差额不约束真实筛和的上端。

[TailEnvelope74.joined](TailEnvelope74.lean#L81) 在同一偶数上比较两条下界，取最大值。[small_error_iff](TailEnvelope74.lean#L131) 证明对 `e ≤ 1.70170644203`，只要这个最大值够用，改进的 `bound66` 就够用。这一等价只涉及这两条下界。

令 `T = Base58.triples N`，`U = Third58.refund N`。仍假设阈值和偶性。

* 另给逐点均匀性时，[充分条件](TailEnvelope74.lean#L148) 为 `16.4389292 T − 5.3207547 U ≤ 0.14609165834778541295 H`。单独证明 `T ≤ 0.008886932753976786 H` 也够用。
* 要靠这两条下界达到目标，必须有 [T < 0.009473653834734328 H](TailEnvelope74.lean#L167)。这个必要条件不要求逐点均匀性。
* [现有 144 格界](../TripleGrid/Triples74.lean#L28) 给出的首项约为 `0.020758821427 H`，仍有 `3 E`。[scalar_gap](GridEnvelope74.lean#L88) 给出选定标量不等式的反例，取 `H = 1`、`T = 0.02`、四阶矩和退款均为 0.001、`S = 63.61`。它没有声称存在实现这些数值的偶数。

## 到文章计数的桥

[CountEnvelope74.balance](CountEnvelope74.lean#L42) 把 `R70A13.short_raw` 中的正三阶矩与改进行下界的负三阶矩相消。沿用原分母和原费用时，[gain](CountEnvelope74.lean#L32) 证明分子提高超过 `0.00228242155331853 H + 3108.8181934920729 E`。另一路 [balance70](CountEnvelope74.lean#L61) 保留实际四阶矩。两条不等式均无需逐点均匀性。

[RankBalance74.actual](RankBalance74.lean#L46) 直接证明

    D b170 N > 0.6239976472622834122510435 H − cost N
    cost N = rankWeight N 3 + rankWeight N 4 − lowSpill N + 34.7307399 E.

因此只需 `cost N ≤ 0.6239942080042834122510435 H` 即可得到文章的计数下界。更强的 `cost N ≤ 0.0077966291512834122510435 H` 足以支付 [R73 的短窗条件](../../R73/R73A04.lean#L55)。两项费用上界均未在这里证明。

[Paid](CountEnvelope74.lean#L74) 允许对每个偶数从三种实际费用条件中任选一种。[integer](CountEnvelope74.lean#L92) 在该偶数满足 Paid 时给出素数 p、q 及等于 1 或为素数的 r，满足 `N = p + r*q` 和 `r^500000 ≤ q^349999`。要从显式起点 `E 7 14000` 覆盖所有偶数，仍须证明相应的全称费用上界。

## 核验范围

在已有上游模块环境中新编译本目录六个文件。Lean 4.36.0，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。项目 Mathlib 目标版本为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。本次编译缓存缺少可解析的 Git HEAD，抽查的 SimpleFunc 和 Linarith 对象与该版本参考缓存的 SHA-256 一致。没有从全新检出重建全部依赖。

使用项目的平铺模块搜索路径，需能导入 R64、R66、R71 及 R74 下的 Marked、Refund、Triple、Linear 和 TripleGrid 模块。按以下顺序运行，输出目录应位于搜索路径前端。

```sh
set -eu
sha256sum -c SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
for mod in QuarticEnvelope74 TailEnvelope74 RankBalance74 CountEnvelope74 GridEnvelope74 AuditEnvelope74
do
  lean -j2 -M22000 -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=1048576 -o "$out/$mod.olean" "$mod.lean" > "$out/$mod.log"
done
grep 'depends on axioms' "$out/AuditEnvelope74.log" | diff -u declarations.txt -
```

[AuditEnvelope74](AuditEnvelope74.lean) 重新导入结果，校验目标类型和指数。[43 条公理输出](declarations.txt) 均只列出 `propext`、`Classical.choice`、`Quot.sound`。有条件定理的参数仍须提供证明。
