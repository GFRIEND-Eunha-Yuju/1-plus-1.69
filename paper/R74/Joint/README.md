# 联合筛、秩三和秩四的共同扣项

**已证明所有充分大偶数的联合筛下界。文章的无条件计数定理仍开放。** 本目录把联合筛和实际表示数放在同一组不等式中。所有小数都按 Lean 的精确数值解释。下文记 `H = H N`、`S = Budget64.S N`、`D = D b170 N`、`E = Charge55.totalErr N`，其中 `b170 = 349999 / 500000`。

## 已核验的结论

| 结论 | 适用范围 | 证明 |
|---|---|---|
| `S > 65.0454773957078893 H` 及 `Joint.Pooled N 1.627828993009596` | 所有充分大的偶数 | [Sieve74.eventual](Sieve74.lean#L40) |
| `S > 65.04547749699249001138 H` 及 `Joint.Pooled N 1.627828987382673562` | 所有充分大的偶数，共用密度估计给出的更强结果 | [R74PairGrid.eventual](../SieveBounds/R74PairGrid.lean) |
| `Joint.Pooled N 1.699998` | 所有充分大的偶数 | [Pool74.pooled](Pool74.lean) 与 [R74PairGrid.target](../SieveBounds/R74PairGrid.lean) |
| `D > 0.624023958969034 H − rankWeight N 3 − rankWeight N 4` | 所有充分大的偶数 | [Sieve74.rank_eventual](Sieve74.lean#L70) |
| `D > 0.618583939465747 H − C` 且 `18 D > 65.04547749699249001137 H − B` | 所有充分大的偶数，两个实际扣项均保留 | [Sieve74.eventual_floor](Sieve74.lean#L126) 与 [Nero74.eventual_floor](Nero74.lean#L16) |

`Joint.Pooled N e` 的 `e` 衡量行误差。它通过 `(R − 18 e) H ≤ S` 与筛和相连。这里的 `1.699998` 作为行误差参数时，和表示定理中的指数没有逻辑上的等同关系。上述证明不使用 GRH。[Prefix54.eventual](../../Route54/Prefix54.lean) 消去了逐点分布条件，给出的起点没有显式数值。[Sieve74.raw](Sieve74.lean#L18) 与 [Sieve74.joint](Sieve74.lean#L86) 对 `N ≥ E 7 14000` 的每个偶数成立，保留了总误差。

## 从配对到计数

1. [Pair74.lower](../SieveBounds/Support/Pair74.lean) 对标签 0 和另一标签分别使用一阶矩。[Tail74Base](../SieveBounds/Support/Tail74Base.lean) 按整数单位 `10⁻⁷` 为 04、05、06、07 保留权重。十二个 `decide +kernel` 证书覆盖长度 0 到 11。[Pool74.net](Pool74.lean) 在逐素数估计和求和中只计一次保留项。此前发布在 [SieveBounds](../SieveBounds/README.md) 的十五个支持模块在这里直接复用。
2. [Panel74.small](Panel74.lean#L26) 把秩四在同一对素因子上的价格先从秩三费用中扣除，再取正部。侧因子指数小于 `0.1165` 时，剩余费用至多是原来的 `41/630`。当两个指数的和不超过 `161/750` 时，[Panel74.zero](Panel74.lean#L41) 证明剩余费用为零。未覆盖区间仍保留有序素数商的计数。
3. [Refund74.saved](Refund74.lean#L98) 利用至少含两个首带素因子的补数，证明未用的费用至少为 `(589/7641) Base60.missed N`。由 [Refund74.analytic](Refund74.lean#L107) 得到 `0.000946797650831 H − (589/2547) E` 的下界。
4. [Sieve74.joint](Sieve74.lean#L86) 将筛和下界与短补数计数分别乘以 `3` 和 `35.7946184`，精确抵消同一三次矩。单独估计筛和时使用 [144 格三次矩上界](../TripleGrid/Triples74.lean)，处理秩扣项时使用 [四次矩上界](../Envelope/QuarticEnvelope74.lean)。

## 还缺什么

记 `C = Reduction74.cost N`，即 `R66A12.bill N (R70A04.price N) + Panel74.tail N`。记 `B = Sharp54.bill N`，即 `Top.total N + 18 * OffDiagonal.count N − J07a.credit N − V17.saving N`。这两个量都是对具体偶数定义的和。

[Sieve74.obstruction](Sieve74.lean#L150) 证明，对所有充分大的偶数，如果 `D ≤ (3439258/10^12) H`，以下三式必须同时成立。

```text
C > 0.618580500207747 H
B > 65.04541559034849001137 H
3 B + 35.7946184 C > (3 × 65.04541355132990 + 35.7946184 × 0.658357555156977) H
```

目前还没有证明这三式无法同时成立。[Sieve74.Needed](Sieve74.lean#L100) 列出显式起点下四个可选的充分条件，允许对不同的偶数使用不同的界。证明其中任一条件在该偶数上成立，即可调用 [Nero74.explicit_of_needed](Nero74.lean#L25) 获得该点的严格计数下界和原仓库的 `GoldbachBelowTwo.LiLiu` 结论。该条件仍保留在定理签名中。此处没有证明文章的全偶数 `1+1.9996` 或更小的因子指数。

## 复核

使用 Lean 4.36.0，编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。[项目配置](../../lakefile.toml) 指定 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。已有 Mathlib 对象缓存缺少可读的 Git HEAD，无法据此独立确认缓存的来源。验证范围是本次模块和所列上游，未从零重建整个项目或 Mathlib。

[上游表](upstream.tsv) 给出了 122 个平铺模块的公开路径及 Git blob。113 个文件逐字节一致，另 9 个在验证环境中仅多一个末尾换行。表外还需提供按命名空间组织的 Article169、Route52 至 Route60、GoldbachBelowTwo、分析库和 Mathlib 的已构建依赖。公开仓库不包含所有外部对象。

从本目录运行下列命令，`BUILD` 指向一个新的外部目录，`LEAN_PATH` 指向已准备的上游对象目录。脚本会检查源文件校验值，在空目录构建本目录 8 个模块、[支持模块](../SieveBounds/Support/) 15 个和 [R74PairGrid](../SieveBounds/R74PairGrid.lean)，再核对 [68 条公开定理的公理报告](declarations.txt)。`JOBS` 控制并发数。

```bash
test -n "$BUILD"
export JOBS=3
python3 replay.py
```

另用 DistriLake 0.2.0 分批重编 121 个及 20 个模块，两批有交集。两次均使用单机并行。Nero-Lean 的 `join.py` 按 [join.json](join.json) 检查了 `Sieve74.pooled` 的类型和直接应用。[AuditJoint74](AuditJoint74.lean) 分开检查了无条件的最终筛估计与带输入的计数定理。标准公理检查不能消除后者的显式输入。
