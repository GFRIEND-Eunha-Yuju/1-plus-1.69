# R74 · 联合筛下界的反例与适用范围

**OPEN**　目前这组标量估计不能推出 `Joint.Pooled N 1.699998`。真实整数上的该命题仍待证明。这里的 `er` 是筛误差参数。文章的因子指数固定为 `b170 = 349999/500000`，主定理还需要相应的计数估计。

## 递推四阶矩上界下的反例

[MarkedLedger74.lean](MarkedLedger74.lean) 结合 [29ac1e5](https://github.com/GFRIEND-Eunha-Yuju/1-plus-1.69/commit/29ac1e5b9e0aea07e89f7a008137ecc65b539e18) 的 [逐素数递推](../Marked/) 和下文的联合账本。`marked_realized` 把逐点筛估计接入 `Marked`。用 b 表示四阶矩上界 q ≤ b h + 3.9 e 中的系数，d 表示恰好命中三次的点数。此处的 b 与文章指数 b170 各自独立。

**注意**　下文较早的 q = 0.00195 反例不满足递推后的上界。新反例 `marked_witness` 对所有非负 b 成立，含 b = 0。

```text
(h, u, r, s, t, q, e, m, x, a, d)
  = (1, 10⁻²⁴⁰, 0, 63.7, 0.02, 0, 0, 0, 12.902339, 0.324, 0.02)
s = 63.7 < 63.746435269880614… = (R − 18 × 1.699998) h
```

`nonimplication` 否定了从这些实数约束推出目标的全称蕴含。`optimal_iff_cap` 对 0 ≤ b ≤ 0.001812725960232 证明可保证的最大一致下界系数恰为

```text
bestAt b = 7.296846177156140977267918 + 4.3635824526659232536982133520 × 12.9023389317
           − 11.4294179 b − 404.54593981000418 / 10^139.
```

因此，把 b 降到零后仍缺超过 0.149169 H。这里讨论的是代入所列不等式的极限。没有证明存在使这些变量同时取到反例数值的偶数。

当前 b = 0.001812725960232 时，`eventual_marked` 对所有充分大偶数证明 `Joint.Pooled N er` 和 `Budget64.rowFee N ≤ er`，其中 `1.70943620747486829983 < er < 1.70943620747486829984`。与 [R74MarkedGrid](../Marked/R74MarkedGrid.lean) 的 1.7094362074748683 相符。新增结果给出该标量接口的最优性、参数化反例和未取整系数。

当前筛和系数缺口严格介于 0.16988773454762939706 和 0.16988773454762939707 之间。`pooled_of_remaining_marked` 证明在逐点条件下，若下文 [remaining](GridLedger74.lean) 达到 **0.16988773454762939707 H** 就足够。这条加权三阶矩估计仍然开放。以下旧版本按输入范围保留。

## 分段退款与 144 格上界

[RefundGridLedger74.lean](RefundGridLedger74.lean) 联合 [144 格上界](../TripleGrid/)、[分段退款](../Refund/)、[未取整四阶矩](../Linear/R74CommonScale.lean) 和 [早期三阶矩估计](../Triple/)。核对基线为 [64db684](https://github.com/GFRIEND-Eunha-Yuju/1-plus-1.69/commit/64db68492a73dcf1b3016ebe82e5471d4d673865)。`RefundTail74.moments` 已使用退款，所以 `price` 只扣 11.4294179 倍的四阶矩，未重复加入退款。

- `realized` 证明对达到阈值并满足 `Prefix54.Uniform N` 的偶数，实际量满足 `JointLedger`。它在 [Grid](GridLedger74.lean) 之上同时保留分段退款的尾部和未代入三阶矩上界的筛和估计。
- `joint_witness` 验证下文的十元组仍成立，`joint_nonimplication` 否定从这些实数不等式到目标的全称蕴含。即使选择不同的 Bonferroni 截断，实际 `Joint.Pooled` 也必须通过 `pooled_iff_sum` 的完整筛和门槛。
- `sharp_iff` 证明该接口推出任意一致下界 `c h ≤ s` 当且仅当 `c ≤ sharp`。证明中 `approach_joint` 允许正的 u 任意接近零。该最优性只适用于列明的不等式。没有构造反例偶数，也没有排除从其余算术结构改进界的可能。

```text
sharp = 63.5749074197620405421514493068623490584
        − (359.97121000000418 + 11.4294179 × 3.9) / 10^139
1.70952732500658742074 < sharpEr = (R − sharp) / 18 < 1.70952732500658742075
0.17152785011857357334 < R − 18 × 1.699998 − sharp < 0.17152785011857357335
```

`eventual_pooled` 证明对所有充分大偶数有 `Joint.Pooled N sharpEr` 及 `Budget64.rowFee N ≤ sharpEr`。相对 [联合估计 1.709527360509444978](../Linear/JOINT.md)，增益来自把首段三阶矩的系数从 0.001608923366003996712 换为 0.00160891918284432。这里没有得到显式起点。 并行提交 [de708c7](../TripleGrid/Triples74Refund.lean) 也给出了向上取整的 1.70952732500658742075。本目录独立给出标量反例、最优性双向证明以及保留两项余量的条件定理。

### 还需证明什么

令 x 为普通密度乘积，e 为总误差，t、a 分别为首段与全体三阶矩。定义 [remaining](GridLedger74.lean) 为

```text
11.840306 (0.00160891918284432 x + 3 e − t)
+ 5.221366 (0.025164090197377 x + 3 e − a).
```

`pooled_of_remaining` 证明在上述逐点条件下，**若能证明 remaining ≥ 0.17152785011857357335 H**，就足以推出目标子命题。该下界为 OPEN。`necessary` 给出另一方向的限制，目标要求实际 S − price 超过 0.14916711825984924178 H。后者包括 remaining 和筛下界的额外余量，不能作为对 remaining 单独的要求。

[GridApplication74.lean](GridApplication74.lean) 把实际的 144 格估计接入 [GridLedger74.lean](GridLedger74.lean)。以下几节按输入范围列出较早的结果，均保留以便复核。

## 加入 R74 三阶矩和四阶矩后的结论

[CommonLedger74.lean](CommonLedger74.lean) 对应 [4fa4cc8](https://github.com/GFRIEND-Eunha-Yuju/1-plus-1.69/commit/4fa4cc854501ebd21f26865e960e8156fe75451e) 的 [共用密度估计](../Linear/R74CommonScale.lean) 和 [三阶矩估计](../Triple/R74TriplePooled.lean)。`realized` 对达到阈值并满足 `Prefix54.Uniform N` 的偶数证明 `Common` 的每个输入。它包含旧筛、两种三阶矩的上界、共用密度上下界、尾部筛、标记误差、四阶矩上界、退款的 4/11 下界及上界。具体范围以 `Common`、`Combined`、`Raw` 的字段为准。

`common_witness` 同时满足这些实数不等式，且违反目标。变量次序为 H、H/log N、退款、完整筛和、首段三阶矩、四阶矩、总误差、标记误差、共用密度乘积、全体三阶矩。

```text
(h, u, r, s, t, q, e, m, x, a)
  = (1, 10⁻²⁴⁰, 0.001, 63.6, 0.02, 0.00195, 0, 0, 12.902339, 0.324)
s = 63.6 < 63.746435269880614… = (R − 18 × 1.699998) h
```

`common_iff` 给出这个接口能一致推出的最大下界系数 `optimum`。正向通过 `approach_common` 构造一族 u 严格为正、趋近零的模型，反向直接组合不等式。对应误差参数的下限为

```text
1.70989534116644592580 < (R − optimum) / 18 < 1.70989534116644592581
```

`eventual` 对所有充分大偶数证明 `Joint.Pooled N ((R − optimum) / 18)`。相对 [R74 Linear 的结果](../Linear/) 只保留了更多有效位数。这个标量最优性结论允许实际整数上的筛和更大，也允许加入其他约束后进一步改进。

### 下一条需要的估计

`with_gain` 在 [R74CommonScale.combined](../Linear/R74CommonScale.lean) 中保留两项三阶矩上界的余量。由 [TripleReserve74.savings](TripleReserve74.lean) 定义

```text
G = 11.840306 (0.001608923366003996712 x + 3 e − t)
  + 5.221366 (0.025164090197377 x + 3 e − a).
```

- `pooled_of_savings` 证明在上述逐点条件下，若能证明 `G ≥ 0.17815214099602666450 H`，即可推出 `Joint.Pooled N 1.699998`。**这条 G 下界仍为 OPEN**。
- `necessary_gain` 证明若目标成立，实际 `S − base` 必须大于 `0.14916775725501559625 H`。这里 base 保留实际共用密度、退款、四阶矩和误差项。S − base 包括 G 和筛下界的额外余量。该必要条件不要求 G 单独达到此值。
- [TripleLedgerCountermodel74.lean](TripleLedgerCountermodel74.lean) 和 [TripleReserve74.lean](TripleReserve74.lean) 另行给出了只采用 [207e45c 的 Triple 估计](../Triple/) 时的反例、最优系数和充分条件。再加入分段退款和 144 格估计后使用最上面的 `JointLedger` 结论。

## 最小反例

[MinimalPooledNonImplication74.lean](MinimalPooledNonImplication74.lean) 直接导入 [Article169.Joint](../../Article169/Joint.lean)。`pooled_iff_sum` 证明了对任意 N，目标等价于完整筛和 S 满足

```text
(R - 18 × 1.699998) H ≤ S
R - 18 × 1.699998 = 44622504688916429880849833 / 700000000000000000000000
```

正向用 `Bonferroni.lower_le`，反向取全部小素数的个数作为截断阶数。因此更换截断阶数无法绕过这个必要条件。

`witness` 和 `current_ledger_does_not_imply_target` 取

```text
(h, u, refund, s) = (1, 10⁻²⁴⁰, 0, 63.6)
```

这里 h、u 和 s 分别对应 H、H/log N 和 S。反例保留 [K15.huge](../../Article169/K15.lean) 给出的限制 `0 < u ≤ h / 10^240`。旧示例的 `u = 1/10000` 在 h 取 1 时超出这个范围。`bound_iff` 证明标量接口 `Ledger` 所能一致保证的最大下界系数为

```text
63.55007878819338957544 − 447.6854255201258 / 10^139
```

[RawPooledInterface74.lean](RawPooledInterface74.lean) 在代入三元项上界前也给出反例。`raw_witness` 在上面的取值之外令三元矩为 0.02、四阶矩和总误差为 0。`raw_realized` 由项目中的实际估计证明输入条件，`raw_nonimplication` 排除仅凭这些不等式得到目标的推理。两个模型都没有给出实现这些标量的偶数。

## 仅用 R73 估计的结果

[PooledLedgerCheck74.lean](PooledLedgerCheck74.lean) 复用 [R73 的估计](../../R73/R73PooledSharperAudit.lean) 所用的 [R70A06.sieve](../../R71/R70A06.lean) 和 [R71A10.explicit_sharp](../../R71/R71A10.lean)，保留精度、对数项与退款项。`realized` 对达到阈值、满足 `Prefix54.Uniform N` 的偶数建立标量接口。

- `eventual` 通过 `Prefix54.eventual` 得到对所有充分大偶数的 `Joint.Pooled N 1.710906693427068031`。相对 R73 的 `1.710906694` 仅改善取整精度。这里没有得到显式起点。
- `refund_le_fourth` 使用逐项不等式 `choose(k−1,3) ≤ choose(k,4)`。`optimistic_shortfall` 再用 [四阶矩上界](../../R71/R71A14.lean)，证明固定代入三元项上界后，即使免除剩余误差扣款并保留全部退款和对数项，这个表达式仍比目标低超过 `0.1859478859602057 H`。这个上限只约束该表达式，真实的 S 可能更大。
- `pooled_of_triple_cap` 给出一条充分条件。若能把三元矩的上界改进到 `0.008814272644036686 H`，其余估计可沿用。此上界未证，另有补偿时可以放宽。

## 核验范围

最小反例的基线为 [dffba38](https://github.com/GFRIEND-Eunha-Yuju/1-plus-1.69/commit/dffba38c9e99fb84d319df2e726462a13b44fee2)，扩展使用 [207e45c](../Triple/)、[4fa4cc8](../Linear/)、[fee9738](../Refund/) 和 [a3fd2d9](../TripleGrid/)。Lean 4.36.0（`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）在独立输出目录编译了十个模块，复用了上游依赖对象。项目的 Mathlib 版本约定见 [R66](../../R66/README.md)。[72 条公理输出](declarations.txt) 仅含 Lean 三条标准公理，具体假设见定理类型。全库源码重建尚未核验，公开依赖情况见 [R73 记录](../../R73/public_branch_producer_graph_20261227.md)。

在本目录运行以下命令。先将 `LEAN_PATH` 指向已编译的 Article169、R70/R71、[R74 Triple](../Triple/)、[R74 Linear](../Linear/)、[R74 Refund](../Refund/) 、[R74 TripleGrid](../TripleGrid/) 和 [R74 Marked](../Marked/) 模块及其依赖，并将 `OUT` 设为单独的空目录。

```bash
set -eu
sha256sum -c SHA256SUMS
export LEAN_PATH="${OUT:?}:${LEAN_PATH:?}"
for mod in MinimalPooledNonImplication74 PooledLedgerCheck74 RawPooledInterface74 \
    TripleLedgerCountermodel74 TripleReserve74 CommonLedger74 \
    GridLedger74 GridApplication74 RefundGridLedger74 MarkedLedger74
do
  lean -j2 -M16000 -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=65536 \
    -o "$OUT/$mod.olean" "$mod.lean"
done
```
