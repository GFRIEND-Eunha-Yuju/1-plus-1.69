# 四组配对下的筛和与计数预算

**筛误差已达标，文章的无条件计数和整数表示仍然 OPEN。**
[四组配对的原证明](../SieveBounds/R74PairGrid.lean) 来自并行提交
[baa685d2](https://github.com/GFRIEND-Eunha-Yuju/1-plus-1.69/commit/baa685d23e67d51759f9a71f4c7fa6125d025a91)。
已从该提交的公开源码重新编译 R74PairGrid 并核对 `target`。
[MomentPair74.pooled](MomentPair74.lean#L12) 同时提取对所有充分大偶数成立的两个结论

    Joint.Pooled N 1.699998
    Budget64.rowFee N ≤ 1.627828987382673562.

这里没有 GRH 或额外筛估计假设。筛误差参数 er 与余因子指数
`b170 = 349999/500000` 含义不同。前缀均匀性的显式起点尚未由此给出。

## 费用还差什么

[budget_iff](MomentPair74.lean#L26) 把四组配对所得计数充分条件等价地写成

    Peak66.pending N + adjustment N ≤ allowance N.

`Peak66.pending` 已扣除 5.3207547 倍的实际返还和 232.190749692 H/log N。
[adjustment](MomentPair74.lean#L21) 补回两条估计中对数项的差额，并计入 469.11068400000018 倍的总误差。
[allowance](MomentPair74.lean#L17) 保留带标记的误差和首带三阶上界未用掉的余量。
这个等价关系针对预算检验。实际计数可能更大。

* [count_of_budget](MomentPair74.lean#L33) 只需阈值、偶性和上述预算。
  [count_of_moments](MomentPair74.lean#L39) 允许用 R64A01 的四阶与五阶矩下界代替实际返还。
* [eventual_of_pending](MomentPair74.lean#L59) 还原成一个足够的解析估计
  `∀ᶠ N : ℕ in atTop, Even N → Peak66.pending N ≤ 65.04541559034849001137 * H N`。
  若此上界成立，则对充分大偶数有 `3439258/10^12 * H N < D b170 N`。
  旧的 [MomentTail74](MomentTail74.lean#L87) 只接受系数 63.56443618。
  新预算更宽，但这项上界本身尚未证明。

## 固定二阶项的独立对照

四组配对改变了下文固定的二阶估计，因此不受十个系数的局限约束。
下文中的三阶充分条件仅供旧路线对照，已不再是证明筛误差达标的必需步骤。

[MomentActual74.eventual](MomentActual74.lean#L84) 将逐点切换证明接入已公开的
[144 格三阶估计](../TripleGrid/Triples74.lean) 和 [带标记的四阶估计](../Marked/R74Quartic.lean)，
得到对充分大偶数成立的 `Joint.Pooled N 1.7094362074748683` 和同值行误差上界。
这复核了 [MarkedGrid](../Marked/R74MarkedGrid.lean) 的结果。逐点切换也见于
[Refund](../Refund/README.md)。独立的 [Envelope](../Envelope/README.md) 提供更紧的筛误差。
下文给出限制调系数法的定理和可接入的实际计数估计。

## 十个系数能否补足缺口

[MomentPrice74.Fits](MomentPrice74.lean) 要求新的扣款对所有非负命中数 z,x,y 且
z+x+y ≤ 11 都能由 Tail70 和 Tail66 两条逐点下界的较大值支付。两条下界的二阶系数不变。
在整数单位中，Tail66 扣去固定的非负预留费 p。Shift 包含总三阶项、侧项、首带三阶项、
六个混合或单带三阶项和首带四阶项的系数增量。增量可以为任意实数，每单位为 10⁻⁷。
price 计算按固定上界折算时 H 项扣款的增量。正值会降低筛和下界。

* [optimal](MomentRange74.lean#L63) 证明固定 p = 219681 × 55 时，
  对每个 0 ≤ q ≤ 0.001812725960232，所有满足 Fits 的增量都使 price ≥ 0。
  这里 q 是首带四阶上界的 H 系数。十组整数命中数约束给出右端点的证明，九组给出左端点。
  对中间值按四阶系数增量的符号使用对应端点。
* [any_fee](MomentRange74.lean#L71) 允许任意非负整数 p，甚至 p = 0。
  此时 price > −13/10¹¹。[barrier](MomentRange74.lean#L97) 证明整个区间内，
  即使将 q 取成零，调整后的主系数距离 R − 18 × 1.699998 仍超过 0.14916。
* [envelope_gap](MomentRange74.lean#L103) 代入 [GridEnvelope74](../Envelope/GridEnvelope74.lean)
  使用的 q = 0.0018127252336441469372391，主系数差仍超过 0.16988772611315。
  这里按精确有理数核对该系数，没有把另一份工作中的估计当作新公理。

这些结论只约束上述逐点比较模型的主系数。它们没有给实际筛和设上界。
若利用具体命中数的分布、不同预留项或更强的解析估计，需要重新检查模型。

## 实际计数的剩余义务

令 W 为对幸存素数求和的全部三阶组合数，T 为首带三阶组合数，Q 为首带四阶组合数。
[raw](MomentActual74.lean#L23) 在 `threshold ≤ N` 和 `Even N` 下证明

    gross N − (5.221366 W + 11.840306 T + 11.4294179 Q) ≤ Budget64.S N.

[certificate_iff](MomentActual74.lean#L33) 给出用这条下界到达目标的准确条件。
令 H = H N，在前缀均匀条件下，以下任一估计都足够。

* [联合扣款](MomentActual74.lean#L45) 为 5.221366 W + 11.840306 T + 11.4294179 Q ≤ 1.79187170283017778221 H。
* [全部三阶计数](MomentActual74.lean#L55) 为 W ≤ 0.292138592096755777 H。
  这里使用已有三阶网格和四阶估计处理 T 与 Q。

两项均未证明。[eventual_of_all](MomentActual74.lean#L66) 已将后一项接到充分大偶数上的目标筛误差和行误差。
还需独立处理计数费用。没有从筛误差直接推出文章主定理。

## 原始组合与对照

[MomentJoint74.eventual](MomentJoint74.lean#L53) 证明对所有充分大的偶数 N 有
`Joint.Pooled N 1.709527360509496` 和 `Budget64.rowFee N ≤ 1.709527360509496`。
与 [R73](../../R73/R73PooledSharperAudit.lean) 相比，误差下降 0.001379333490504。
与 [R74 Triple](../Triple/R74TriplePooled.lean) 相比，下降 0.00057825531816688。
与 [R74 CommonScale](../Linear/R74CommonScale.lean#L87) 的 1.709895341166445926 相比，
下降 0.000367980656949926。


## 条件和改进

记 H 为 `H N`，S 为 `Budget64.S N`，T 为 `Base58.triples N`，
Q 为 `Quartic70.fourth N`，F 为 `Third58.refund N`，
E 为 `Charge55.totalErr N`，u 为 H / log N。

在 `threshold ≤ N`、`Even N` 和 `Prefix54.Uniform N` 下，
[MomentJoint74.lower](MomentJoint74.lean#L37) 给出

    63.574906780709701 H + 56.51257543029838 u < S.

`Prefix54.eventual` 可用于充分大的 N，未给出该条件的显式起点。
目标误差对应的主系数为 R − 18 × 1.699998 = 63.746435269880614…。
仅比较 H 的系数还差约 0.171528489170913。实际的 S 可能更大。

1. [MomentPool74](MomentPool74.lean) 直接组合 `R64A01.moment_lower` 与
   `R73PooledSharperAudit.sharp_sum_lower`。两项同为 S 的下界，只能取较大值。
   [direct_max](MomentBudget74.lean#L15) 证明上述条件下较大值恰好是 R73 的结果。
2. 令 Mₖ 为首带命中数的第 k 个二项矩，C = max(4Q/11, Q − M₅)。
   Q = M₄，且 C ≤ Q。固定 R73 三阶上界后，保留 C 得到的下界表达式为
   L = 63.55007878819338957544 H + 232.26573920932482 u + 5.3207547 C − 447.6854255201258 E。
   [shortfall](MomentPool74.lean#L54) 证明 L + 0.185947885959 H 仍小于目标。
   这只排除了该表达式。其原因是 [R71A14.bound_refined](../../R71/R71A14.lean#L108)
   已经给出 Q ≤ 0.0019562254443 H + 3.9 E。
3. [MomentTail74](MomentTail74.lean) 保留四阶扣款，再用 F ≥ 4Q/11 抵消一部分。
   [MomentSwitch74](MomentSwitch74.lean) 在每个实际幸存素数上选取估计。
   首带命中数 z ≤ 4 时有 binom(z,4) = binom(z−1,3)，其中减法为自然数减法。
   z ≥ 5 时，通过 Lean 内核计算检查 84 个满足总命中数至多 11 的三元组。
   Tail66 的增益覆盖两种预留项的差额及剩余四阶扣款。
4. [MomentNet74.moments](MomentNet74.lean#L13) 同时处理 BP16 和 Third58 的返还。
   四阶净扣款从 16.7501726 Q 降至 11.4294179 Q。此处没有单独断言 F ≥ Q。
   [MomentJoint74](MomentJoint74.lean) 接入 R74 Triple 的公共质量估计，
   将两笔返还合并后只使用一次。

## 仍需证明的估计

设 A = R − 18 × 1.699998。[residual_iff](MomentBudget74.lean#L66)
给出两条保留实际矩的下界中至少一条达到目标的充要条件

    min(16.4389292 T − 5.3207547 F − (63.8925268484614555 − A) H,
        11.840306 T + 11.4294179 Q − (63.84305664619988 − A) H)
      ≤ 232.190749692 u − 419 E.

这对实际筛和达到目标是充分条件。更便于逐项研究的单一充分条件是
[对所有充分大偶数证明 T ≤ 0.00888692790165684 H](MomentBudget74.lean#L96)。
现有 [explicit_tight](../Triple/R74TriplePooled.lean) 给出
T ≤ 0.020758875399581371646 H + 3 E。缺失的上界没有作为公理引入。

计数可走独立路线。在上述三个逐点条件下，[count_of_bill](MomentJoint74.lean#L65)
还需要 `Sharp54.bill N ≤ 63.5748448740477 H + 56.51257543029838 u`。
另有 [count_of_pending](MomentTail74.lean#L87) 接受
`Peak66.pending N ≤ 63.56443618 H`。pending 已扣除返还，两条预算不可混用。

## 检查与复现

Lean 4.36.0，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。
[项目配置](../../lakefile.toml) 锁定 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。
十一个证明模块与三个审计模块均从新源码编译通过，复用了已有上游编译对象。
首次检查对照 [207e45c4](https://github.com/GFRIEND-Eunha-Yuju/1-plus-1.69/tree/207e45c4cd615d8c6f7a53f34f959b05c6b2c07f/paper) 核对了 22 份上游源码的哈希。
[R73 更新](https://github.com/GFRIEND-Eunha-Yuju/1-plus-1.69/commit/4fa4cc854501ebd21f26865e960e8156fe75451e) 保留了 `sharp_sum_lower` 的类型。
使用该版本的 R73 重新编译直接引用它的 MomentPool74 和最终审计模块，复用其余五个中间模块，42 条输出与首次检查一致。
未重建全部依赖，未独立核实每个缓存对象对应的源码版本。
另核对了 34466cc7 中 Triples74 和 R74Quartic 两份新增依赖的源码哈希。
另以公开源码 R74PairGrid.lean（SHA-256 为 dd2fb525ad925a40501ade2d29f58e8a64eab43a7b982bab0cce593ea2977666）短时重新编译验证四组配对入口。
[原始审计](AuditMoment74.lean)、[网格审计](AuditMomentGrid74.lean) 和[配对审计](AuditMomentPair74.lean) 共检查 14 个接口，输出本目录 67 条公开定理及上游 R74PairGrid.target 的公理依赖。
`MomentSwitch74.high` 无公理依赖，其余 67 条只依赖 propext、Classical.choice 和 Quot.sound。

先构建 R64、R66、R71、R73 和 R74 的 [Triple](../Triple/README.md)、[TripleGrid](../TripleGrid/README.md)、[Marked](../Marked/README.md)、[SieveBounds](../SieveBounds/README.md) 所需的上游模块及 R74PairGrid。
从本目录执行下列命令。BUILD 指向空的外部目录，LEAN_PATH 应包含这些上游模块及 Mathlib 的编译目录。

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
: "${BUILD:?set BUILD to an empty external directory}"
: "${LEAN_PATH:?set LEAN_PATH to the upstream dependencies}"
mkdir -p "$BUILD"
export LEAN_PATH="$BUILD:$LEAN_PATH"
for m in MomentPool74 MomentTail74 MomentSwitch74 MomentNet74 MomentJoint74 MomentBudget74 AuditMoment74 \
         MomentPrice74 MomentGrid74 MomentActual74 MomentRange74 AuditMomentGrid74 \
         MomentPair74 AuditMomentPair74
do
  lean -j2 -M22000 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    --tstack=1048576 -o "$BUILD/$m.olean" "$m.lean" > "$BUILD/$m.log" 2>&1
done
grep -h "^'Article169\." "$BUILD/AuditMoment74.log" "$BUILD/AuditMomentGrid74.log" \
  "$BUILD/AuditMomentPair74.log" | diff -u declarations.txt -
```
