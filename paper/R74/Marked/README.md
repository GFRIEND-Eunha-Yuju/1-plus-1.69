# 四阶矩的逐素数递推与联合筛误差

对所有充分大的偶数 `N`，[R74MarkedGrid.eventual](R74MarkedGrid.lean)
给出 `Joint.Pooled N 1.7094362074748683` 和
`Budget64.rowFee N ≤ 1.7094362074748683`。
这个参数衡量筛误差，计数问题中的 `b170 = 349999 / 500000` 保持原值。
这里没有证明无条件的文章计数下界，也没有给出新的显式起点。

## 四阶矩上界

记 `Q = Quartic70.fourth N`，`F = Third58.refund N`，
`T = Base58.triples N`，`E = Charge55.totalErr N`，`H = H N`。
在 `threshold ≤ N` 和 `Even N` 两个条件下，
[R74Quartic.bound](R74Quartic.lean) 将
[R71A14.bound_refined](../../R71/R71A14.lean) 中的
`0.0019562254443 H + 3.9 E` 降到

    Q ≤ 0.001812725960232 H + 3.9 E.

令 `g(p) = V04.size N p - ordinary`，`w = 0.105 - ordinary`，
`d(k) = 0.079899 + k w`。对首带中大小为 k 的素数集合 t 定义

    C₀(t) = 1 / d(0)
    Cₖ(t) = (1 + ∑_{p ∈ t} g(p) Cₖ₋₁(t ∖ {p})) / d(k).

因为 `0 ≤ g(p) ≤ w`，每次移去 p 后，递推的分母至多等于原来的分母。
[R74Marked.reciprocal](R74Marked.lean) 由归纳得到
`1 ≤ (d(k) - ∑ g(p)) Cₖ(t)`。
[R74Marked.mark](R74Marked.lean) 先对被取出的素数求和，使用互素性拆分欧拉函数，
然后把非负的剩余项放宽到全部大小为 k−1 的子集。
因此当 `M = 0.187682164` 和 `L = 0.00163340617768` 时，
带权和以 `B₀ = 1 / d(0)` 和
`Bₖ = (M^k / k! + L Bₖ₋₁) / d(k)` 为上界。
[cover_sum、factor 和 integrated](R74Quartic.lean) 将递推接入四阶窗口。
`Cut70.upper` 的支撑范围与余项系数均保持原值。

## 正性究竟来自哪里

设 A 为 [exactThree](R74RefundCredit.lean) 记录的恰好命中三次的点数。
对每个 `threshold ≤ N`，有

    (T − A) / 4 ≤ F ≤ 8 (T − A) / 11,     4 Q / 11 ≤ F ≤ Q.

[AuditMarked74](AuditMarked74.lean) 证明 F、T−A、Q 中任意一个存在逐充分大偶数的
正比例下界，当且仅当另两个也有这样的下界。单独 F 的正比例下界仍然开放。
`saturated` 使用 [R64A01.countermodel](../../R64/R64A01.lean) 构造匹配零至三阶矩的抽象直方图。
该直方图的三阶矩可以全由恰好命中三次的点贡献，四阶矩和退款都为零。
这项限制只涉及矩信息，不断言该直方图能由真实的素数集合实现。

以旧上界 `U = 0.0019562254443 H + 3.9 E` 为基准，两个不同的比较为

* [positive_credit](R74RefundCredit.lean#L78) 证明
  `5.3207547 F + 16.7501726 (U − Q) > 0.0059109393707741 H`。
* [joint_credit](R74RefundPooled.lean#L17) 在 [RefundTail74.moments](../Refund/RefundTail74.lean#L70) 已合并两项退款后证明
  `11.4294179 (U − Q) ≥ 0.0016401155718475640172 H`。

这两项增益有重叠。最终证明只使用第二项，保留 [R74 Triple](../Triple/README.md) 的共同尺度。
[36 格估计](R74RefundPooled.lean#L70) 给出 `1.70943624297772586`。
[144 格估计](../TripleGrid/Triples74.lean) 将首带三阶矩在共同尺度上的乘数降至 `0.00160891918284432`。
[R74MarkedGrid.shared](R74MarkedGrid.lean) 单独替换该项，再用 [R71A08.base_tight](../../R71/R71A08.lean) 作下界。

## 剩余条件

[raw](R74MarkedGrid.lean#L25) 对每个达到阈值的偶数保留
`+3.169811299999 markedErr − 404.54593981000418 E`。
[lower](R74MarkedGrid.lean#L32) 加入 `Prefix54.Uniform N` 后得到

    Budget64.S N > 63.57654753533298471729 H + 56.51257606934981923 H / log N.

`Prefix54.eventual` 只给出充分大时的结论。
相对 [RefundTailPooled74](../Refund/RefundTailPooled74.lean) 的误差界 `1.7095273605094952`，合计下降 `0.0000911530346269`。
固定新四阶界，改用 144 格的贡献为 `0.00000003550285756`。
固定 144 格，相对 [Triples74Refund](../TripleGrid/Triples74Refund.lean) 的误差界 `1.70952732500658742075`，本次下降 `0.00009111753171912075`。
若选择 `er = 1.699998`，所需主系数与上述主系数相差
`0.1698877345476293982` 至 `0.1698877345476293983`，
见 [gap](R74MarkedGrid.lean)。这是两个系数的差，不是对实际和的上界。
[count_of_bill](R74MarkedGrid.lean) 仍需假设

    Sharp54.bill N ≤ 63.57648562867098471728 H + 56.51257606934981923 H / log N.

## 验证与复现

本目录沿用项目的 Lean 4.36.0，编译器提交为
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。
[项目配置](../../lakefile.toml) 指定 Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。
[upstream.sha256](upstream.sha256) 记录本次从源码重编的 10 个上游文件。
144 格网格证书及更深层的依赖复用了已编译对象，未独立认证全部缓存的版本或重建全仓。

在已配置上游对象的环境中，将 `LEAN_PATH` 指向这些对象及其依赖目录。
`RefundTail74`、`Triples74`、`R74TriplePooled`、`R64A01`、`R71A13`、`R71A14` 需可导入。
从本目录运行下列命令。脚本在空目录中编译五个模块和独立审计模块，
再逐行核对 [38 条公理记录](declarations.txt)。

```bash
sha256sum -c SHA256SUMS
BUILD="$(mktemp -d)" bash replay.sh
```
