# R74 · 联合筛下界的反例与适用范围

**OPEN**　目前这组标量估计不能推出 `Joint.Pooled N 1.699998`。真实整数上的该命题仍待证明。这里的 `er` 是筛误差参数。文章的因子指数固定为 `b170 = 349999/500000`，主定理还需要相应的计数估计。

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

## 实际下界能走到哪里

[PooledLedgerCheck74.lean](PooledLedgerCheck74.lean) 复用 [R73 的估计](../../R73/R73PooledSharperAudit.lean) 所用的 [R70A06.sieve](../../R71/R70A06.lean) 和 [R71A10.explicit_sharp](../../R71/R71A10.lean)，保留精度、对数项与退款项。`realized` 对达到阈值、满足 `Prefix54.Uniform N` 的偶数建立标量接口。

- `eventual` 通过 `Prefix54.eventual` 得到对所有充分大偶数的 `Joint.Pooled N 1.710906693427068031`。相对 R73 的 `1.710906694` 仅改善取整精度。这里没有得到显式起点。
- `refund_le_fourth` 使用逐项不等式 `choose(k−1,3) ≤ choose(k,4)`。`optimistic_shortfall` 再用 [四阶矩上界](../../R71/R71A14.lean)，证明固定代入三元项上界后，即使免除剩余误差扣款并保留全部退款和对数项，这个表达式仍比目标低超过 `0.1859478859602057 H`。这个上限只约束该表达式，真实的 S 可能更大。
- `pooled_of_triple_cap` 给出一条充分条件。若能把三元矩的上界改进到 `0.008814272644036686 H`，其余估计可沿用。此上界未证，另有补偿时可以放宽。

## 核验范围

基线为公开分支上的 [dffba38](https://github.com/GFRIEND-Eunha-Yuju/1-plus-1.69/commit/dffba38c9e99fb84d319df2e726462a13b44fee2)。使用 Lean 4.36.0（`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）。项目的 Mathlib 固定版本见 [R66](../../R66/README.md)。三个新模块在独立输出目录编译，使用已有的依赖对象。[16 条公理输出](declarations.txt) 仅含 Lean 的三条标准公理，具体假设见各定理的类型。全项目从源码重建尚未核验，公开依赖情况见 [R73 记录](../../R73/public_branch_producer_graph_20261227.md)。

在本目录运行以下命令。先将 `LEAN_PATH` 指向已经编译好的 Article169 与 R70/R71 依赖，并将 `OUT` 设为单独的空目录。

```bash
set -eu
sha256sum -c SHA256SUMS
export LEAN_PATH="${OUT:?}:${LEAN_PATH:?}"
for mod in MinimalPooledNonImplication74 PooledLedgerCheck74 RawPooledInterface74
do
  lean -j2 -M16000 -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=65536 \
    -o "$OUT/$mod.olean" "$mod.lean"
done
```
