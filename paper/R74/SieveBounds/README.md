# R74 联合筛的线性系数审计

**对所有充分大的偶数，已证 `Joint.Pooled N 1.699998`。** 见 [R74PairGrid.target](R74PairGrid.lean)。同一计算还给出更小的行误差上界 `1.627828987382673562`。这两个数在这里都是 `Joint.Pooled` 的误差参数，因子指数仍为 `b170 = 349999/500000`。文章的计数定理和整数表示尚未由此推出。

## 可以直接复核的结论

用 H 表示 `H N`，S 表示 `Budget64.S N`，E 表示 `Charge55.totalErr N`。S 是完整的普通筛和。由 [Joint.full_lower](../../Article169/Joint.lean)，选择全部小素数的个数作为截断阶数即可把 S 的下界转换成联合筛结论。

| 定理 | 输入 | 结论 |
| --- | --- | --- |
| [R74PairGrid.finite](R74PairGrid.lean) | `threshold ≤ N`，`Even N` | `65.0454774969924900113899303792814504584 H + bonus − 469.11068400000018 E ≤ S` |
| [R74PairGrid.lower](R74PairGrid.lean) | 同上，另有 `Prefix54.Uniform N` | `65.04547749699249001138 H < S` |
| [R74PairAudit.eventual_blend](R74PairAudit.lean) | 所有充分大的偶数 | `(R − 18 × 1.699998) H < 63.74747219020361277449 H < S` |
| [R74PairGrid.eventual](R74PairGrid.lean) | 所有充分大的偶数 | 强下界、两个 Pooled 结论以及 `Budget64.rowFee N ≤ 1.627828987382673562` |
| [R74PairAudit.of_error](R74PairAudit.lean) | 在印刷阈值以上，另给 `E ≤ 0.00276915932938307454 H` | `Joint.Pooled N 1.699998` |

[Prefix54.eventual](../../Route54/Prefix54.lean) 在充分大范围消去逐点前缀输入。这里没有证明该输入从 `E 7 14000` 起处处成立。所有最终的 eventual 结论都不要求 GRH。

## 原来的四项怎样组合

[R70A06.sieve](../../R71/R70A06.lean) 对 H、H / log N、退款 F、总误差 E 和首带三元矩 T 的系数依次为

```text
63.89133247382543, +232.26573920932482, +5.3207547, −398.3686379201258, −16.4389292.
```

把 [Triples74.explicit_tight](../TripleGrid/Triples74.lean) 的 T 上界代入，误差的扣款变为 `398.3686379201258 + 3 × 16.4389292 = 447.6854255201258`。这一路给出 `63.55007967811129503801 H < S`。即使把退款按四阶矩上界计到最大，代入后的下界表达式也小于 `63.560488273837894 H`，见 [direct_grid_ceiling](R74Frontier.lean)。它没有给 S 本身设上限。

新增的有效输入是配对估计。并行工作中已有的 [Pair74](Support/Pair74.lean) 与 [Tail74](Support/Tail74.lean) 提供了四个实际块的下界和一份同时扣除所有费用的矩不等式。本目录的 [R74PairGrid](R74PairGrid.lean) 直接调用这些输入，与 [144 格三元矩](../TripleGrid/Triples74.lean) 共用同一个密度。它没有导入 Pool74 或 Count74。

| `Anchor57.block N i` | Pair74.lower 的 H 系数 | Tail74.reserve 权重 |
| --- | ---: | ---: |
| i = 4 | 0.11896954788 | 1.8370622 |
| i = 5 | 0.17077537428 | 4.2307288 |
| i = 6 | 0.15352672811 | 5.0943396 |
| i = 7 | 0.08029428220 | 4.8490566 |

每块扣 3 E，加权合计至少 `2.112527563371992076 H − 48.0335616 E`。整套权重必须随 `Tail74.moments` 一起使用。两条支付同一筛和的下界可以取凸组合。[blend](R74PairGrid.lean) 给原线权重 0.868，给新线权重 0.132，所得系数超过精确目标 `R − 18 × 1.699998 = 63.746435269880614…`。把后者的权重降至 0.131 时，这两个舍入下界的组合就不够了。[weights](R74PairAudit.lean) 在 ℚ 上检验了两种选择。单独使用新线给出本次更高的下界。

## 旧输入能保证多少

[R74Refund](R74Refund.lean)、[R74LinearScope](R74LinearScope.lean)、[R74Envelope](R74Envelope.lean) 和 [R74Frontier](R74Frontier.lean) 记录增加四个配对块以前的计算。[R74Coefficients](R74Coefficients.lean) 只需 Mathlib，独立核对有理数。旧系统采用 `R74CommonScale.fourth` 的四阶上界。其他版本的四阶上界及新的配对约束没有写入该系统。

`R74Refund.realized_system` 将真实量映射到所列标量约束。`optimal_iff` 证明这组约束能够统一保证的最大系数恰好为

```text
63.5749074197620405421514493068623490584 − 404.54593981000418 / 10^139.
```

标量边界族不要求存在实现它的整数 N。其作用是排除仅在这组约束内重新配权的方案。新配对估计提供了旧模型没有包含的信息。

## 计数尚缺的条件

[Sharp54.account](../../Route54/Sharp54.lean) 还要扣除角度和排除项。[eventual_bill](R74PairAudit.lean) 保留了实际扣款，给出对充分大偶数的充分条件

```text
Sharp54.bill N ≤ 65.04541559034849001137 H + R74PairGrid.bonus N
    ⇒ (3439258 / 10^12) H < D b170 N.
```

本次没有证明该扣款上界。逐点版本 [count_of_bill](R74PairGrid.lean) 还保留显式分布误差。

## 核验与复现

使用 Lean 4.36.0，编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。Mathlib 的项目锁定值见 [lakefile.toml](../../lakefile.toml)，为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。[inputs.sha256](inputs.sha256) 记录 35 个关键上游源文件的哈希，按文件名列出。其中 15 个配对模块按原始源码放在 [Support](Support/)，它们的 16 个上游声明另见 [公理记录](support-declarations.txt)。这些模块沿用已有证明。新模块使用现成的上游对象，在独立输出目录编译。[审计模块](AuditSieveBounds74.lean) 另行核对结论类型和 [61 条声明的公理](declarations.txt)。七个证明模块各自通过普通 `leanchecker -v`。本次没有从空缓存重建整个公开项目，也没有从所有传递依赖的源码验证缓存来源。

下列命令从本目录执行。请将 `LEAN_PATH` 指向已有的 Mathlib、Article169 和项目依赖对象，包括 R71、R74/Triple、R74/TripleGrid和 R74/Linear。单独复算 R74Coefficients 时只需要 Mathlib。若已编译同一份 Pair74 和 Tail74，可跳过 Support 编译。请给 BUILD 和依赖目录使用绝对路径。

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
: "${BUILD:?choose an empty output directory}"
: "${LEAN_PATH:?supply the compiled upstream modules}"
mkdir -p "$BUILD"
test -z "$(ls -A "$BUILD")"
export LEAN_PATH="$BUILD:$LEAN_PATH" LEAN_NUM_THREADS=2
(
  cd Support
  for m in Pair74 Tail74Base Tail74Cert{0..11} Tail74
  do
    lean -j2 -M32768 -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=1048576 \
      -o "$BUILD/$m.olean" "$m.lean" > "$BUILD/$m.log" 2>&1
  done
)
mods=(R74Coefficients R74Refund R74LinearScope R74Envelope R74Frontier R74PairGrid R74PairAudit)
for m in "${mods[@]}" AuditSieveBounds74
do
  lean -j2 -M24000 -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=1048576 \
    -o "$BUILD/$m.olean" "$m.lean" > "$BUILD/$m.log" 2>&1
done
grep "^'Article169\." "$BUILD/AuditSieveBounds74.log" | diff -u declarations.txt -
for m in "${mods[@]}"
do
  leanchecker -v "$m"
done
```
