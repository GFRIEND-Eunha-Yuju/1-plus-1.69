# 逐偶数联合筛和表示数下界

**无条件证明了充分大偶数上的联合筛估计。文章的表示数下界仍待证明。** 本目录中的 `b170 = 349999 / 500000`。目标是对每个满足 `E 7 14000 ≤ N` 的偶数证明 `D b170 N > (3439258 / 10^12) H N`。最终入口 [Close75.printed](Close75.lean#L96) 仍要求逐点证明 [Remaining](Close75.lean#L68) 中的至少一个不等式。

## 已通过 Lean 的结果

下表中 `S = Budget64.S N`，`D = D b170 N`，`H = H N`。前三行是对所有充分大的偶数的无条件定理。最后两行是从文章阈值起的逐点定理。

| 结论 | 入口 |
|---|---|
| `S > 65.04547779206312064896 H`，`rowFee ≤ 1.627828970989860749`，并有 `Joint.Pooled N 1.699998` | [Pool75.eventual](Pool75.lean#L69) |
| `D > 0.6284429378743806 H − C`，`D > 0.6258324242046000 H − Rank70.debit N` | [Count75.eventual](Count75.lean#L85) |
| `18 D > 65.04547779206312064895 H − B`，`18 D > 41.21265658718690195539 H − L` | [Count75.eventual](Count75.lean#L85) |
| `S ≥ 65.04547779206312064897 H − 55.334241100001585040524 totalErr N` | [Pool75.floor](Pool75.lean#L40) |
| 若 `totalErr N ≤ 0.023476286949247946 H`，则 `Joint.Pooled N 1.699998` | [Pool75.pooled_of_error](Pool75.lean#L47) |

[Joint.Pooled](../../Article169/Joint.lean#L91) 中的实数控制行误差。指数由 `b170` 固定。即使所有行满足误差要求，转到表示数时还要扣除真实费用。上表的 `C` 是 [Count75.cost](Count75.lean#L21)，即 `Reduction74.cost N − Rank75.credit N`。后者包括秩四剩余权重、未用的单锚点侧因子和重复命中。[Rank75.nonneg](Rank75.lean#L32) 保证抵扣非负。沿用 [上一轮](../../R74/Joint/README.md) 较大的原费用时，系数也从 `0.618583939465747` 提高到了 `0.6284429378743806`。

`B = Sharp54.bill N` 包括高秩费用和非对角计数。`L = Count75.low N` 只保留秩三、秩四、非对角素数对和相应抵扣。秩五至七的合计上界已经用 [Next75A10.high](Next75A10.lean#L196) 支付，非对角区域的下端点见 [Side75A09.window](Side75A09.lean#L119)。

## 估计如何合并

- [Next75A17.joint_error](Next75A17.lean#L156) 对二元组和三元组共同证明模数注入。保留全部修正项时，`totalErr` 的系数由 [406.23197820000018](Side75A17.lean#L399) 降到 [142.535878900000351520237](Next75A17.lean#L629)。舍去一部分正项后，可用表中的 55.3342 系数。
- [001](Moment75.lean#L99)、[003](Next75A13.lean#L496)、[004](Next75A02.lean#L237) 的下界分别为 `0.00936324720795 H`、`0.00033337898 H`、`0.00000297601 H`，每项另减 `3 totalErr N`。[Incidence75.aggregate](Incidence75.lean#L304) 把三个标签与原有混合矩放入同一个逐素数不等式，在锚点数为五且侧因子多时使用实际指数和上界。
- [Next75A14.short_raw](Next75A14.lean#L444) 细分伴随素因子的区间。[Rank75.floor_count](Rank75.lean#L51) 合并上述估计并保留对数项、所有分布误差和可用抵扣。[Count75.joint](Count75.lean#L69) 在代入三次矩数值之前将其消去。
- [Close75.remove_edges](Close75.lean#L23) 结合 [下段](Next75A01.lean#L331)、[相邻两带](Next75A18.lean#L301) 和 [高端](Next75A05.lean#L301) 的估计，余下的有序素商只需考虑侧指数至少 0.15175 且水平低于 0.55249 的部分。公共配对费用仍保留。
- [011](Next75A19.lean#L492) 给出了新的正主项。[Close75.isolated](Close75.lean#L62) 隔离单锚点时要再减两倍的 [0011](Next75A15.lean#L289)。现有独立上界不足以保证净正收益。
- [Next75A20.budget_iff](Next75A20.lean#L69) 说明对带符号费用直接给上界会重新要求短表示数下界。同文件的 `Model.parity_trade` 只对指定有限模型成立。

## 尚未解决的部分

[Close75.obstruction](Close75.lean#L109) 说明在充分大的偶数上，若文章计数下界失败，则以下各式必须同时成立，另有一个联合不等式。

| 费用 | 失败所需的严格下界 |
|---|---|
| `C` | `0.6284394986163806 H` |
| `Close75.middle N` | `0.5862920629293806 H` |
| `Rank70.debit N` | `0.6258289849466000 H` |
| `B` | `65.04541588541912064895 H` |
| `L` | `41.21259468054290195539 H` |

尚未证明这些不等式不能同时成立。要覆盖文章的显式阈值，还须用保留分布误差的 [逐点版本](Close75.lean#L68)。`Ux17.bv_l1` 和 `Prefix54.eventual` 没有在这里给出相应显式起点。未用 GRH、未审稿文章或任何外部筛估计充当这一步的证明。公开的 [主仓库接口](Close75.lean#L99) 仍带 `Remaining N`。本次也没有证明全偶数的 1+1.9996。

## 复核

使用 Lean 4.36.0，编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。[项目配置](../../lakefile.toml) 指定 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。本次使用已有上游对象，Mathlib 缓存未提供可独立核对的 Git HEAD。没有做整个项目的全新构建。

在空输出目录重编 53 个模块，包括两轮各 20 份并行工作、6 个合并模块、[审计模块](Audit75.lean) 和 6 个此前的上游文件。对 [510 个公开声明](declarations.txt) 逐个运行公理检查，只发现标准公理。另用 `leanchecker -v` 逐模块回放上述 53 个模块，全部通过。DistriLake 0.2.0 另以单节点 12 路并行重编其中 48 个模块。Nero-Lean 的 `join.py` 用 [join.json](join.json) 检查 `Pool75.pooled_of_error` 的完整类型和下游调用。审计没有消除定理签名中的假设。

运行时保留本仓库的相对路径。准备好 [平铺上游模块](upstream.tsv)、[R74 联合筛](../../R74/Joint/)、[R74 支持模块](../../R74/SieveBounds/) 及其余按命名空间组织的项目与 Mathlib 依赖。将它们的对象目录放入 `LEAN_PATH`，将 `BUILD` 设为新的绝对路径。从本目录执行下列命令。

```bash
export JOBS=3
python3 replay.py
bash check-kernel.sh
LEAN_PATH="$BUILD:$LEAN_PATH" lean -j2 --tstack=1048576 Trace75.lean
```

[Trace75.lean](Trace75.lean) 沿六个定理的类型和导入环境可读的证明体遍历依赖，结果见 [trace.txt](trace.txt)。每个根各自去重。该诊断单独运行，不计入 53 个编译模块。
