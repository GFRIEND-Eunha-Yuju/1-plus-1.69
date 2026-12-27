# R79 联合筛下界与逐偶数计数条件

**仍未得到无条件的 `1+1.699998`。** 已证明充分大偶数上的联合筛下界，也改进了从原文阈值起逐偶数成立的误差估计。原文要求每个偶数 `N ≥ E 7 14000` 都满足 `D(b170,N) > (3439258 / 10^12) H(N)`，其中 `b170 = 349999 / 500000`。这一步还需要 [Close79.Remaining](Close79.lean#L16-L27)。

[Close79.printed](Close79.lean#L40-L41) 的类型为
`(∀ N, Even N → threshold ≤ N → Close79.Remaining N) → Statement312`。
[public_point](Close79.lean#L43-L51) 在同一点的条件下给出公开定义中的计数下界和 `LiLiu` 表示。把 `Close79.printed` 直接赋给 `Statement312` 会出现类型错误。本轮没有证明全偶数的 `1+1.9996`。

## 联合筛

以下记 `S = Budget64.S N`，`E₀ = Charge55.totalErr N`，`L = log N`，`H = H N`。`Joint.Pooled` 的第二个参数是行误差额度。余因子幂指数始终是 `0.699998`。

| 命题 | [R78](../../R78/Joint/README.md) | R79 |
|---|---|---|
| 对充分大偶数，无条件的 `S/H` 严格下界 | 65.064277384257460907 | 65.207200516529793854 |
| 对充分大偶数，无条件的 `rowFee` 上界 | 1.626784549201286290 | 1.618844375186156682 |
| 从原文阈值起，推出 `Joint.Pooled N 1.699998` 的充分条件 `E₀/H ≤` | 0.03253605593243869 | 0.045360516894429522 |

[A79N17.floor_bound](A79N17.lean#L490-L499) 对原文阈值以上每个偶数证明
`S ≥ 65.207200516529793855 H − 32.203452400000502034524 E₀`。
[原误差条件](A79N17.lean#L570-L583) 仍需控制实际的算术级数余项。[eventual](A79N17.lean#L504-L518) 使用上游的 `Prefix54.eventual` 得到无条件的充分大偶数结论，包括 `Joint.Pooled N 1.699998`。该定理没有把起点指定为 `E 7 14000`。

## 从模数误差中分离一个公共次项

令 `Q = ⌊N^0.4999⌋`。以下求和取 `1 ≤ q ≤ Q` 且 `gcd(q,N)=1`。[Bias79](Bias79.lean#L16-L24) 定义

```text
E(d,Y) = Σq |Ux17.E(N,q) − 1_{d|q} Y / φ(q)|.
```

* 对任意平方自由的 `d ≥ 10^20` 和 `|Y| ≤ T09.X N`，[Conductor79.floor_bound](Conductor79.lean#L71-L80) 给出 `S ≥ 65.2071437 H − 32.203453 E(d,Y)`。若 `E(d,Y) ≤ 0.04535 H`，[pooled](Conductor79.lean#L81-L94) 推出 `S > 63.7465 H` 及两个行误差结论。
* 当 `d` 的素因子都在小筛中时，[Moment79](Moment79.lean)、[Tilt79](Tilt79.lean) 和 [Smooth79.response_le](Smooth79.lean#L107-L119) 把上下两套筛权对该次项的响应限制在筛密度的 `10^(-8)` 以内。[Marks79](Marks79.lean) 与 [Mixed79](Mixed79.lean#L153) 共用一次误差预算。[Boost79](Boost79.lean) 将其接入第 17 路的联合矩估计。若有素因子落在小筛外，[outside](Conductor79.lean#L56-L70) 把未修正误差控制为 `E₀ ≤ E(d,Y) + 0.000000004353 H`。
* [Modal79](Modal79.lean) 用分部求和转到 `ψ`。取 `k = 0,…,⌊4096L⌋+1` 和 `mₖ = min(N−2,⌊(k√N/(4096L))²⌋)`。记

```text
Δ(d,f,m) = Σq |ψ(m;q,N) − (m + 1_{d|q} f(m))/φ(q)|.
```

[Conductor79.locate](Conductor79.lean#L104) 证明，如果 `Joint.Pooled N 1.699998` 失败，那么对上述每个 `d` 和每个满足 [Profile](Nodal79.lean#L19-L21) 的函数 `f`，都存在一个节点使 `Δ(d,f,mₖ) > 0.0285 N/L`。[Power79](Power79.lean#L94-L118) 证明同一结论适用于精确的 `f(m) = σ m^β/β`，其中 `1/2 ≤ β ≤ 1` 且 `|σ| ≤ 1`。同一组参数用于所有节点和模数。

[Decay79.pooled](Decay79.lean#L66) 还允许任意正整数 `d` 满足 `gcd(d,N) ≠ 1` 或 `log(10000 L²/φ(d)) ≤ (1−β)L`，对应的充分上界为每个节点 `Δ ≤ 0.028435 N/L`。[零次项版本](Decay79.lean#L13) 保留 `0.0285 N/L`。这些蕴含没有预设异常零点，也没有证明对每个偶数都能选到满足误差上界的参数。

## 检查原文起点需要什么常数

[Level79.exists_constants](Level79.lean#L15-L23) 从项目的最大型 Bombieri–Vinogradov 定理取 `A = 2`，无条件给出 `∃ B K, 0 < B ∧ BV2 B K`。这里 `B` 决定模数上限 `√x / (log x)^B`，`K` 决定绝对误差和上界 `K x / (log x)^2`。该路线只用于联合筛。

取 `T = log(E 7 14000)`。[exact_start](Level79.lean#L112) 证明，如果**同一对**常数满足

```text
B log T ≤ 0.0001 T
K ≤ 0.0285 T
```

则每个达到原文阈值的偶数都满足 `Joint.Pooled N 1.699998` 且 `rowFee ≤ 1.699998`。[propagate](Level79.lean#L100) 将起点不等式推广到所有更大的输入。[obstruction](Level79.lean#L94) 另给出一个较粗的界。一个违反该联合筛下界的偶数必须对每组满足 `B > 0` 和 `BV2 B K` 的常数都满足 `E 6 14000 ≤ log N < max ((20000 B)²) (36 K)`。

尚未给出满足数值限制的见证。存在量词不能提供这两个额外不等式。即使获得这样的见证，计数还需要下面的估计。

## 从筛到计数

[Layers79.joint](Layers79.lean#L41) 将新增的第 8 至 11 带和旧单、双、三重测试按模数中的大素因子数合并，前三层与第四层分开计费。[Window79](Window79.lean#L28-L100) 进一步计入返还，对支撑可能重叠的估计逐点取优。

* [短区间](Window79.lean#L53-L63) 保留 `Window78.shortNet`，将 `E₀` 系数从 `29.528529` 降到 `4.00000000000004`，另有 `shortGain`。
* [合并窗口](Window79.lean#L82-L89) 保留 `Window78.cost`，将 `E₀` 系数从 `29.983` 降到 `4.00000000000005`。扣除原文目标后，主项预算从 `0.17483929937046230 H` 增至 `0.19683563194911399 H`。核对余项时须同时带上 `credit`、`extra`、`pairGain`、`offGain` 和 `H/L` 项。
* [标记行](A79N06.lean#L643-L680) 给出分项误差界，另有 [A79N17 的标记行界](A79N17.lean#L668-L697)。[Close79.point](Close79.lean#L29-L38) 对每个偶数只要求任一条充分条件成立，保留全部旧路线。

[obstruction](Close79.lean#L55) 对任何充分大的潜在计数反例同时推出两项联合筛结论和三条严格的费用下界。要完成计数，仍需排除三条费用下界同时出现的情形。要达到原文显式起点，还须覆盖从该起点至渐近结果生效之前的范围。

## 复核

采用 Lean 4.36.0，编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。[项目配置](../../lakefile.toml) 指定 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。复用预备的上游对象，未独立核对 Mathlib 缓存的 Git HEAD，也未重建全部上游。

20 份并行分工模块是 `A79N01` 至 `A79N20`。DistriLake 0.2.0 在一个节点以并发参数 12 构建首批 28 个模块。Nero-Lean 检查了 [Nodal79.pooled 的调用](join.json)、`Power79.pooled`、`A79N17.eventual` 和 `Close79.printed`。最后从空输出目录重建 37 个模块，含 [Audit79](Audit79.lean)，用 leanchecker 逐模块重放，并核对 [770 项公理输出](declarations.txt)。[Trace79](Trace79.lean) 检查 24 个入口的类型和可读证明体，见 [trace.txt](trace.txt)。补充的 `Level79` 在这 37 个模块之上单独编译和重放，有 [10 项公理输出](level.txt) 和 [3 个入口的追踪](trace-level.txt)。这些检查保留各定理原有的参数。编译有三条非阻断警告，涉及 [A79N16 第 703 行](A79N16.lean#L703) 的弃用名和 [第 1073 行](A79N16.lean#L1073) 的策略组合。

[上游清单](upstream.tsv) 核对 307 个 GitHub 文件，其中 298 个内容逐字节一致，9 个只差末尾换行。另核对了 [R74](../../R74/SieveBounds/README.md) 的 24 份支持代码。预先将上游模块、R74 至 R78 各轮模块（含 Pair77 和 Nodes78）、项目及 Mathlib 的对象目录加入 `LEAN_PATH`，然后在本目录执行以下命令。请为 `BUILD` 选择新的空目录。

```bash
sha256sum -c SHA256SUMS
export BUILD="$(pwd)/build-r79"
export JOBS=3
python3 replay.py
export LEAN_PATH="$BUILD:$LEAN_PATH"
lean -j2 --tstack=1048576 -DautoImplicit=false -DrelaxedAutoImplicit=false -R . -o "$BUILD/Level79.olean" Level79.lean > "$BUILD/Level79.log"
diff -u level.txt "$BUILD/Level79.log"
bash check-kernel.sh
lean -j2 --tstack=1048576 Trace79.lean
lean -j2 --tstack=1048576 TraceLevel79.lean
```

