# R88 · 逐偶数筛估计与三因子余项

**1+1.699998 的无条件计数定理仍开放。** [Close88.printed](Close88.lean) 接受 `∀ N : ℕ, Even N → threshold ≤ N → Close88.Remaining N`。本轮对四因子行给出整组上界，并把一条充分路线缩至两个三因子区域。这里没有使用 GRH，也没有将文章结论当作公理。

以下各式对每个偶数 $N\ge E_7(14000)$ 成立。记 $b=349999/500000$，$H=H_N$，$G=D_b(N)-3439258H/10^{12}$。目标是 $G>0$。[Close88.rows](Close88.lean) 沿用 $S>66.841366575971383557H$ 和 `Joint.Pooled N 1.528057371883846143`。这个数是合并筛和的费用参数，指数仍为 $0.699998$。

## 剩余量和已证明的界

令 $T$ 为 [A88N04.three](A88N04.lean) 中的三因子行，$U$ 为 [Reduce88.survivor](Reduce88.lean) 中再去掉低乘积部分的行。用 $B$ 表示 `Cut87.bill`，$R$ 表示 `Bill88.reserve`，即原有的 `Panel87.credit` 加上 `A88N14.unusedError`。下表来自 [Bill88](Bill88.lean) 的无条件不等式。每一行单独给出一条充分条件。

| 费用 $F$ | 已证明 $cH < F + 0.178G$ 中的 $c$ |
| --- | ---: |
| $B(U)-R$ | 0.091291247986103125 |
| $B(T)-R$ | 0.168580116770805341 |
| `Close87.net - A88N14.unusedError` | 0.232831611770805341 |
| `Close87.left - A88N14.unusedError` | 0.309524307657205341 |

只需对每个符合条件的 $N$ 证明某一行 $F\le cH$。目前在旧分组上证明了
$\text{Close87.net}+\text{Bill88.saved}\le0.8073792H$。
若能证明 $\text{Bill88.saved}+\text{A88N14.unusedError}\ge0.574547588229194659H$，即可闭合该路线。目前缺少这个下界。不同分组的费用不能相加充当返还。

[Reduce88.shape](Reduce88.lean) 证明 $U$ 中每项均满足 $u=0$，且 $N-p$ 恰有三个按重数计的素因子。令 $x(d)=\log d/\log N$。

- 无侧带命中时，最小因子的 $x$ 至少为 $0.16935$，至少一个因子的 $x$ 小于 $0.2945$，所有因子的 $x$ 均小于 $0.55$。
- 命中一次时，最小两个因子的乘积 $m$ 满足 $x(m)\ge0.35$。

[Close88.obstruction](Close88.lean) 证明，若目标计数失败，必须同时有 $|U|>0.514599707787096207H$ 与 $|T|>0.948806835791041241H$。尚未证明其矛盾。

## 证明中新增的估计

- [Switch88.erase_exact](Primitive88.lean) 在平方自由筛模 $q=ru$ 与被测数 $n$ 只共享素因子 $r$ 时，将归一化本原特征和与同余指示函数的差写成 $\mathbf{1}_{u\mid N-n}/(r-1)$。[Tag88](Tag88.lean) 的 `Admissible` 对每个第一坐标要求最多有一个不同的小筛素因子，且 $r-1\ge\log^6 N$。
- [Moment88](Moment88.lean) 用约数函数二阶矩控制总误差。[Switch88](Switch88.lean) 的 `unit_loss` 至多为 $H/10^{130}$，合并[分布误差](Model88.lean)和例外项后，[Weight88](Weight88.lean) 对任意 $[0,1]$ 权重保留一次 $H/10^{125}$ 的误差。
- [A88N15](A88N15.lean) 与 [Band88](Band88.lean) 以 $118\times915$ 格控制单侧带三因子行中 $x(m)\le0.5$ 部分，费用至多 $0.357529058356537332H$。[Prefix88](Prefix88.lean) 对 $x(m)<0.35$ 部分证明 $0.077288868784702216H$ 的上界。后者包含在前者中。
- [A88N04.quartic](A88N04.lean) 控制完整的 `C86N04.four`，费用至多 $0.074191495H$。[A88N10.central](A88N10.lean) 把中心区上界从 $0.055723H$ 降至 $0.04396726H$。[Reduce88.separate](Reduce88.lean) 在去掉峰值行之前直接扣除整个四因子组。
- [A88N20.switch_floor](A88N20.lean) 给出特定三因子体积主项的下界 $0.40064H$。该体积在检验 $N-rst$ 是否为素数之前求和。该下界无法用作实际素数计数下界，也不排除有符号估计。

## 只细分剩余侧带的局限

[Volume88](Article/Volume88.lean) 把上述检验接到实际的 $U$。令 $U_1$ 是 $U$ 中命中一次侧带的行，$U_0$ 是无侧带命中的行。`Volume88.split` 证明精确分拆 $B(U)=B(U_0)+B(U_1)$，其中 $U_0$ 正好是 `A88N10.target`。把 $0.35\le x(m)\le0.56725$ 窗内的第三素因子全部按切换筛主项计费，记这笔费用为 $Q$。Lean 证明

$B(U_1)\le Q+H/10^{99},\qquad Q\ge0.323432136717057784H.$

这里 $Q$ 是上界公式中的主项。它的下界来自将严格有序的前两素因子单射到乘积集合，再减去低乘积部分的带权体积上界。若用这套公式加上固定的 $B(U_0)\le0.3975012H$ 来满足 $U$ 的充分界，则 `Volume88.separate` 证明返还必须达到

$R\ge0.629642088730954659 H+H/10^{99}.$

因此，保持该计价公式时，仅把体积积分算得更精确无法免去返还项。该论证不排除改换筛权或直接估计有符号和。

## 复现与依赖范围

本轮 20 路并行各交付 1 个 A88N 模块，另有 12 个研究与合并模块。Lean 4.36.0，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。Mathlib 配置 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。复用已构建的上游依赖，未独立核对 Mathlib 缓存的 Git HEAD。已核对[上游清单](upstream.tsv)中 530 个公开 Git blob 以及 24 个 R74 支持文件的对应记录。清单标注了 521 项字节一致，9 项差异仅为末尾换行。

DistriLake 0.2.0 单节点重建 32 个研究模块。另在空输出目录复编含 [Audit88](Audit88.lean) 的 33 个模块，再用 leanchecker 逐一重放。见 [682 项公理检查](declarations.txt)、[19 个入口追踪](trace.txt)和[类型负测](type-test.txt)。Nero-Lean 分别核对 [Close88.rows](join.json) 和 Close88.printed 的接口。另在独立目录复编和重放 [Volume88 的 12 项声明](Article/declarations.txt)。类型负测要求 Lean 拒绝将条件定理直接赋给 Statement312。

先把原项目 Article169、PNTPort、Mathlib 和至 R87 为止的依赖对象目录用绝对路径加入 LEAN_PATH。以下命令在本目录运行，构建目录需为空。

```bash
sha256sum -c SHA256SUMS
export BUILD="$(pwd)/build-r88"
export JOBS=3
python3 replay.py
bash check-kernel.sh
bash check-types.sh
LEAN_PATH="$BUILD:$LEAN_PATH" lean -j2 --tstack=1048576 Trace88.lean
bash Article/check.sh
```
