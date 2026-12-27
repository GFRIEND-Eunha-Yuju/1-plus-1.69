# R92　逐偶数筛下界、计数和剩余的角向估计

**原文的 `1+1.699998` 仍未无条件闭合。** 对每个偶数 $N \ge E_7(14000)$，本目录给出以下无条件结果。各小数均为 Lean 中的精确常数。

| 结论 | $b$ | $D_b(N)/H(N)$ 严格下界 | 入口 |
|---|---|---|---|
| 保留原文计数系数 | 0.9086363698108957 | $3439258/10^{12}$ | [Best92.explicit_count](Best92.lean) |
| 采用更小的正计数系数 | 0.90863597918161658 | $6.19\times10^{-18}$ | [Frontier92.count_pos](Frontier92.lean) |

这里 $H(N)=C_N N/(\log N)^2$。$D_b(N)$ 计数满足下列条件的素数 $p<N$。要么 $N-p$ 是素数，要么 $N-p=rq$，其中 $r,q$ 为素数、$r\le q$ 且 $r\le q^b$。相同的计数系数和阈值下，[R91](../../R91/Joint/README.md) 的指数为 $0.90888565663998$。两条新存在性定理分别为 `Best92.one_plus_1p9086363698108957` 和 `Frontier92.one_plus_1p90863597918161658`。

[Margin92.exact_count](Margin92.lean) 还用自然数幂核对了第一行的计数集合。稍弱的 [Margin92.representation](Margin92.lean) 可以写成 $r^{208}\le q^{189}$。原文要求 $r^{500000}\le q^{349999}$，见 [Integer91.article_count](../../R91/Joint/integer/Integer91.lean)。

## 三组估计

1. **合并行和。** 记 $S$ 为 `Budget64.S N`。[A92N11.signed](A92N11.lean) 给出

   $$S>66.841546145623182611 H+66.841536565540872863 H/\log N+23.3191542\,\mathrm{plus00}.$$

   [Close92.rows](Close92.lean) 同时推出 `Joint.Pooled N 1.699998` 和更强的 `Joint.Pooled N 1.528047395792079529`。由 [Budget64.exact_rows](../../R64/Budget64.lean)，后一参数是行费用 $(R-S/H)/18$ 的上界。它与表示条件里的幂指数 $b$ 含义不同。[Pooled92.rows](pooled/Pooled92.lean) 保留了上式后两项带来的费用减免。

2. **二因子计数和排除项。** $D_{12}$ 允许余数为素数或两个素数的乘积，不限制两因子的相对大小。记 $B_b=D_{12}-D_b$。[Union92.combined](Union92.lean) 将第 11 号频带的交叉项并入逐行计费，并对拥挤行使用 [A92N08.short_bound](A92N08.lean)。[Best92.chen](Best92.lean) 给出 $D_{12}>0.766485823662994572551 H$。在 $b=0.699998$ 处，设 $T=\mathrm{pairWave}(N,4)+\mathrm{mass}(N)-4\,\mathrm{rank}(N,5)$。[Frontier92.pinpoint](Frontier92.lean) 证明

   $$8B_b-2\times10^{-99}H\le T\le8B_b+5.128\times10^{-20}H.$$

   这是两种计数的比较。仍需要有用的绝对上界来限制 $T$。

3. **角向费用和总预算。** [Pooled92.estimate_bounds](pooled/Pooled92.lean) 把排除费用限制在 `estimate N` 减 $6.41\times10^{-21}$ 到加 $2.5\times10^{-100}$ 之间。[Pooled92.margin](pooled/Pooled92.lean) 无条件给出

   $$D_{0.699998}(N)>\frac{3439258}{10^{12}}H(N)+\frac{\mathrm{cap}(N)-\mathrm{Top.total}(N)}{18}.$$

   其中 `cap` 使用上述两项费用估计和 `J07a.credit`、`V17.saving`。若能证明逐偶数的 **`Top.total N ≤ Pooled92.cap N`**，就可通过 `Pooled92.statement` 得到原文计数界。这条路线允许各组之间相互补偿，无需另证 `room N` 为正。该总额不等式仍然开放。

## 失败情形与证明边界

令 $g=D_{0.699998}-(3439258/10^{12})H$。[Margin92.joint](Margin92.lean) 给出 $29.276605226650269553518H+\mathrm{returned}+18\,\mathrm{reserve}<S+21.1698113g$。这里的 `returned` 和 `reserve` 分别见 [A92N11](A92N11.lean) 和 [Best92](Best92.lean)。

[Close92.forced](Close92.lean) 说明，若某个合格偶数上 $g\le0$，则该偶数必须同时满足 $B_b>0.766482384404994572551H$、$\mathrm{pairWave}(N,4)>0.425014257869217972408H$ 和 $\mathrm{Ledger90.cost}\ge0.301517487501542803H$ 等约束。更强的带返还项版本见 [Margin92.wave](Margin92.lean)。[Correlation92.matched](Correlation92.lean) 还限制两套筛计数的差值。

[Reverse92](Reverse92.lean) 排除了旧的标量样例。[Model92.still_possible](Model92.lean) 将样例的 `excess` 调整为 $0.543$，证明所选实数约束仍允许 $D_b/H=0$。加入共享费用与净费用上限后，[Mixed92.rejects](mixed/Mixed92.lean) 排除了这一族样例。[Mixed92.compatible](mixed/Mixed92.lean) 把两个净费用调到 $0.2$ 和 $0.27$，并将两项返还调到 $0.03$ 和 $0.02$，在扩大的约束集内仍得到 $D_b/H=0$。这些模型没有实现为整数，也未穷尽所有筛约束。

[Close92.printed](Close92.lean) 仍需要 `∀ N, Even N → threshold ≤ N → Close92.Remaining N`。不能由公理清单推断这个输入已被消去。

## 复核范围

使用 Lean 4.36.0，编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。Mathlib 项目配置为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。复用了预建上游依赖，未能独立确认 Mathlib 缓存的 Git HEAD。[上游表](upstream.tsv) 记录 661 个公开源码对象。该增量包的复核不包括从头重建全部上游。

DistriLake 0.2.0 单节点 20 个并行槽复编 29 个研究模块。另从空目录重建 30 个模块，含 Audit92，逐个用 leanchecker 重放。[公理清单](declarations.txt) 覆盖 716 条公开声明。[依赖追踪](trace.txt) 检查 20 个入口。[主入口测试](type-test.txt)和[角向入口测试](pooled/type-test.txt)确认 Lean 拒绝把任一条件定理直接当作 Statement312。[Pooled92](pooled/check.sh) 与 [Mixed92](mixed/check.sh) 在核心重建后独立编译并重放，另有 [9 项](pooled/axioms.txt)和 [3 项](mixed/axioms.txt)公理检查。三个 Nero-Lean 接口分别核对[无条件存在性](fine.json)、[行费用](join.json)和[原文条件定理](article.json)。

使用绝对路径将 Mathlib、原项目、Article169、PNTPort、R91 及更早依赖的对象目录加入 LEAN_PATH，包括 Volume88、Projection91、Integer91 所在目录。在本目录执行以下命令，BUILD 需指向空目录。

```bash
sha256sum -c SHA256SUMS
export BUILD="$(pwd)/build-r92"
export JOBS=3
python3 replay.py
bash check-kernel.sh
bash check-types.sh
bash pooled/check.sh
bash mixed/check.sh
LEAN_PATH="$BUILD:$LEAN_PATH" lean -j2 --tstack=1048576 Trace92.lean
```
