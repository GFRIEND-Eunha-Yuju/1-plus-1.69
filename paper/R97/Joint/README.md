# R97　合并筛下界与四素数计数

**原文的无条件 $1+1.699998$ 仍未闭合。** 本目录的 [Gap97.article](Gap97.lean#L71) 带有一个显式输入。以下数值界适用于每个满足 $N\ge E_7(14000)$ 的偶数 $N$，不使用 GRH。

## 首项为素数的无条件计数

记 $H=H(N)=C_NN/(\log N)^2$。$D_b(N)$ 计数满足下列条件的素数 $p<N$。或者 $N-p$ 为素数，或者 $N-p=rq$，其中 $r\le q$ 均为素数且 $r\le q^b$。在这个定义下，较小的 $b$ 对应更强的结论。

| 已证结论 | 本轮 $b$ | [R96 的 $b$](../../R96/Joint/README.md) |
|---|---|---|
| [原文系数](Count97.lean#L49) $D_b/H>3439258/10^{12}$ | 0.908594089139932300 | 0.908597093054488250 |
| [正计数](Count97.lean#L40) $D_b/H>6.79612\times10^{-18}$ | 0.908593698528830035 | 0.908596702442094580 |

表中第二行的正计数系数适用于本轮。另见[整数幂比较](Count97.lean#L57)、[原系数下的存在性](Count97.lean#L64)和[较小指数下的存在性](Count97.lean#L72)。[Score97.d12](Score97.lean#L158) 将无因子比例限制的 $D_{12}/H$ 下界从 0.76683163949538888086740 提高至 0.76685808835413648126939。

## 新的计数步骤

1. [Mix97](Mix97.lean#L176) 在第 0 区间的窄段选两个不同因子，在第 1 区间的窄段选一个。对这组三因子做下筛，并[扣除再添一个第 0 区间因子的扩展](Mix97.lean#L350)。同一四因子集合的[来源数至多为四](Mix97.lean#L303)，这个重数已计入转移误差。
2. [lower_paid](Mix97.lean#L471) 只在第 0 区间恰好有两个因子时计入第 1 至第 11 区间的命中数，证明合计超过 $0.00000113827H$。[Score97.multi_row](Score97.lean#L36) 逐项验证可用的计数余量。[raised](Score97.lean#L98) 先扣回旧的交叉项，再计入新收益。
3. [Score97.chen](Score97.lean#L150) 合并 [第 12 区间](A97N06.lean)、[对角变差](A97N09.lean)、[四阶矩](A97N15.lean)、[分格下界](A97N16.lean) 和 [第 11 区间](A97N20.lean)。保留下来的非负项单独列为 `savedCredit`。

## 合并筛与逐行预算

[Rows97.fixed_rows](Rows97.lean#L37) 将 [A97N03.signed_full](A97N03.lean#L739) 与对角变差结合，得到

```lean
Joint.Pooled N 1.528015768491689756 ∧
Budget64.rowFee N < 1.528015768491689756 ∧
66.842115437030198542 * H N < Budget64.S N
```

上轮的费用上界为 1.528019051118139101，合并筛下界为 $66.842056349754110306H$。这个合并估计没有给出原文全部 190 行的独立预算。[Budget64.exact_joint](../../R64/Budget64.lean#L50) 还需要
$b_N=1/25000-10^{-98}-\mathrm{rowFee}(N)-\mathrm{edgeFee}(N)$ 满足 $b_N\ge10^{-98}$，以及 `Joint.Groups N` 在 $b_N$ 处成立。现有费用上界本身不能保证这一条件。

## 原指数处的缺口

[Gap97.combined](Gap97.lean#L35) 无条件证明

$$
D_{0.699998}(N)>\frac{3439258}{10^{12}}H-\mathrm{deficit}(N).
$$

[deficit](Gap97.lean#L33) 取三项的最小值。第一项用 [A97N11](A97N11.lean) 的额外抵扣修正原四素数计数，第二项允许按 [A97N07](A97N07.lean) 交换两个素数乘积，第三项为

$$
2.086567759589232816427130357660792H-\mathrm{credit}(N).
$$

[credit](Gap97.lean#L20) 含远区计数、退还的费用和本轮保留的下界余量。它已证非负。[strict](Gap97.lean#L43) 证明新缺口逐点严格小于上一轮的缺口。[gap](Gap97.lean#L49) 所给上界仍可能为正。仅有这个上界，不能断言真实缺口为正或非正。

[forced](Gap97.lean#L60) 给出目标计数失败时必须同时成立的限制，包括所有允许的区间 $[l,t]$ 都超出 [A97N02](A97N02.lean) 的预算。当前缺少消除这些情形的证明。下面是[条件接口](article.json) 的完整类型。

```lean
(∀ N : ℕ, Even N → threshold ≤ N → Gap97.deficit N ≤ 0) → Statement312
```

原文的目标指数计数、全偶数 $1+1.9996$ 和从原文分析估计到结论的完整内部证明链均未由本轮证明。

## 验证与范围

- Lean 4.36.0 的编译器提交为 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。Mathlib 参考提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。本轮对 34,924 个 Mathlib 对象重新计算的清单散列为 `b7d0453fe54a13663caffcb3d57b9099f7b1a809517ef4e4f9f73c192a483594`，与 [R95 的参考缓存](../../R95/Joint/mathlib.json) 一致。
- 20 个并行子任务生成 A97N01 至 A97N20，另有 5 个合并模块。DistriLake 0.2.0 在单节点以 20 个编译槽、初始零缓存构建全部 25 个模块。Lake 对上游对象目录给出 57 次缺少清单的警告。
- [上游清单](upstream.tsv) 的 832 个模块和 24 个支持文件已与基准提交 `0141009709d758bec367d3034113dce2e7a4ddba` 的 Git blob 比对。重编范围为本目录，复用了上游对象。
- 从空输出目录重编 25 个模块和 Audit97，并对 26 个模块逐个运行 leanchecker。[826 项公开声明](declarations.txt) 均只用标准公理的子集。[13 个入口的依赖追踪](trace.txt) 按入口累计访问 1,061,762 个常量，允许不同入口间重复。检查遍历类型和可访问的证明体，未发现未解析的常量、`exact_article73`、GRH、`sorryAx` 或旧 G 路线的目标定理。
- Nero-Lean 通过了八份调用检查，覆盖[存在性](fine.json)、[原系数存在性](join.json)、[计数](count.json)、[合并筛](rows.json)、[无比例限制计数](chen.json)、[三因子收益](mix.json)、[抵扣非负](credit.json)和[条件组装](article.json)。第九份[逐偶数下界接口](bound.json) 运行时触及默认递归深度。用同一生成文件执行 `lean --tstack=1048576 -DmaxRecDepth=65536 Join.lean` [通过](bound-check.txt)。这一项单独记录，不计入八份默认调用。两项[反向类型测试](type-test.txt) 确认去掉输入和直接替换指数都会被拒绝。

### 重放

将原项目、Mathlib、PNTPort、Article169 和清单中的上游对象目录按绝对路径放入 `LEAN_PATH`，包括 R94 主目录与 correlation、R95、R96。排除已有 R97 对象目录。在本目录执行以下命令，BUILD 指向新的空目录。

```bash
sha256sum -c SHA256SUMS
export BUILD="$(pwd)/build-r97"
export JOBS=3
python3 replay.py
bash check-kernel.sh
bash check-types.sh
LEAN_PATH="$BUILD:$LEAN_PATH" lean -j2 --tstack=1048576 Trace97.lean
```
