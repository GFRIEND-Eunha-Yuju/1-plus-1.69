# R102 · 逐偶数合并筛与第五至七秩的完整计费

**无条件 $1+1.699998$ 仍未闭合。** 本目录给出两档无条件结论，并将原指数下的充分条件写成可逐项复核的不等式。下文取偶数 $N\ge E_7(14000)$，记 $c=3439258/10^{12}$，$H_N=C_NN/(\log N)^2$。$D_b(N)$ 按素数 $p<N$ 计数，要求 $N-p$ 为素数，或为两个素数的乘积 $rq$，其中 $r\le q$ 且 $r\le q^b$。较小的 $b$ 对应较强的因子限制。

|无条件结论|[R101](../../R101/Joint/README.md) 的 $b$|本轮的 $b$|Lean 入口|
|---|---|---|---|
|$D_b(N)>0$ 及表示存在性|0.908593231042681894|0.908592755139187022|[正计数](Count102.lean#L40) 和 [存在性](Count102.lean#L72)|
|$D_b(N)>cH_N$|0.908593621653583183|0.908593145749883717|[原系数计数](Count102.lean#L49) 和 [整数幂版本](Count102.lean#L57)|

[有序锚点求和](A102N20.lean#L2736) 证明 `Mix97.paid N` 大于 $0.000050976527129 H_N$，并给出不限制因子比例的 [计数下界](A102N20.lean#L2753) $D_{12}(N)>0.76686639473032464793598H_N$。扣除过于平衡的表示后，第一行指数的正计数下界为 $5.52512\cdot10^{-18}H_N$。未重复加上 [A102N06](A102N06.lean) 中带额外限制的收益。

## 在 $b=0.699998$ 处已证明什么

[Rank102.margin](Rank102.lean#L61) 无条件给出

$$
D_{0.699998}(N)>cH_N+\frac{A_N-L_N-T_N}{18}.
$$

- $L_N$ 是第三秩中最小素因子的对数指数小于 $0.28$ 的实际加权费用，见 [R101 的区域等式](../../R101/Joint/Gap101.lean#L23)。[A102N17.estimates](A102N17.lean#L489) 证明 $L_N\le P_N$，其中 $P_N$ 记作 `A102N17.tally N`。
- $T_N$ 是 [第五、六、七秩的实际费用之和](../../R101/Joint/Rank101.lean#L73)。
- $A_N$ 记作 `Rank102.available N`，等于 $5.4398363882277304144796793176078091035569H_N$ 加上 `Rank101.credits`、`A102N13.recovered`、`Rank102.rebate3` 和 `Rank102.rebate4` 四项。[逐点比较](Rank102.lean#L52) 证明 $A_N$ 比 R101 的预算严格多出 $0.08413622H_N$ 以上。对同一区域的替代估计取较好的一项，未把互相重叠的返还相加。

|步骤|结果|依据|
|---|---|---|
|190 行的有符号总和|$S_N>66.842128993791508034H_N$，`rowFee` 小于 $1.528015015338283672$|[fixed_rows](A102N03.lean#L595)、[charged190](A102N03.lean#L1123)、[扣回费用后的合并筛](A102N03.lean#L1119)|
|选定行的单独误差|被选中的 31 行分别有上界，正部加权和除以 $10^7$ 后至多为 $6.30458971802029023509375H_N$|[选择证明](A102N03.lean#L1056)、[逐行证明](A102N03.lean#L1064)、[正部合计](A102N03.lean#L1083)|
|第三秩在 $[0.28,0.2945)$ 的费用|至多 $3.22617517H_N$|[actual_bound_sharp](A102N01.lean#L753)|
|第三秩在 $[0.28,1]$ 内的相关费用|连同两项返还至多 $7.667635209058620051999174504497952896443H_N$|[Rank102.three](Rank102.lean#L32)|
|第四秩|连同返还至多 $1.026174633708H_N$|[单标签换向](A102N04.lean#L514)、[Rank102.four](Rank102.lean#L42)|
|第五秩|连同两项返还至多 $10.476485306053H_N$|[内核整表计算](FifthCheck.lean)、[FifthClosed.bound](FifthClosed.lean#L10)|

这里的 31 行只描述本轮 `selected` 的范围。合并筛成立不能代替逐行证明每条原始误差预算。

## 高秩的两种估计

[分区收费](Unified102.lean#L48) 对每个素数只收一次较高的费率，得到 $23.396788795757H_N$ 加第六、七秩未付清的两项差额上界。此路线继续保留逐行差额。[Gap102.priced](Gap102.lean#L45) 使用三种上界的最小值。

[全区收费](wide/WideJoin.lean#L202) 使用另一套费率。把第六、七秩按最前两个标签各分成 12 块，[覆盖证明](wide/WideCover.lean#L21) 包括标签相等的情形。24 块分别用 Lean 内核验证。每块控制实际权重，费率也覆盖第五秩。[no_residual](wide/WideJoin.lean#L196) 证明在这套费率下第六、七秩没有未收费的行。令 $F_N$ 表示 `Wide102.refund N`，即多收和未使用的费用，得到

$$
T_N+F_N\le 45.991563243421 H_N.
$$

两套估计的费用和返还必须各自配套。不能拿第一套的较低费率，配上第二套的零差额。

## 最后还缺多少

令 $C_N^*$ 为 [Wide102.credit](wide/WideJoin.lean#L234)，即 $A_N$ 的四项返还加上 $F_N$。由 [net_margin](wide/WideJoin.lean#L237) 得到

$$
D_{0.699998}(N)>cH_N+
\frac{C_N^*-P_N-40.5517268551932695855203206823921908964431 H_N}{18}.
$$

对这条路线，下表两项都只是**待证的充分条件**。目前没有证明它们对所有满足阈值的偶数成立。

|希望推出的结论|需要的逐偶数下界|Lean 入口|
|---|---|---|
|$1+1.699998$ 存在性|$C_N^*-P_N\ge 40.5516649485492695855203206823921908964431 H_N$|[room 与 existence](wide/WideUse.lean)|
|原文计数 $D_{0.699998}(N)>cH_N$|$C_N^*-P_N\ge 40.5517268551932695855203206823921908964431 H_N$|[sufficient](wide/WideJoin.lean#L245)|

[Gap102.forced](Gap102.lean#L50) 保留了其他途径下失败时必须同时满足的约束。原指数处的 [article](Gap102.lean#L63) 与 [article_of_low](Gap102.lean#L67) 均含显式前提。本次没有建立原文的无条件主定理或全偶数 $1+1.9996$ 结论。

## 验证和复现


- Lean 4.36.0，编译器 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。Mathlib 参考提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。复算 34,924 个对象的清单散列为 `b7d0453fe54a13663caffcb3d57b9099f7b1a809517ef4e4f9f73c192a483594`，与 [R95 参考清单](../../R95/Joint/mathlib.json) 相符。对照父提交 `462eab964d44049c03d6dd3212b7bc1793fd60c7` 的 Git 树 `00b51eb2aa38aa845dcc1faf6ca7207a6dfa772e` 核查[上游 961 个模块](upstream.tsv)和 24 个支持文件。复用上游对象，独立重编本目录的证明。
- 20 个并行任务分别提供 A102N01 至 A102N20。主代理完成第五秩整表、全区分块和联合估计，组装 Count102、Rank102、Pool102、Unified102、Gap102 及验证文件。
- 主包使用 DistriLake 0.2.0 单节点 20 个编译槽，初始缓存为零，30 个证明模块构建成功。Lake 对上游对象目录给出 64 次缺少清单的提示。另在空目录分两阶段重编第五秩的 5 个模块和其余 25 个证明模块及 Audit102。扩展包在单独目录编译 28 个证明模块和 WideAudit。两包共 60 个模块通过 leanchecker 回放。
- [主包 713 个声明](declarations.txt)和[扩展包 48 个声明](wide/declarations.txt)均已检查。对[主包 26 个入口](trace.txt)和[扩展包 7 个入口](wide/trace.txt)追踪类型及可访问的证明体，累计访问 2,366,005 个常量，不同入口可重复访问。所查入口仅有 `propext`、`Classical.choice`、`Quot.sound`，未遇到未解析依赖、`exact_article73`、GRH、`sorryAx` 或旧 G 路线目标。条件定理的前提仍在其类型中。
- Nero-Lean 验证了[正计数对应的存在性](fine.json)、[原系数对应的存在性](join.json)、[原系数计数](count.json)、[合并筛](rows.json)、[不限制比例的计数](chen.json)、[分区收益](joint.json)、[总缺口条件](article.json)、[低区费用条件](threshold.json)、[全区收费](wide/upper.json)、[由计数余量推出正性](wide/margin.json)和[费用回收条件](wide/sufficient.json)。最后一个正性推导使用 `positive_of_margin` 显式接收估计和 `room` 条件。[主包反向测试](type-test.txt)和[扩展包反向测试](wide/type-test.txt)各有两次预期的类型拒绝。

将原项目、Mathlib、PNTPort、Article169 和清单中上游模块的对象目录放入 `LEAN_PATH`，使用绝对路径并排除现存 R102 对象。还应包括 R94 的 correlation、R99 的 transfer 和 R100 的 high。进入本目录，以下命令使用空目录构建，并在主包完成后重放扩展包。第五秩整表在一次独立复编时峰值常驻内存约 62 GiB，大型分块也需要充足内存。按可用内存设置并行度。

~~~bash
sha256sum -c SHA256SUMS
export BUILD="$(pwd)/build-r102"
export JOBS=2
ulimit -s 524288
python3 replay.py
bash check-kernel.sh
bash check-types.sh
LEAN_PATH="$BUILD:$LEAN_PATH" lean -j2 --tstack=1048576 Trace102.lean
WIDE_JOBS=1 bash wide/replay.sh
~~~

