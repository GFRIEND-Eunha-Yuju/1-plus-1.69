# R101 · 三秩分区、第四秩估计和逐偶数计数

**无条件 $1+1.699998$ 仍未闭合。** 下面统一取偶数 $N\ge E_7(14000)$，记 $c=3439258/10^{12}$，$H_N=C_NN/(\log N)^2$。$D_b(N)$ 按素数 $p\lt N$ 计数，要求 $N-p$ 为素数，或为两个素数的乘积 $rq$，其中 $r\le q$ 且 $r\le q^b$。下表不需要 GRH。较小的 $b$ 代表较强的因子限制。

|结果|[R100](../../R100/Joint/README.md) 的 $b$|本次的 $b$|Lean 入口|
|---|---|---|---|
|正计数及存在性|0.908593496192476527|0.908593231042681894|[count_pos](Count101.lean#L40) 和 [存在性](Count101.lean#L72)|
|$D_b(N)>c H_N$|0.908593886803491806|0.908593621653583183|[explicit_count](Count101.lean#L49) 和 [integer_count](Count101.lean#L57)|

[A101N20](A101N20.lean) 将 `Mix97.paid` 的下界提高到 $0.000025835052423H_N$，并证明不限制因子比例时 $D_{12}(N)>0.76686220448454031460268H_N$。[Count101](Count101.lean) 扣除过于平衡的表示，在第一行指数得到 $D_b(N)>7.71918\cdot10^{-18}H_N$。未重复加上 [A101N06](A101N06.lean) 中要求锚点限制的收益。

## 原指数下仍需证明什么

[Rank101.margin](Rank101.lean#L89) 对上述每个偶数无条件给出

$$
D_{0.699998}(N)>cH_N+\frac{A_N-L_N-T_N}{18}.
$$

- $L_N$ 是 [Rank101.lower](Rank101.lean#L56)。[Gap101.region_eq](Gap101.lean#L23) 证明，剩余三个素因子的表示恰好落在最小素因子的对数指数小于 $0.28$ 的区域，计入原始筛选条件和实际权重。
- $T_N$ 是 [Rank101.last](Rank101.lean#L73)，即第五、第六、第七秩的实际费用总和。
- $A_N$ 是 [Rank101.available](Rank101.lean#L87)，等于 $4.988805932182585036936430351603032687752H_N$ 加 `Rank101.credits N` 和 `A101N04.refund N`。

**待证的一个充分条件**是逐偶数证明 $L_N+T_N\le A_N$。[Rank101.article](Rank101.lean#L95) 仍有该前提。$A_N$ 只是这条不等式中的预算，不能视为已获净收益。[A101N07.rank5_sieve](A101N07.lean#L223) 给出的第五秩上界为 $97.516112647H_N$。[A101N09.bound](A101N09.lean#L185) 对第六和第七秩的部分区域共同收取至多 $16.240368H_N$，另有两个 `remCost`。这些上界还不足以证明所需结论。

## 已经扣除的区域

|项目|无条件上界或下界|出处|
|---|---|---|
|合并筛|`rowFee` 小于 1.528015018344752，$S>66.84212893967507825H_N$|[fixed_rows](A101N03.lean#L513)|
|三秩，最小因子指数至少为 0.2945|费用加 `best` 至多为 $4.441460039058620051999174504497952898H_N$，此前为 $4.54311018H_N$|[A101N02](A101N02.lean)|
|三秩，最小因子指数属于 $[0.28,0.2945)$|费用至多为 $3.310309801H_N$|[actual_bound](A101N01.lean#L454)|
|整个第四秩|费用加返还至多为 $1.393068863137H_N$，此前上界为 $21.768808937143213H_N$|[rank4_refund](A101N04.lean#L351)|

[actual_rows](A101N03.lean#L587) 将 190 个非根行按原符号和倍率相加，与根行一起还原总费用。[charged190](A101N03.lean#L613) 给出这个和相对根行的估计。总和允许不同符号之间相消，尚未证明原文要求的每一行各自的预算。[Rank101.joint](Rank101.lean#L23) 将 `A101N03.signed_room` 与 [A101N13.net](A101N13.lean) 的费用界合并。仅扣除第一片三秩区域时，[high](Rank101.lean#L49) 可供其余三秩及 `tailDebt` 使用的系数从 8.53526470425464620765080 提升到 8.636922250480904405651625495502047102。这里的 `tailDebt` 含第四秩并已减去表中参考值，与 $T_N$ 的定义不同。

## 对剩余费用的两种估计

[Density101.weighted](Density101.lean) 允许给不同的两因子乘积 $s$ 指定不同费率 $f(s)\in[0,C]$。这里 $C\ge0$。通过只对非负偏差行应用一次分布定理，转移误差合计至多 $CH_N/10^{241}$，负偏差保留为返还。[Dual101](Dual101.lean) 取同一行内所有可补第三素因子的费率与零的最大值，空行按零计算，并按三素数乘积分组，防止对不同乘积重复使用同一个有序因子对。计算行费率无需预先判断补数是否为素数。

[Projected101](Projected101.lean) 应用 [A101N17.cap](A101N17.lean#L188) 将 $C$ 取为 14.8301887，精确分出转移范围之外的 `other`。`Projected101.estimate` 直接控制 `A100N02.remainder`，覆盖最小因子指数小于 0.2945 的部分。[Rank101.projected](Rank101.lean#L58) 再扣除 $[0.28,0.2945)$ 区域的实际费用，得到 $L_N\le\mathrm{Projected101.balance}(N)-\mathrm{A101N01.cost}(N)$。转移误差本身不能控制加权倒数和及 `other` 的大小。

[Gap101.low_price](Gap101.lean) 给出另一种上界。若 $P$ 是剩余三秩内实际付正费用的表示数，$Q$ 是其中低档标签恰有两个的表示数，则 $L_N\le14.8301887 P-3.1698113 Q$。这两个数量仍需估计。

[Gap101.forced](Gap101.lean#L116) 还表明，若原指数下的计数目标失败，则中窗 `window N 0.423 0.488` 的基数严格超过 $0.01312330274485888989268H_N$ 加 `Gap100.reward N`，同时 [A101N16](A101N16.lean) 扩展区域后的 `Gap101.expanded N` 至多为 $(c+2\cdot10^{-300})H_N$。要使用 [Gap101.article](Gap101.lean#L127)，仍需逐偶数证明 `deficit N ≤ 0`。

## 与原文的差距

原指数下的无条件存在性和原系数计数、原文 190 行的逐行预算、完整内部分析证明链和全偶数 $1+1.9996$ 仍未交付。本轮未认定原论文存在错误。

## 验证与复现


- Lean 4.36.0，编译器 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。Mathlib 参考提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。复算 34,924 个对象的清单散列为 `b7d0453fe54a13663caffcb3d57b9099f7b1a809517ef4e4f9f73c192a483594`，与 [R95 参考清单](../../R95/Joint/mathlib.json) 相符。对照父提交 `585d222b01de7512b46f869d655ef39a3a3a444f` 的 Git 树 `0e93bdb94c886e1ffa800922fee24299a356b9ce` 核查[上游 935 个模块](upstream.tsv)和 24 个支持文件。复用上游对象，独立重编本目录的证明。
- 20 个并行任务分别提供 A101N01 至 A101N20。主代理编写 Density101、Dual101、Projected101、Rank101、Count101 和 Gap101，整理验证与复现文件。
- DistriLake 0.2.0 单节点 20 个编译槽，初始缓存为零，完成 26 个证明模块。Lake 对上游对象目录给出 63 次缺少清单的提示。另从空目录重编 26 个模块和 Audit101，全部通过 leanchecker 回放。检查 [626 个公开声明](declarations.txt)。[22 个入口](trace.txt) 追踪类型和可访问的证明体，累计访问 1,690,102 个常量，允许不同入口重复。所查入口仅有 `propext`、`Classical.choice`、`Quot.sound`，未遇到未解析依赖、`exact_article73`、GRH、`sorryAx` 或旧 G 路线目标。
- Nero-Lean 验证了[正计数对应的存在性](fine.json)、[原系数对应的存在性](join.json)、[原系数计数](count.json)、[合并筛](rows.json)、[不限制比例的计数](chen.json)、[分区收益](joint.json)、[总缺口条件](article.json)和[低区费用条件](threshold.json)。后两项为条件定理。[反向测试](type-test.txt) 确认省略条件和直接替换指数均被 Lean 拒绝。

将原项目、Mathlib、PNTPort、Article169 和清单中上游模块的对象目录放入 `LEAN_PATH`，使用绝对路径并排除旧 R101 对象。R94 的 correlation、R99 的 transfer 和 R100 的 high 子目录也需包括。进入本目录，使用新的空构建目录运行以下命令。`check-types.sh` 检查两次预期失败。

~~~bash
sha256sum -c SHA256SUMS
export BUILD="$(pwd)/build-r101"
export JOBS=3
python3 replay.py
bash check-kernel.sh
bash check-types.sh
LEAN_PATH="$BUILD:$LEAN_PATH" lean -j2 --tstack=1048576 Trace101.lean
~~~

