# R100 · 逐偶数合并筛、逐行误差与两个计数指数

**原文的 $1+1.699998$ 仍未闭合。** 这里取 $N$ 为任意满足 $N\ge E_7(14000)$ 的偶数，令 $c=3439258/10^{12}$。下表的结论均不需要 GRH。$D_b(N)$ 按素数 $p\lt N$ 计数，要求 $N-p$ 为素数，或为素数乘积 $rq$ 且 $r\le q$、$r\le q^b$。记 $H_N=C_N N/(\log N)^2$。指数越小，限制越强。

|结论|[R99](../../R99/Joint/README.md) 的 $b$|本次的 $b$|证明|
|---|---|---|---|
|$D_b(N)>5.17238\cdot 10^{-18} H_N$ 及存在性（上一轮只比较存在性）|0.908593610002846687|0.908593496192476527|[count_pos 与存在性](Count100.lean)|
|$D_b(N)>cH_N$|0.908594000613910894|0.908593886803491806|[explicit_count](Count100.lean#L49) 和 [integer_count](Count100.lean#L57)|

[A100N20.lower_paid](A100N20.lean#L1037) 证明 `Mix97.paid N` 大于 $0.00001182747692 H_N$，得到无不平衡限制的计数 $D_{12}(N)>0.76685986988862314793598 H_N$。这里没有重复加上 [A100N06](A100N06.lean) 的另一种估计。[Count100](Count100.lean) 用两个独立的对数上界扣除不符合指数约束的表示。

## 原指数上的无条件进展

[A100N03.fixed_rows](A100N03.lean#L513) 逐偶数证明 `Joint.Pooled N 1.5280154297495`，`Budget64.rowFee N` 严格小于这个常数，且 `Budget64.S N` 大于 $66.8421215343902 H_N$。R99 的相应界为 1.52801568504894 和 66.8421169389998。合并筛的正性已经得到，扣除其他费用后的正性仍待证明。

[Rank100.rank3](Rank100.lean#L44) 把三秩费用和 `tailDebt` 的充分预算写成 $13.07837488425464620765080 H_N$ 加 `Rank100.credits N`。[A100N02](A100N02.lean) 在满足 `Sift.cut 0.2945` 的三秩区域证明加权费用至多 $5.640678 H_N$。下文采用对同一区域的更紧估计。

### 高因子区域的改进

[High100.slope](high/High100.lean#L37) 令 $s=0.7055-2x$，用 $t=s/0.7055$ 的对数级数余项估计，在 $0.2945\le x\le0.35275$ 上证明

$$
\log\frac{0.7055-x}{x}+10^{-36}\le x((8.04+16.2s)s+10^{-30}).
$$

[High100.volume](high/High100.lean#L70) 对这个二次上界求和，把同一模数集合的倒数和上界从 0.03917 降到 0.031549374。经筛法转移并计入小例外，`actual` 基数至多为 $0.25239501H_N$。利用 `A100N02.rank_identity` 中的精确权重 18，[High100.reduced_bound](high/High100.lean#L198) 将对应费用压至 $4.54311018H_N$。因此 [High100.margin](high/High100.lean#L203) 给其余费用增加 $1.09756782H_N$ 的预算。`High100.article` 仍以其余费用的界为条件。

### 逐行近似及误差

[Centered100](Centered100.lean) 保留例外导子的带符号项，加回低筛权的负部，然后扣除通过筛法但不为素数的余数。对应 `score` 与筛后素数余数计数相差至多 $10^{-241}H_N$。[Variation100.total](Variation100.lean#L64) 对第一坐标的任意子集应用估计，按误差符号分组，证明绝对误差之和至多 $2\cdot 10^{-241}H_N$。这里两坐标集合要包含在 `support` 中，第二坐标满足 `PrimeBand`。该逐行结论针对素数坐标，并未验证原文的 190 个筛行各自的预算。

[Box100.two_sided](Box100.lean#L88) 应用于 `small` 和 `tall`。令 $P$ 表示逐行取正部再求和的 `Box100.price N`，$B$ 表示 `primeBox` 的基数，得到

$$
P-10^{-241} H_N \le B \le P+(10^{-241}+10^{-300}) H_N,\qquad B\le D_{0.699998}(N).
$$

[Joint100.precision](Joint100.lean#L75) 对宽框的两个下界和壳层的三个下界分别取最大值，避免重复计数。`net` 与 `primeBox` 基数加 `primeShell` 基数的一半再加 `other` 之差在 $[0,(4\cdot10^{-241}+3\cdot10^{-300})H_N]$ 内（后者减前者）。这个误差只控制近似精度，不能推出 `net` 足够大。

## 仍需证明的估计

[Gap100.forced](Gap100.lean) 结合 [High100.margin](high/High100.lean#L203) 表明，若 $D_{0.699998}(N)\le cH_N$，下列四个条件必须同时成立。变量的定义见 [Rank100](Rank100.lean)、[Joint100](Joint100.lean)、[A100N15](A100N15.lean) 和 [Gap100](Gap100.lean)。

1. `window N 0.423 0.488` 的基数严格大于 $0.01312096814892614793598 H_N$ 加 `reward N`。
2. `A99N13.tailDebt N + A100N02.remainder N` 严格大于 $8.53526470425464620765080 H_N$ 加 `Rank100.credits N`。
3. `costs N` 严格大于 $6.946773673534642069988473588712765717195 H_N$ 加 `refunds N`。
4. `net N` 至多为 $(c+2\cdot10^{-300})H_N$。

只要对每个合格的 $N$ 排除其中任何一条即可。`Gap100.article` 仍要求逐偶数证明 `deficit N ≤ 0`，另一条 `article_of_price` 要求 $P\ge(c+2\cdot10^{-241})H_N$。两者都是充分条件。同样，`positive` 需要 `net` 大于 $2\cdot10^{-300}H_N$。这里没有证明这些条件。即使只要存在性也还需要新的下界。

## 偏离原文的范围

本目录给出两个较弱指数下的结果。原指数的无条件计数和存在性、原文 190 行逐项筛估计与预算、完整内部分析证明链以及全偶数 $1+1.9996$ 均未在本次得到。没有据此认定论文有误。

## 核验与复现


- Lean 4.36.0，编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。Mathlib 参考提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，本轮复算 34,924 个对象的清单散列为 `b7d0453fe54a13663caffcb3d57b9099f7b1a809517ef4e4f9f73c192a483594`，与 [R95 的参考对象](../../R95/Joint/mathlib.json) 相符。[上游清单](upstream.tsv) 中 907 个模块与 24 个支持文件按 Git blob 对照父提交 `ca6bb67c42500a9c903a36a3d505ec0f2be00fae`，对应 Git 树 `61dfc6435e266c00c6a05a5ca9858bec3ed27154`。本轮复用上游对象，重编本目录内的证明。
- 20 个并行子任务提供 A100N01 至 A100N20。主代理编写 Centered100、Variation100、Box100、Joint100、Rank100、Gap100、Count100 和 High100，组织重放并检查发布范围。
- DistriLake 0.2.0 单节点、20 编译槽，初始缓存为零，完成主目录 27 个证明模块。Lake 对上游对象目录给出 61 次缺少清单的警告。随后从空目录重编 27 个模块和 Audit100，Gap100.measured 的两个未使用参数产生提示。共 28 个模块逐个经 leanchecker 回放。检查 [474 个公开声明](declarations.txt)。[18 个入口](trace.txt) 遍历类型与可访问的证明体，累计访问 1,460,760 个常量，允许不同入口重复。所查入口只用 `propext`、`Classical.choice` 和 `Quot.sound`，未遇到未解析依赖、`exact_article73`、GRH、`sorryAx` 或旧 G 路线目标。
- Nero-Lean 验证了[正计数存在性](fine.json)、[原系数下的存在性](join.json)、[原系数计数](count.json)、[合并筛](rows.json)、[无比例限制计数](chen.json)、[联合收益](joint.json)、[缺口条件](article.json)和[逐行正部和条件](threshold.json)。后两项是带前提的调用。[反向测试](type-test.txt) 记录两处预期的类型不匹配，分别测试直接省略条件和直接替换指数。

另在空子目录中重编 [High100](high/High100.lean)，完成 leanchecker 回放、[11 条公理检查](high/high.txt)、[3 个入口遍历](high/trace.txt) 和 [Nero-Lean 计数不等式调用](high/estimate.json)。合计 29 个回放模块、485 个声明、21 个入口和 9 项 Nero-Lean 调用。遍历累计访问 1,670,394 个常量，含不同入口的重复访问。

将原项目、Mathlib、PNTPort、Article169 及清单中上游模块的对象目录放入 `LEAN_PATH`，使用绝对路径并排除旧 R100 对象。R94 的主目录与 correlation 以及 R99 的 transfer 都要包括。进入本目录，使用新的空构建目录执行以下命令。`check-types.sh` 将核对两次预期失败。

~~~bash
sha256sum -c SHA256SUMS
export BUILD="$(pwd)/build-r100"
export JOBS=3
python3 replay.py
bash check-kernel.sh
bash check-types.sh
LEAN_PATH="$BUILD:$LEAN_PATH" lean -j2 --tstack=1048576 Trace100.lean
bash check-high.sh
cmp high/high.txt "$BUILD/high/high.txt"
cmp high/trace.txt "$BUILD/high/trace.txt"
~~~
