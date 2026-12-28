# R99　联合筛下界与单块计数判据

**原文的无条件 $1+1.699998$ 仍未闭合。** 以下结果对每个偶数 $N\ge E_7(14000)$ 成立，均未引入 GRH。记 $D_b(N)$ 为满足以下条件的素数 $p<N$ 的个数。要求 $N-p$ 为素数，或 $N-p=rq$ 且 $r\le q$ 均为素数、$r\le q^b$。记 $H=H(N)=C_N N/(\log N)^2$，$c=3439258/10^{12}$。

## 首项为素数的无条件结果

| 结论 | 本轮 $b$ | [上轮 $b$](../../R98/Joint/README.md) |
|---|---|---|
| [正计数](Count99.lean#L40) | 0.908593610002846687 | 0.908593691051861088 |
| [达到原文系数](Count99.lean#L49) $D_b>cH$ | 0.908594000613910894 | 0.908594081662960139 |

第一行有 $D_b>8.75349\cdot10^{-18}H$，可推出[存在性](Count99.lean#L72)。第二行另有[整数幂版本](Count99.lean#L57)。这两个指数都比 $0.699998$ 大，因此都放宽了因子比例限制。去掉比例限制，[Score99](Score99.lean) 得到 $D_{12}>0.76685886780913648126938H$。其中[四因子贡献](A99N20.lean#L600) 超过 $0.000005815H$，旧贡献只抵扣一次。

## 原指数下已经证明的三组估计

1. [合并筛](A99N03.lean#L453) 给出 `Joint.Pooled N 1.52801568504894`、`Budget64.rowFee N < 1.52801568504894` 和 $S(N)>66.8421169389998H$。上轮的费用上界为 1.528015768491689756。这里 $S$ 使用合并权重，`rowFee` 等于 $(R-S/H)/18$。这只证明合并后的估计，190 行的独立上下界和预算仍未全部构造。
2. [第三秩](Gap99.lean#L42) 的容许价格从 $13.078368734006807548715195143899014414248H$ 提高到 $13.078370235976527824715195143899014414248H$，另加 `A98N14.credit` 和 `A99N13.gain`。充分条件要求真实第三秩费用加 `A99N13.tailDebt` 不超过这一总额。后者是第 4 至 7 秩的实际费用减去表中参考价，保留正负号。尚未证明这些实际费用满足预算。
3. [整族筛块](Boundary99.lean#L54) 将每块的转移费用从 $(10^{-99}+10^{-241})H$ 降至 $(10^{-219}+10^{-241})H$。对同一位置的重复使用仍按原价扣除。[新最优值](Boundary99.lean#L87) 允许空族，支配旧的 `joint + shellCash / 2`。这只自动给出非负性。[边界项估计](Power99.lean#L85) 给出
   $$\mathrm{best}+\mathrm{exclusions}+\#\mathrm{hits}+\#\mathrm{supplement}<D_{0.699998}+1.001\cdot10^{-220}H.$$
   若 $D_{0.699998}=0$，[旧抵扣量](Power99.lean#L106) 仍可位于 $[10^{-98}H,(10^{-98}+1.101\cdot10^{-219})H)$。其中 $10^{-98}H$ 是[旧式中的固定预留](Unrounded99.lean#L51)。该区间再窄也不能排除零计数。[排除项](A99N01.lean#L268) 单独无法提供任何固定正比例的 $H$。

## 能直接检验的剩余命题

取一个[合法筛块](../../R97/Joint/A97N11.lean)。记 $M$ 为 [A99N08.demand](A99N08.lean#L215)，即密度主项加回收项和方向选择收益。记 $C$ 为[筛后保留的合数个数](A99N08.lean#L176)，其中要求无平方因子，恰有两个素因子时还要求与 $N$ 互素。[逐块不等式](transfer/Local99.lean#L27) 推出
$$M-C < D_{0.699998}+1.101\cdot10^{-219}H.$$

| 结论 | 对每个上述偶数须另证的充分条件 |
|---|---|
| [正计数](transfer/Local99.lean#L50) | 存在一个合法筛块使 $M-C\ge 1.101\cdot10^{-219}H$ |
| [原文计数下界](transfer/Local99.lean#L54) | 存在一个合法筛块使 $M-C\ge(c+1.101\cdot10^{-219})H$ |

也可用整族筛块。只要 `Boundary99.best` 达到 $1.001\cdot10^{-220}H$ 就可推出[正计数](Gap99.lean#L76)，达到 $(c+1.001\cdot10^{-220})H$ 就可推出[原文系数](Gap99.lean#L87)。这些条件尚未证得。误差常数描述的是从筛估计到计数的损失，无法衡量当前最优值与所需下界的距离。

[合并入口](Gap99.lean#L83) 可按 $N$ 采纳不同路线，仍带有以下参数。

~~~lean
(∀ N : ℕ, Even N → threshold ≤ N → Gap99.deficit N ≤ 0) → Statement312
~~~

## 核验范围与重放


- Lean 4.36.0，编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。Mathlib 参考提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，本轮复算 34,924 个对象的清单散列为 `b7d0453fe54a13663caffcb3d57b9099f7b1a809517ef4e4f9f73c192a483594`，与 [R95 的参考对象](../../R95/Joint/mathlib.json) 相符。[上游清单](upstream.tsv) 中 880 个模块与 24 个支持文件按 Git blob 对照父提交 `31cfa1213454968181e92bc0fdd3d4dc5b7e961c`。本轮复用上游对象，重编本目录内的证明。
- 20 个并行子任务提供 A99N01 至 A99N20。主代理编写 Unrounded99、Boundary99、Power99、Gap99、Score99、Count99 和 [Local99](transfer/Local99.lean)，组织重放并检查发布范围。
- DistriLake 0.2.0 单节点、20 编译槽，初始缓存为零，完成主目录 26 个证明模块。Lake 对上游对象目录给出 59 次缺少清单的警告。随后从空目录重编 26 个模块和 Audit99，并在此基础上单独构建 Local99。共 28 个模块逐个经 leanchecker 回放。检查 [289 个公开声明](declarations.txt) 和 [6 个单块声明](transfer/local.txt)。[主目录 16 个入口](trace.txt) 和 [单块 2 个入口](transfer/trace.txt) 遍历类型与可访问的证明体，分别累计访问 1,274,220 和 159,567 个常量，允许不同入口重复。所查入口只用 `propext`、`Classical.choice` 和 `Quot.sound`，未遇到未解析依赖、`exact_article73`、GRH、`sorryAx` 或旧 G 路线目标。
- Nero-Lean 验证了[正计数存在性](fine.json)、[原系数下的存在性](join.json)、[原系数计数](count.json)、[合并筛](rows.json)、[无比例限制计数](chen.json)、[联合收益](joint.json)、[缺口条件](article.json)和[筛块族条件](threshold.json)。后两项是带前提的调用。[反向测试](type-test.txt) 记录两处预期的类型不匹配，分别测试直接省略条件和直接替换指数。
- 原文的逐行预算、无条件主定理、全偶数 $1+1.9996$ 及完整的内部分析证明链仍未交付。

将原项目、Mathlib、PNTPort、Article169 及清单中上游模块的对象目录放入 `LEAN_PATH`，使用绝对路径并排除旧 R99 对象。R94 的主目录与 correlation 都要包括。进入本目录，使用新的空构建目录执行以下命令。`check-types.sh` 将核对两次预期失败。

~~~bash
sha256sum -c SHA256SUMS
export BUILD="$(pwd)/build-r99"
export JOBS=3
python3 replay.py
bash check-kernel.sh
bash check-types.sh
LEAN_PATH="$BUILD:$LEAN_PATH" lean -j2 --tstack=1048576 Trace99.lean
bash check-local.sh
cmp transfer/local.txt "$BUILD/transfer/local.txt"
cmp transfer/trace.txt "$BUILD/transfer/trace.txt"
~~~

