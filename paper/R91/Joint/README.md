# R91　行费用上界与双素因子计数

设 $N$ 为偶数，$N\ge E_7(14000)$。记 $H(N)=C_N N/(\log N)^2$。$D_b(N)$ 计数满足下列条件的素数 $p<N$。要么 $N-p$ 是素数，要么 $N-p=rq$，其中 $r,q$ 为素数、$r\le q$ 且 $r\le q^b$。

## 已证明的无条件结果

[Best91.explicit_count](Best91.lean) 对上述每个偶数给出

$$
D_{0.90888565663998}(N)>\frac{3439258}{10^{12}} H(N).
$$

[Best91.one_plus_1p90888565663998](Best91.lean) 直接给出原仓库的 `GoldbachBelowTwo.LiLiu 0.90888565663998 N`。两条定理只接收 $N$、偶性和阈值。相对 [R90](../../R90/Joint/README.md)，指数从 $0.90915102997538$ 降至 $0.90888565663998$，计数系数和阈值不变。所有小数在 Lean 中均为精确数。

[Best91.signed](Best91.lean) 对不限制两素因子相对大小的计数给出 $D_{12}>0.764291303193787836134H$，还保留一项非负修正。证明用到了 [两类标记的联合下界](B90N06.lean)、[计入交叉项的加权估计](B90N08.lean)、[尾区的首个半格](B90N16.lean) 和 [移动分界下的换筛估计](Precision91.lean)。换筛常数由 $8.000033196$ 降至 $8.000000000000000016$。

[Integer91.exact_count](integer/Integer91.lean) 用纯自然数条件核对了计数集合。两素因子分支满足 $N=p+rq$ 且 $r^{50000000000000}\le q^{45444282831999}$，故还可用更简洁的 $r^{11}\le q^{10}$ 表述一个稍弱的存在性结论。原指数的同一条件为 $r^{500000}\le q^{349999}$。[Integer91.article_count](integer/Integer91.lean) 只证明原文两种计数写法相等。

## 逐偶数行费用和原文目标

[Close91.rows](Close91.lean) 无条件给出 $S>66.841536565495886736H$ 和 `Joint.Pooled N 1.528047928021373745`。[B90N11.rows_signed](B90N11.lean) 还从费用上界中扣去 $\mathrm{allowance}/(18H)$。行费用参数与 $r\le q^b$ 中的幂指数含义不同。

原文目标取 $b=349999/500000$。[Close91.printed](Close91.lean) 仍以逐偶数的 `Close91.Remaining` 为前提。[Close91.forced](Close91.lean) 说明若某个合格偶数违反原文的严格计数下界，下列约束必须同时成立。

- $B_b>0.764287863935787836134H+\tfrac23\mathrm{plus00}$，其中 $B_b=D_{12}-D_b$。
- $\mathrm{pairWave}(N,4)>0.407458094115564081072H+\tfrac{16}{3}\mathrm{plus00}$。
- $\mathrm{cost}\ge 0.300782551175387674H$，其中 `Ledger90.cost` 含有符号的高阶等差数列和。[B90N15.loss_bound](B90N15.lean) 已将换筛损失压至 $-0.000008328046H$ 以下或相等。
- 联合返还与两项修正之和小于 $0.50160274603694684925H$。残余集合的净费用超过 $0.097509403267228839H$ 加两项修正。

[Close91.from_six](Close91.lean) 给出了配对条件的等价改写。记 $L=0.407458094115564081072H+\tfrac{16}{3}\mathrm{plus00}$。证明 $2\,\mathrm{pairWave}(N,6)+12\,\mathrm{rank}(N,5)\le3L+\mathrm{mass}(N)$ 即可得到该偶数的原文计数下界。这个不等式仍待证明。

## 只用这些数值能否推出矛盾

[Projection91.project](projection/Projection91.lean) 证明，原文计数界若对某个合格偶数失败，该偶数的数据必满足文件里的 21 条约束。[Projection91.countermodel](projection/Projection91.lean) 给出同时满足这些约束和 [B90N20](B90N20.lean) 所列约束的实数赋值。其中 $H=1$、$S=67$、$D_b=0$、$B_b=1.2$。它保留了行费用恒等式、上述主项和误差界，以及四阶与六阶相位和的关系。

这证明只用所列标量约束推不出正计数。赋值没有要求所有数据来自同一个整数的真实筛集合，也没有编码全部更早的分支。它不构成原文的反例。后续需要加入赋值无法满足的算术关系或更强的估计。

## 复核范围

Lean 4.36.0，编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。Mathlib 项目配置为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。本次复用预建依赖，本地 Mathlib 缓存的 Git HEAD 无法独立确认。[上游文件表](upstream.tsv) 记录 635 个公开源码对象的 Git blob。此目录是增量包，需要准备好上游模块。

DistriLake 0.2.0 单节点 20 个并行槽复编 24 个研究模块。另从空输出目录复编 25 个模块，含 Audit91，再逐个用 leanchecker 重放。[公理清单](declarations.txt) 覆盖 569 个公开声明。[依赖追踪](trace.txt) 抽取 15 个入口。[负向类型检查](type-test.txt) 确认 Lean 拒绝把条件定理直接当成 Statement312。补充模块 [Projection91](projection/check.sh) 与 [Integer91](integer/check.sh) 在核心重建后独立编译和重放，另查九项公理清单。三个 Nero-Lean 接口分别检查[无条件结论](fine.json)、[行费用](join.json)和[原文条件定理](article.json)。

将 Mathlib、原项目、Article169、PNTPort、R90 及更早依赖的对象目录加入 LEAN_PATH，包括 Volume88 所在目录。使用绝对路径，并在本目录运行以下命令。BUILD 需指向空目录。

```bash
sha256sum -c SHA256SUMS
export BUILD="$(pwd)/build-r91"
export JOBS=3
python3 replay.py
bash check-kernel.sh
bash check-types.sh
bash projection/check.sh
bash integer/check.sh
LEAN_PATH="$BUILD:$LEAN_PATH" lean -j2 --tstack=1048576 Trace91.lean
```
