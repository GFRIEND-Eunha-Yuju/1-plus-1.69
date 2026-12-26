# 扣除高窗后的有限下界

本文记录上一版 Analytic50 及当时的构建数据。现行证明与核验入口见 [THIN](THIN.md)。

**无条件主定理尚未闭合。** [原文](https://zenodo.org/records/24739367) §3.12 要求对所有大于等于 $E_7(14000)$ 的偶数 $N$ 证明 $D_b(N)>(3439258/10^{12})H_N$，其中 $b=349999/500000$，$L=\log N$，$H_N=C_NN/L^2$。以下论证不用 GRH，也未将原文的解析估计作为公理。所有小数常数在 Lean 中均为精确有理数。

## 两个剩余估计

记 $J_N$ 为 [Cut.remainder](Article169/Cut.lean)，即在素数池中剔除高窗点后的带符号筛和，$U_N$ 为 [angular49](Article169.lean#L257)。[finite50](Article169.lean#L317) 已证明，对阈值以上的所有自然数，包括奇数，都有

$$
D_b(N)>\frac{J_N-U_N}{18}-\frac{H_N}{10^{99}}.
$$

这个下界可能为负。取 $c=\operatorname{Pricing.adjusted}\log(500000/349999)$。[Analytic50](Article169.lean#L324) 要求对每个满足阈值的偶数，找到实数 $e_r,e_a$ 同时满足以下条件。

|待证对象|逐偶数要求|本版已证的无条件界|
|---|---|---|
|高窗外带符号筛和|$J_N\ge (R-18c-18e_r)H_N$|$J_N\ge -76165H_N$|
|角域|$U_N\le(P+A+18e_a)H_N$|$0\le U_N\le12587H_N$|

共同预算为 $e_r+e_a+10^{-99}\le 1/25000$。零误差时两个目标系数约为 51.75622344 和 51.75544153。表中最后一列距所需精度仍很远。常数定义见 [Signed](Article169/Signed.lean)、[Pricing](Article169/Pricing.lean) 及 [R58](Article169/R58.lean)。

[from49](Article169.lean#L329) 证明旧的 [Analytic49](NET.md) 蕴含新条件，高窗计数已并入第一项。旧的三项上界和下界各自仍缺证明。新条件允许直接在高窗外估计筛和，无需同时证明单独的排除对定价。没有证明新条件严格弱于旧条件。

在上述两个估计和共同预算下，[count50_sharp](Article169.lean#L334) 由 [R60.adjusted_margin](Article169/R60.lean) 推出

$$
D_b(N)>\frac{3439258746544}{10^{18}}H_N.
$$

[count50](Article169.lean#L340) 给出原文要求的系数。[exponent50](Article169.lean#L345) 得到 $N=p+rq$，其中 $p,q$ 是素数，$r=1$ 或 $r$ 是素数，且 $r^{500000}\le q^{349999}$。这三个定理的签名均保留 Analytic50。

## 高窗怎样扣除

对池中的 $p$，令 $m=N-p$。若 $m=rq$，$r,q$ 都是素数，$r\le q$，$q^b<r$，且 $\log r>0.41175L$，则 $p$ 属于 [Cut.dead](Article169/Cut.lean)。这里包括 $r=q$ 的情形。其余池内点构成 Cut.keep。

1. [Q13.full](Article169/Q13.lean) 给出每个高窗点的权重恰为 18。[R57](Article169/R57.lean) 将原来的实际合并筛和精确分为 $J_N+18|\mathrm{Cut.dead}(N)|$。
2. [R59](Article169/R59.lean) 证明任意普通筛素数 $q$ 都不会首次剔除高窗点。只需在初始加权和中去掉这些点，所有首次剔除量保持不变。局部误差会增加 $18|\mathrm{Cut.dead}(N)|/(q-1)$。因此不能原样沿用先前的局部误差估计。
3. [R56](Article169/R56.lean) 界定了全部高窗点与池内高窗点的计数差。[Removed.finite](Article169/Removed.lean) 还使用了 [小乘积截断](Article169/Truncation.lean)、[合并筛和误差](Article169/Joint.lean) 及 [角域扣减](Article169/Five.lean)。以上误差在除以 18 后合计小于 $H_N/10^{99}$。

## 实际计数的无条件估计

[Counts.upper](Article169/Counts.lean) 对 $p$ 和 $N-p$ 同时使用二次筛，支撑上限为 $\lfloor N^{0.49}\rfloor$。这里两个线性式的斜率绝对值都是 1。

* [M68](Article169/M68.lean) 将初段留存数上界从 $64001H_N$ 降至 $8300H_N$，后段局部偏差绝对值和上界从 $2000000H_N$ 降至 $257300H_N$。
* 在普通截点 $\lceil N^{100/1149}\rceil$，留存数至多 $(170+2/10^{100})H_N$。结合 [M67](Article169/M67.lean) 对低标签总权重的逐点下界，得到上述 $J_N$ 下界。
* 高窗允许使用截点 $\lceil N^{0.16}\rceil$。严格排除对数至多 $(93+3/10^{100})H_N$，全部不平衡条件不合格的半素数计数 $B_b(N)$ 至多 $(93+4/10^{100})H_N$。
* [M69](Article169/M69.lean) 和 [Shared.joint](Article169/Shared.lean) 利用角域支撑与池内高窗不相交，得到 $U_N+74.0377358\,\operatorname{OffDiagonal.count}(N)\le12587H_N$。

[M70](Article169/M70.lean) 给出初段留存数的二次权下界。支撑上限取 $N^{0.239}$ 时，其中涉及的最小公倍数不超过 $N^{0.498}$。模数范围已经核验，对应的算术级数余项仍需加权估计。

## 为什么单独提高二次筛层级仍然不够

对固定 $r$ 的排除对估计使用 $q$ 与 $N-rq$。这一族二次权和上一节的斜率 1 筛法分开处理。

用 [M50](Article169/M50.lean) 中的乘积权，把子集模数的对数按 $0.249L$ 归一化并中心化，得到 $y$。在支撑上限不超过 $\lfloor N^{0.249}\rfloor$ 的子集上，$y\le-0.999$。故多项式

$$
Q(y)=(0.301-0.55y+0.15y^2)^2
$$

在支撑内至少为 1，且处处非负。[Layer](Article169/Layer.lean) 通过区间积分控制素数矩，[Centered](Article169/Centered.lean) 给出子集加权的一至四阶中心矩。[Obstruction.truncated](Article169/Obstruction.lean) 据此证明截断权重至多占完整乘积的 46%。

[Obstruction.price_floor](Article169/Obstruction.lean) 给出此范围内二次筛主项的下界 $2.385H_N$。[Obstruction.compensation](Article169/Obstruction.lean) 进一步证明，若用相应支撑子族上任意合规二次权的主项支付排除对预算，则另外两项必须满足 $e_r+e_a<-0.015$。这个结论只限制该类估计，不能推出真实排除对数至少为 $2.385H_N$。

## 如何核验

两份记录均使用[同一份 256 模块源码清单](verification/sources.sha256)，从空项目输出目录开始，复用已构建的 Mathlib。[第一份](verification/clean3.txt) 分两阶段构建，先重建 241 个模块，再以相同源码完成余下模块。[另一份](verification/clean1.txt) 独立重建全部模块。[端点测试](verification/Endpoint.txt) 在幂塔阈值实例化严格排除对上界及二次筛主项下界。请同时查看[公理清单](verification/Article169.txt)和[签名及依赖遍历](verification/Audit.txt)。

两台主机的 256 个项目模块输出逐个 SHA-256 相同，见[对象清单](verification/objects50.sha256)。clean1 中几行并发日志的模块名、耗时与 PASS 标记交错，保留原记录。核验脚本分别核对模块全集和通过标记个数。clean3 按两阶段的实际构建次序列出模块与耗时。清单不包含 Mathlib 对象。

Nero-Lean 复核了 count50 的整数结论、严格排除对上界、联合上界、R59.accuracy、二次筛主项下界和 finite50。最后一项调用 Lean 时增加了 `-DmaxRecDepth=16384`，使用原审计脚本验收。DistriLake 0.2.0 核对了 256 个模块和 470 条内部导入关系，在单机上复核 Audit 和 Endpoint。
