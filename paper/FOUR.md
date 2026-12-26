# 两个粗筛下界与带符号合并估计

**1+1.699998 的无条件主定理仍开放。** [最新 Lean 结果](MIXED.md) 对每个充分大的偶数证明完整筛和 S > 60.91243913292 Hₙ，Joint.Pooled 参数降至 1.85744223。单首档有符号和已证明 F < 1.11971445122 Hₙ，证明 F ≤ 0.73315721247 Hₙ 即足以推出目标计数。

**尚未证明原文 §3.12。** 这里沿用 [原文路线](README.md) 的 $b=349999/500000$，计数目标是对每个 $N\ge E_7(14000)$ 的偶数证明 $D_b(N)>3439258\,H_N/10^{12}$。本页的无条件渐近不等式均未使用 GRH。

## 本次得到的下界

[Four54.roots](Route54/Four54.lean) 对每个充分大的偶数证明了下表前三行。[Four54.four_terms](Route54/Four54.lean) 进一步给出第四行。全部数值以 $H_N$ 为单位。

|求和对象|严格下界|
|---|---:|
|普通截点 $100/1149$ 的粗筛计数|12.42200|
|截点 $21/200$ 的粗筛计数|10.28183|
|上述两项分别乘以 12.6792453 与 5.3207547 后相加|212.20868|
|再加键 [0] 的负贡献和 [0,0] 的正贡献|185.07293|

设 $S$ 为 Joint.combined 的实际筛和。原表的特殊键 [2001] 已并入第二项粗筛。记 $L$ 为其余 187 个标记行按原系数及符号计算的和。对每个普通粗筛留下的 $p$，令 $h_p$ 是 $N-p$ 中标签为零的不同素因子的个数。[U13](Route54/U13.lean) 保留的非负修正量为

$$
 V=\sum_{p:\ h_p>0}(h_p-2)^2,\qquad T=L+3.169811V.
$$

[Four54.rest](Route54/Four54.lean) 就是 $T$。对充分大的偶数，无条件得到 $S>185.07293H_N+T$。因此只要证明 $T\ge -90.72695H_N$，便可取得 Joint.Pooled N (23333/10^9)。**目前仍缺这个下界。** 完整的 $S$ 可以取负贡献，不能丢掉 $L$。

为了量化尚缺的估计，[精确有理数复算](balance54.tsv) 对照了 [四套行预算](targets52.tsv)。例如 standard 列给 187 行分配的合计为 $-104.532921237318H_N$，距这一充分条件约 $13.805971237318H_N$。即使那些行全部达到报价，仍需利用 $V$ 或更好的行估计弥补差额。表中数字是预算，未观测到真实行和。差额也不能用来推翻原文。

## 计数还缺什么

[Sharp54.account](Route54/Sharp54.lean) 把三个估计放回同一条不等式，记

$$
 B=\mathrm{Top.total}+18\,\mathrm{OffDiagonal.count}
     -\mathrm{J07a.credit}-\mathrm{V17.saving}.
$$

这里 $B$ 对应 Sharp54.bill。直接证明 $T\ge B-185.072868H_N$ 也能得到目标计数。[Four54.eventual_count](Route54/Four54.lean) 对充分大的偶数保留了这一前提。要从指定的塔式阈值开始，还要在整个显式区间取得第二项粗筛的界或 [Prefix54.Uniform](Route54/Prefix54.lean)。两个前提均保留在 [Four54.article](Route54/Four54.lean) 中。

|在显式阈值以上已经成立的估计|结果|
|---|---|
|[完整合并筛和](Route54/U14.lean)|$S\ge-2170H_N$，可取 Joint.Pooled 参数 125.8|
|[角域与排除对的合计](Route54/U12.lean)|五个秩、十九组收费与 18 倍严格排除对之和不超过 $1908.858H_N$|
|[严格排除对](Route54/Four54.lean)|计数加 $0.0037312 H_N/\log N$ 不超过 $(10.50845431+2/10^{100})H_N$|
|[定价误差](Route54/U15.lean)|Pricing.Upper 参数 8.142335，旧的三组判据要求 0.00001|

## 证明链与适用范围

- [Prefix54](Route54/Prefix54.lean) 对所有整数前缀 $m\le N-2$ 应用最大型 Bombieri–Vinogradov 估计。[Pool54](Route54/Pool54.lean) 扣除素数幂和 $N$ 的素因子。[Abel54](Route54/Abel54.lean) 用离散分部求和消去对数权重。[T09](Route54/T09.lean) 给出另一种离散求和。[Sharp54.mass_eq](Route54/Sharp54.lean) 验证了两种主项的一致性。
- [T04](Route54/T04.lean) 处理实际素数计数和底层模数误差。[U04](Route54/U04.lean) 控制下筛的密度偏差。[U11](Route54/U11.lean) 与 [U07](Route54/U07.lean) 分别改进乘积密度和筛函数下界。[Pair54](Route54/Pair54.lean) 在相同的分布条件下把两项下界落实到实际粗筛。
- [Net54](Route54/Net54.lean) 先合并相同模数上的正负系数。对与 $N$ 互素且 $1\le q\le N^{0.4999}$ 的模数，取合并系数中绝对值不超过 $54\tau(q)^3$ 的部分。对充分大的 $N$，[Sharp54.protected_error](Route54/Sharp54.lean) 证明这部分的总误差至多 $H_N/10^{149}$。截去的系数以及范围外的余项保留在 Net54.rest，与 Four54.rest 含义不同。[U17.uniform_sign](Route54/U17.lean) 还在乘积层级不超过 $N^{0.499899}$ 时，对同键子集族只收一次误差。其中心值保留了底层模数的修正。
- [T16](Route54/T16.lean) 按标记乘积的指数是否不超过 $0.4999-100/1149$ 检查 189 个键。133 个在范围内，45 个须逐个乘积判断，11 个超限。[U16.obstruction](Route54/U16.lean) 另证 87 个非负号行中有 41 个在直接筛、非负比较量及 $dD\le N^{0.4999}$ 的限制下，连扣除行容差后的报价也达不到。这个限制只作用于该直接筛主项，允许再分解或利用带符号余项的方案仍有研究空间。

## 复核命令

先完成[原库、预筛及有符号行的重放](SIGNED.md)，其中预筛依赖 85 个未随仓库分发的原包文件。然后在 paper 目录运行

~~~sh
lake env python3 tools/rows54.py ../../bv-work ../../route-work ../../linear-work ../../signed-work ../../net-work --jobs 4
python3 tools/balance54.py | cmp - balance54.tsv
~~~

两台主机用 Lean 4.36.0 和 mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 分别重编译了[本批 48 个模块](verification/rows54.sha256)，[对象清单](verification/objects54.sha256)及[358 条声明的核验记录](verification/Check54.txt)相同。全部声明用到的公理均属于 propext、Classical.choice 和 Quot.sound。另用 DistriLake 0.2.0 单节点重放[检查入口](Check54.lean)，用 [Nero-Lean](verification/Nero54.json) 复核四个下游调用。仓库根目录 verify.py 核对源码、哈希和已有记录。

