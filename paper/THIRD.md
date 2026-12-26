# 完整筛和的三阶修正及单首档估计

**1+1.699998 的无条件主定理仍开放。** [最新 Lean 结果](NET.md) 对每个充分大的偶数证明完整筛和 S > 55.87604445293 Hₙ，Joint.Pooled 参数降至 2.137241935。单首档路线仍需证明有符号和 F ≤ 0.72973934188 Hₙ。连续模型中的上界仅用于判断这条路线是否值得继续。 下文保留上一批次的估计。

**无条件的 $1+1.699998$ 尚未证明。** [Pool58.eventual](Route58/Pool58.lean) 对每个充分大的偶数 $N$ 同时证明下表的四项估计。所有行共用原文的正归一化因子 $H_N$。没有使用 GRH、未审稿结果或额外解析假设。

|量|[上一批](ANCHOR.md)|本批|
|---|---:|---:|
|完整筛和 $S_N/H_N$ 的严格下界|48.91130681|49.95247574361|
|Joint.Pooled 的误差参数|2.524172|2.466329085|
|排除对数 $O_N/H_N$ 的上界|6.22412|5.71652|
|角域与排除对合计 $(T_N+18O_N)/H_N$ 的上界|197.534852351|197.534851019062|

最新联合估计的左端还可保留 [BG12.credit](Route57/G12.lean)。[BN12.finite_joint](Route58/N12.lean) 在论文阈值以上直接给出联合上界 $829.154612902 H_N$。误差参数与素因子指数是两个不同的量。原分配的 Joint.Pooled 误差要求是 $23333/10^9$，对应的筛和下界约为 $94.346 H_N$。即使达到这一数值，仍要核对其他费用。

## 如何减少重复扣费

令 $k$ 为 $N-p$ 在首档 $[N^{100/1149},N^{0.105})$ 中不同素因子的个数。在 $k>0$ 时，用

$$k-1=\binom{k}{2}-\binom{k}{3}+\binom{k-1}{3}$$

重新定价。$k=0$ 时各项按零计算。[BN02.point_eq](Route58/N02.lean) 与 [Third58.ledger](Route58/Third58.lean) 直接作用于含空键和全部 190 个非空键的筛和。[BN05.pair_bound](Route58/N05.lean) 把前三档各分成三段，逐矩形估计后，双标记费用至多为 $6.29941882132 H_N +198E_N$，其中 $E_N$ 为 Charge55.totalErr。

[BN08.lower_strong](Route58/N08.lean) 证明首档二阶矩大于 $0.212704154 H_N$。[BN17.bound000](Route58/N17.lean) 证明三阶矩至多为 $0.0208367741 H_N$。结合前三档合计的三阶矩，[BN16.refund_lower](Route58/N16.lean) 保证额外返还超过 $0.776643828608 H_N$。汇总后得到上表的下界，且 [Pool58.full](Route58/Pool58.lean) 仍保留非负项 $5.3207547\,\mathrm{Third58.refund}(N)$。

## 只保留恰有一个首档素因子的损失

另一条证明路线不需要先达到原分配的筛和下界。记 $m=N-p$，令

$$B(p)=k\left(0.4725-\sum_{q\mid m}\max\{0,0.2945-\log q/\log N\}\right),$$

其中求和遍历不同素因子。取 [Base58.hot](Route58/Base58.lean) 中的 $p$，即去除例外后 $B(p)>0$ 的普通粗筛幸存者。[Boost58.properties](Route58/Boost58.lean) 证明 $m$ 无平方因子、恰有二至四个素因子，二因子情形已满足目标指数。该集合大小超过 $0.6957179175 H_N$，与上批 [Richert57](Route57/Richert57.lean) 的不相交集合相加后超过 $2.2039959345H_N$。两个数字都是中间候选数。

[BN14.hot_cases](Route58/N14.lean) 证明这里只可能有一个或两个首档因子。两个时 $B(p)<0.187$。用首档有序对总数一次付清这部分，[Single58.paid](Route58/Single58.lean) 给出的费用至多为 $0.045262686814H_N$。

令 $P_j$ 为恰有一个首档因子、总因子个数为 $j$ 的上述候选的 $B(p)$ 之和。以下是 [Single58.eventual](Route58/Single58.lean) 已证明的无条件逐偶数不等式，适用于充分大的 $N$。

$$0.151625483853 H_N < 0.283 D_{0.699998}(N)+P_3+P_4.$$

**尚缺的充分条件**为 $P_3+P_4\le 0.15162451054 H_N$。若证明它，[Single58.count](Route58/Single58.lean) 即给出 $D_{0.699998}(N)>(3439258/10^{12})H_N$。三因子情形已有 [Single58.triple](Route58/Single58.lean) 的精确分档及价格等式。上界仍未获得。欲采用论文指定起点 $E_7(14000)$，还需覆盖该起点以上全部偶数的 Prefix54.Uniform，目前只证明最终成立。其他独立的充分条件见 [Boost58.sufficient](Route58/Boost58.lean)。

## 有限模型的检验

[模型与七份可复算证书](model58/README.md) 保持两根与 152 个一、二阶矩为理想值，分别检查不同的三阶信息。即使 41 个跨界行在截断范围内的贡献同时为零，仍有分数低于 $94.277424$ 的可行分布。另一项比较对 34 个完整支持行及所列 21 个跨界行的**整行**施加给定上界，模型最低分超过 $94.403456$。后者需要截断范围外的控制，不能据此断言已经得到素数的逐偶数界。模型计算未用作 Lean 前提。

## 复核

按 [ANCHOR.md](ANCHOR.md) 及其上游说明准备依赖，其中 [85 份外部文件](verification/linear52.sha256) 单独取得。然后在 paper 目录运行以下命令，最后一个编译输出目录应当尚不存在。

~~~sh
lake env python3 tools/rows58.py ../../bv-work ../../route-work ../../linear-work ../../signed-work ../../net-work ../../positive-work ../../balance-work ../../anchor-work ../../third-work --jobs 4
python3 -I -B model58/verify.py
~~~

两台主机分别用 Lean 4.36.0 与 mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 编译[本批 25 个模块](verification/rows58.sha256)。两份[对象清单](verification/objects58.sha256)与[154 条声明的核验输出](verification/Check58.txt)分别一致。公理限于 propext、Classical.choice、Quot.sound 的子集。[Nero-Lean](verification/Nero58.json) 检查四个下游调用。DistriLake 0.2.0 在单节点重放 [Check58](Check58.lean)。仓库根目录的 verify.py 核对发布清单、记录及模型证书。
