# 完整筛和的下界与单首档有符号权重

**1+1.699998 的无条件主定理仍开放。** [最新 Lean 结果](MIXED.md) 对每个充分大的偶数证明完整筛和 S > 60.91243913292 Hₙ，Joint.Pooled 参数降至 1.85744223。单首档有符号和已证明 F < 1.11971445122 Hₙ，证明 F ≤ 0.73315721247 Hₙ 即足以推出目标计数。 下文保留上一批次的估计。

**1+1.699998 的无条件结论仍开放。** [Pool59.eventual](Route59/Pool59.lean) 对所有充分大的偶数 $N$ 给出以下四个无条件估计。$H_N$ 沿用 [Basic.lean](Article169/Basic.lean) 的定义。误差参数与素因子指数分别度量不同的量。

|量|[上次](THIRD.md)|本次|
|---|---:|---:|
|完整筛和 $S_N/H_N$ 的严格下界|49.95247574361|55.87604445293|
|Joint.Pooled 的误差参数|2.466329085|2.137241935|
|排除对数 $O_N/H_N$ 的上界|5.71652|5.25675948|
|联合费用 $(T_N+18O_N)/H_N$ 的上界|197.534851019062|196.023923|

表中最后一行只比较共同的左端。上一批还能在左端保留 BG12.credit。本批 [BP12.joint_sharp](Route59/P12.lean) 直接估计表中两项，不能再从右端扣除旧的返还。原文的 Joint.Pooled 参数为 $23333/10^9$，对应约 $94.346 H_N$ 的筛和下界。当前结果只证明了正性和表中较弱的定量估计。

## 如何改善完整筛和

筛和保留空键和全部 190 个非空键。对每个粗筛幸存者，令 $h$ 为前三档的命中数，$k$ 为首档命中数。[BP16.moments](Route59/P16.lean) 证明新返还至少为以下表达式在幸存者上的总和。

$$9.4572329\binom{h}{2}+7.5238993\binom{k}{2}-7.4553785\binom{h}{3}-13.5534728\binom{k}{3}.$$

[BP08](Route59/P08.lean) 和 [BP17](Route59/P17.lean) 给出改进的矩估计。[Pool59.rebate](Route59/Pool59.lean) 因此得到严格超过 $6.699855912831 H_N$ 的返还。完整下界还保留 $5.3207547\,\mathrm{Third58.refund}(N)$。若能证明

$$\mathrm{Sharp54.bill}(N)-5.3207547\,\mathrm{Third58.refund}(N)\le55.87598254628 H_N,$$

[Pool59.count](Route59/Pool59.lean) 就能推出目标计数。此式仍缺证明。联合费用的上界单独不足以推出它。

## 另一条路线只需要一个有符号和的上界

对 [Base59.single](Route59/Base59.lean) 中的素数 $p$，$m=N-p$ 无平方因子，且恰有一个首档素因子 $r$，满足 $100/1149\le\log r/\log N<0.105$。令 $A_N$ 为这个集合的大小，$L_N$ 为其中 $m$ 恰有两个素因子的个数。对于集合中至少有三个素因子的项，定义

$$F_N=\sum_p\left(0.767-\sum_{q\mid m,\ q\ \mathrm{prime}}\max(0,0.2945-\log q/\log N)\right).$$

权重由原有符号权重加 $0.2945$ 得到，保留所有负项。[Net59.lower](Route59/Net59.lean) 已对原权重计入重复首档因子的费用。[Window59.eventual](Route59/Window59.lean) 对每个充分大的偶数证明

$$1.92328131229 H_N<A_N<2.0692325365 H_N,$$

$$0.729741328058 H_N<0.5775 L_N+F_N<1.19498178983 H_N.$$

[Shift59.rank](Route59/Shift59.lean) 证明总因子数至少六时，平移后的权重非正。集合中正权候选超过 $1.2636213472 H_N$ 个，其中可能包括三、四、五因子项。二因子项由 [Band59.strict](Route59/Band59.lean) 保证满足 $m=rq$ 且 $r<q^{0.11731845}$。尚未证明二因子项必定存在。

**缺少的充分条件**是 $F_N\le0.72973934188 H_N$。[Shift59.count](Route59/Shift59.lean) 在此前提下给出 $D_b(N)>(3439258/10^{12})H_N$，适用范围为 $b\ge0.11731845$，包含目标 $0.699998$。[Pool59.eventual_count](Route59/Pool59.lean) 允许逐个偶数任选两条路线之一。若要从指定的 $E_7(14000)$ 起证明论文的计数命题，[Pool59.article](Route59/Pool59.lean) 还要求从该处起的 Prefix54.Uniform。当前只知道它对充分大的整数成立。

## 模型能说明什么

[连续乘积模型](model59/README.md) 中，旧的三因子正项单独就超过 $0.1717184H_N$，大于旧路线对三、四因子合计的要求 $0.15162451054H_N$。新有符号和的模型上界小于 $0.675385H_N$，逐项取正部后仍小于 $0.676329H_N$。模型记录沿用早期更严的试算门槛 $0.72603178875H_N$。有理区间计算只验证指定的积分，既没有给出真实素数上的误差，也不能反驳旧的逐偶数命题。Lean 没有将模型结论用作前提。

## 复核

按 [THIRD.md](THIRD.md) 及上游说明准备依赖，其中 [85 份外部文件](verification/linear52.sha256) 按清单单独取得。在 paper 目录运行以下命令，最后一个编译输出目录应当尚不存在。

~~~sh
lake env python3 tools/rows59.py ../../bv-work ../../route-work ../../linear-work ../../signed-work ../../net-work ../../positive-work ../../balance-work ../../anchor-work ../../third-work ../../shift-work --jobs 4
python3 -I -B -W error model59/verify.py
python3 -I -B -W error model59/shifted.py
~~~

两台主机使用 Lean 4.36.0 与 mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 独立编译[本批 27 个模块](verification/rows59.sha256)，复用已核验的上游依赖。两份[对象清单](verification/objects59.sha256)与[230 项声明的输出](verification/Check59.txt)分别一致。公理限于 propext、Classical.choice、Quot.sound 的子集。[Nero-Lean](verification/Nero59.json) 检查四个下游调用。DistriLake 0.2.0 在单节点重放 [Check59](Check59.lean)。仓库根目录的 verify.py 核对发布清单和记录，并复算模型证书。

