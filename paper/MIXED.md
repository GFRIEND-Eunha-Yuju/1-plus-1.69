# 混合矩、完整筛和与计数缺口

**尚未得到无条件的 $1+1.699998$。** [Pool60.eventual](Route60/Pool60.lean) 与 [Window60.eventual](Route60/Window60.lean) 的以下估计对每个充分大的偶数 $N$ 都成立，不使用 GRH。$H_N$ 与 $D_b(N)$ 按 [Basic.lean](Article169/Basic.lean) 定义，$D_b(N)$ 按素数 $p$ 去重，$b=349999/500000$。

|逐偶数估计|[上一批](NET.md)|本批|
|---|---:|---:|
|完整筛和 $S_N/H_N$ 的严格下界|55.87604445293|60.91243913292|
|Joint.Pooled 误差参数|2.137241935|1.85744223|
|排除对数 $O_N/H_N$ 的上界|5.25675948|5.253439218|
|联合费用 $(T_N+18O_N)/H_N$ 的上界|196.023923|186.819001|
|$(T_N+18O_N+5.3207547R_N-S_N)/H_N$ 的严格上界|140.14787854707|114.494803631|
|单首档有符号和 $F_N/H_N$ 的严格上界|1.19498178983|1.11971445122|
|足以推出计数结论的 $F_N/H_N$ 上限|0.72973934188|0.73315721247|

$T_N$ 为 Top.total，$R_N$ 为 Third58.refund。倒数第二行是已证明的上界，最后一行是未达到的目标。Joint.Pooled 参数衡量筛和误差，原分配要求 $23333/10^9$，对应的筛和下界约为 $94.346H_N$。表中任何误差参数都不能用作素因子的指数。

## 完整筛和与联合估计

[Pool60.full](Route60/Pool60.lean) 保留空键和 190 个非空键组成的原权重，并证明 $60.91243913292H_N+5.3207547R_N<S_N$。组合下界使用 [Q08](Route60/Q08.lean) 的全部前三档二阶矩、[Q11](Route60/Q11.lean) 的两个混合项与 [Q16](Route60/Q16.lean) 的六类定价。相对于原扣费表，BP16.refund 的下界从 $6.699855912831H_N$ 提高至 $11.73625059283H_N$。

[Q06](Route60/Q06.lean) 保留对角项及额外非负量后给出排除对数上界。[Q12](Route60/Q12.lean) 引入第 3 至 6 号标签的二阶矩，其联合上界在左端还保留 BQ12.credit。[Pool60.gap](Route60/Pool60.lean) 在估计两个总量之前先抵消共用的部分，因此比直接相减更强。这个差的上界仍为正数。

## 从真实素数上的混合矩扣除重复计数

对粗筛幸存者 $p$，设 $m=N-p$。用 $a_p$ 记对数指数落在 $[100/1149,0.105)$ 的不同素因子数，$b_p$ 记落在 $[0.105,0.1345)$ 的不同素因子数。定义见 [Base60](Route60/Base60.lean)。设 $U_N$ 为剔除例外后恰有一个首档素因子的集合。

- [Q11](Route60/Q11.lean) 及 [Q13](Route60/Q13.lean) 证明 $\sum a_pb_p>0.53457668469H_N$。[Q17](Route60/Q17.lean) 证明 $\sum\binom{a_p}{2}b_p\le0.092536175463H_N$。用 [Q04](Route60/Q04.lean) 扣除多重首档及例外后，$\sum_{p\in U_N} b_p>0.349504333763H_N$。
- [Q14](Route60/Q14.lean) 估计 $\sum a_p\binom{b_p}{2}$。[Direct60.distinct](Route60/Direct60.lean) 据此证明 $U_N$ 中满足 $b_p>0$ 的不同素数 $p$ 超过 $0.209797851046H_N$ 个，其中 $b_p=1$ 的超过 $0.070091368329H_N$ 个。这些数不能直接计入 $D_b$。
- [Direct60.debit_lower](Route60/Direct60.lean) 对首档之外的素因子保留不同的区间端点，得到费用大于 $0.057413342010H_N$。[Q10](Route60/Q10.lean) 证明首档内的对数差之和大于 $0.0178539966H_N$。

记 $L_N$ 为 $U_N$ 中 $m$ 恰有两个素因子的项数，$F_N$ 为 [Shift59.shiftedNet](Route59/Shift59.lean) 在平移量 $0.2945$ 处的值。其和式为

$$ F_N=\sum_{\substack{p\in U_N\\\Omega(m)\ge3}}
 \left(0.767-\sum_{q\mid m,\ q\ \mathrm{prime}}\max(0,0.2945-\log q/\log N)\right). $$

[Q18](Route60/Q18.lean) 证明该和只需计入三至九因子项。由 [Q15](Route60/Q15.lean)、[Q09](Route60/Q09.lean) 和上述逐偶数费用，得到

$$0.73315919865 H_N<0.5775 L_N+F_N,\qquad
F_N+0.5595322 L_N<1.11971445122H_N.$$

这两条不等式单独允许 $L_N=0$。若能证明 $F_N\le0.73315721247H_N$，[Window60.short_count](Route60/Window60.lean) 将给出 $L_N>(3439258/10^{12})H_N$。已证明上界与这个充分条件的系数还差 $0.38655723875$。

## 三个可替代的充分条件

[Pool60.combine](Route60/Pool60.lean) 允许在同一偶数上任选以下一条。每一条都尚缺解析证明。

1. $\mathrm{Sharp54.bill}(N)-5.3207547R_N\le60.91237722627H_N$。
2. $F_N\le0.73315721247H_N$。
3. [Base59.active](Route59/Base59.lean) 中三因子与四因子的项数之和至多为 $0.58584621191H_N$。[Pool60.candidates](Route60/Pool60.lean) 已将 [Q19](Route60/Q19.lean) 的正权候选数下界提高到 $0.58584965117H_N$，其中仍包含这两类。

[Pool60.eventual_count](Route60/Pool60.lean) 仍带有 sufficient N 这个前提。若要从 $E_7(14000)$ 开始证明论文计数结论，[Pool60.article](Route60/Pool60.lean) 还需要从该点起的 Prefix54.Uniform。已证明该分布估计最终成立，未给出所需的显式起点。

## 哪一种单标记方法无法支付费用

[Q20](Route60/Q20.lean) 的 Cover 要求非负单标记费用、半层级截断以及四因子形状的覆盖不等式。在该模型的可积性条件下，直接费用至少为 5.81，收入小于 5.33，净余量严格小于 $-0.48$。switch_gap 还证明，按其中指定的倍率 4 换序定价，即使不计其他费用也会超过收入 1.17 以上。两个结论各有明确的假设范围，不排除改变联合定价或分解方式。[独立有理数复算](model60/README.md) 只涉及模型，不充当素数估计前提。

## 重放

按 [NET.md](NET.md) 及其上游说明准备依赖，其中 [85 份外部文件](verification/linear52.sha256) 按单独清单取得。然后在 paper 目录执行以下命令。最后一个编译输出目录应当尚不存在。

~~~sh
lake env python3 tools/rows60.py ../../bv-work ../../route-work ../../linear-work ../../signed-work ../../net-work ../../positive-work ../../balance-work ../../anchor-work ../../third-work ../../shift-work ../../mixed-work --jobs 4
python3 -I -B -W error model60/verify.py | cmp - model60/verification.txt
~~~

两台主机独立编译[本批 28 个模块](verification/rows60.sha256)，复用已核验上游，使用 Lean 4.36.0 与 mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842。[对象清单](verification/objects60.sha256)和 [256 项声明的输出](verification/Check60.txt)分别逐字节一致。公理限于 propext、Classical.choice、Quot.sound 的子集。[Nero-Lean](verification/Nero60.json) 核对四个下游调用。DistriLake 0.2.0 在单节点重放 [Check60](Check60.lean)。仓库根目录的 verify.py 核对文件清单、已有记录并复算模型证书，Lean 复编使用上面的命令。

