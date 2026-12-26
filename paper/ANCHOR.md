# 带指定小素因子的正下界与计数缺口

**1+1.699998 的无条件主定理仍开放。** [最新 Lean 结果](MIXED.md) 对每个充分大的偶数证明完整筛和 S > 60.91243913292 Hₙ，Joint.Pooled 参数降至 1.85744223。单首档有符号和已证明 F < 1.11971445122 Hₙ，证明 F ≤ 0.73315721247 Hₙ 即足以推出目标计数。

**无条件结论适用于每个充分大的偶数。** [Disjoint57.eventual](Route57/Disjoint57.lean) 给出超过 $2.1193775954 H_N$ 个不同的素数 $p<N$，满足 $N-p$ 无平方因子、含一至四个素因子，且每个因子至少为 $N^{100/1149}$。这些候选中仍需筛出满足原文 [Fits](Article169/Basic.lean) 的部分。无条件的 $1+1.699998$ 和指定阈值计数仍开放。

## 两个互不相交的集合

记 $x_q=\log(q)/\log(N)$，$w(q)=\max(0,0.2945-x_q)$。权重先在全部普通粗筛幸存者上求和，再处理例外项并保留正权重。

|集合|每个 $p$ 的权重|因子个数|个数除以 $H_N$ 的严格下界|
|---|---|---|---:|
|[Base57.candidates](Route57/Richert57.lean)|$0.178-\sum_{q\mid N-p}w(q)$|1 至 3，所有 $x_q>0.1165$|1.508278017|
|[Anchor57.survivors](Route57/AnchorPrice57.lean)|$\sum_r(0.265-\sum_{q\ne r}w(q))$|2 至 4，至少一个 $x_r<0.105$|0.6110995784|

求和只取 $N-p$ 的不同素因子。第二行的 $r$ 遍历第一档 $100/1149\le x_r<0.105$。两个集合互斥，计数相加不会重复。[BM01.mass](Route57/M01.lean) 将第二行总权重拆为第一档计数的 $0.265$ 倍减去十六档有序素因子对的费用。[BM15.explicit_error](Route57/M15.lean) 对每档积分，给出费用上界 $0.474523652H_N+96E_N$，其中 $E_N$ 为 Charge55.totalErr。[BM02.late](Route57/M02.lean) 排除含五个及以上素因子的正权重干净候选。[BM05.fits](Route57/M05.lean) 证明其余候选中的两因子情形自动满足目标指数。

## 哪个估计足以完成计数

设 $A_j$ 为第二行中恰有 $j$ 个素因子的候选的权重之和。记 $D=D_{0.699998}(N)$。[AnchorPrice57.residual](Route57/AnchorPrice57.lean) 已证明

$$0.161941388286 H_N < 0.265D + A_3 + A_4.$$

于是只要 $A_3+A_4\le0.16194047688H_N$，就有 $D>(3439258/10^{12})H_N$。该上界是尚未证明的充分条件。原文指定的 $E_7(14000)$ 起点还需对整个范围证明 Prefix54.Uniform，目前只知它最终成立。精确量词见 [eventual_count 与 article](Route57/Disjoint57.lean)。

[BM11.charge_three](Route57/M11.lean) 给出三因子的分档上界。[BM16.charge_eq](Route57/M16.lean) 把合计费用写成在 Angle.live 上取正部的精确总和。该文件还证明当低标签为 $[0,0]$ 时，旧正部为零而新权重大于 $0.115$，故只要这种候选存在，单独放大旧正部就无法逐点控制新费用。这条蕴含不保证相应候选存在。

## 其他逐偶数估计及模型检验

和[上一批](BALANCE.md)相比，[BG06.eventual](Route57/G06.lean) 将排除对个数的上界从 $8.002621H_N$ 改进至 $6.22412H_N$。[BG12.joint](Route57/G12.lean) 将角域与排除对的联合上界由 $206.301666267234H_N$ 改进至 $197.534852351H_N$。此外 [BM17.eventual000](Route57/M17.lean) 给出第一档无序三元组总量上界 $0.021064857 H_N$。

[有限模型](model57/README.md) 固定两种粗筛总量及一、二阶理想矩。再固定普通截断完整支持的 34 个理想三阶矩时，预算域最小值超过 $96.3972$。换成逐项偏紧的筛法上界时，存在低于 $93.7397$ 的可行解。两者分处原分配所需的约 $94.346$ 两侧。证书使用整数、有理区间与原始表格重算，只约束该模型，不作为素数估计或 Lean 前提。

## 复核

先按 [BALANCE.md](BALANCE.md) 准备上游及[单独取得的 85 份源码](verification/linear52.sha256)。在 paper 目录运行，最后一个编译输出目录须尚不存在。

~~~sh
lake env python3 tools/rows57.py ../../bv-work ../../route-work ../../linear-work ../../signed-work ../../net-work ../../positive-work ../../balance-work ../../anchor-work --jobs 4
python3 -I -B model57/verify.py
~~~

两台服务器分别用 Lean 4.36.0 与 mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 编译[本批 45 个模块](verification/rows57.sha256)。[对象清单](verification/objects57.sha256)与[335 条声明的核验输出](verification/Check57.txt)分别一致。公理仅来自 propext、Classical.choice、Quot.sound 的子集。[Nero-Lean](verification/Nero57.json) 检查四个下游调用。DistriLake 0.2.0 在单节点重放 [Check57](Check57.lean)。仓库根目录的 verify.py 复核清单、已有记录及有限模型证书，重新编译 Lean 请按各批次说明执行。
