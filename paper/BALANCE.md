# 完整筛和、角域与排除对的联合估计

**1+1.699998 的无条件主定理仍开放。** [最新 Lean 结果](MIXED.md) 对每个充分大的偶数证明完整筛和 S > 60.91243913292 Hₙ，Joint.Pooled 参数降至 1.85744223。单首档有符号和已证明 F < 1.11971445122 Hₙ，证明 F ≤ 0.73315721247 Hₙ 即足以推出目标计数。

**无条件进展适用于每个充分大的偶数。原文 §3.12 尚未证明。** [Balance56.eventual](Route56/Balance56.lean#L70) 在同一个 $N$ 上给出下列四项结果。$H_N$ 是原文所用的正归一化因子，$S_N$ 是 [Joint.combined](Article169/Joint.lean) 的完整筛和，含空键和全部 190 个非空键。$O_N$ 指 OffDiagonal.count，$T_N$ 指 Top.total。

|量|[上次估计](POSITIVE.md)|本次估计|
|---|---:|---:|
|$S_N/H_N$ 的严格下界|34.85502293|48.91130681|
|Joint.Pooled 的误差参数|3.305077|2.524172|
|$O_N/H_N$ 的上界|此前显式上界约 10.50845|8.002621|
|$(T_N+18O_N)/H_N$ 的上界|324.475|206.301666267234|

这里的误差参数与因子指数是不同的量。原分配要求误差 $23333/10^9$，对应的筛和下界系数约为 $94.345979276$。计数目标的指数始终为 $b=349999/500000$。

## 正负项如何合并

[Switch56.ledger](Route56/Switch56.lean) 用原来的普通粗筛计数 $C$、移位粗筛计数 $C'$、修正后的单标记损失 $U$ 和双标记损失 $V$ 给出

$$
S_N\ge 12.6792453 C+5.3207547 C'-U-V .
$$

$U$ 从原先的单标记损失中减去 $5.3207547$ 倍的第零带计数。[E11.correction](Route56/E11.lean) 处理第零带中含多个不同素因子时重复收取的切换费用。[E09](Route56/E09.lean) 和 [E10](Route56/E10.lean) 分别覆盖长度至多 8 和长度 9 至 11 的低标签序列。下表中的双标记扣费按位置计数，同一标签可以来自不同素因子。

|无序标签对|00|01|02|11|12|22|
|---|---:|---:|---:|---:|---:|---:|
|扣费|10.6415096|4.9861635|5.4753144|10.6415096|0.5660375|0.9666669|

在同一分布条件下，[Integrated56](Route56/Integrated56.lean) 和 [E04](Route56/E04.lean) 证明 $C>12.89544895 H_N$ 与 $C'>10.638507 H_N$。令 $E$ 为 Charge55.totalErr。[E15](Route56/E15.lean) 对单标记积分，[F15](Route56/F15.lean) 与 [Corners56](Route56/Corners56.lean) 在标签对的区间矩形上从四个角点控制筛函数。结果为

$$
 U\le163.58618885H_N+720E,\qquad V\le7.61195095H_N+198E .
$$

[Band55.small_error](Route55/Band55.lean) 给出 $E\le H_N/10^{139}$。[Prefix54.eventual](Route54/Prefix54.lean) 无条件给出充分大时所需的分布条件。由此得到上表的筛和下界。另一路 [Balance56.graded_lower](Route56/Balance56.lean) 不使用切换返还，独立给出 $48.49431078 H_N$ 的下界。

[E12.weighted](Route56/E12.lean) 按低标签分组支付角域和排除对费用。[E02](Route56/E02.lean) 与 [F01](Route56/F01.lean) 在同一个分布条件下证明联合上界。[E06](Route56/E06.lean) 对排除对另取截点 $0.2499$。联合界已含 $18O_N$，不能再加一次。在原文显式区间 $N\ge E_7(14000)$ 上，不要求分布条件的两个上界为 [1040.58147434](Route56/Balance56.lean#L57) 和 [10.506876817375](Route56/E13.lean)，分别对应联合费用与排除对数除以 $H_N$。

## 计数的两条未完成路线

令 $B_N=T_N+18O_N-\mathrm{J07a.credit}-\mathrm{V17.saving}$。[Balance56.count](Route56/Balance56.lean#L78) 表明，在前缀分布条件成立时，若 $B_N\le48.91124490H_N$，就能推出 $D_{0.699998}(N)>3439258H_N/10^{12}$。目前联合上界为扣除两项返还前的估计。它离这条充分条件仍很远。要得到文章指定起点，还需控制从 $E_7(14000)$ 开始的分布误差。

[E16.gap](Route56/E16.lean#L34) 先消去高区间，把 $S_N-B_N$ 与下式之差的绝对值控制在 $18H_N/10^{100}$ 以内，

$$
\mathrm{Cut.remainder}+\mathrm{J07a.credit}-\mathrm{Five.total}.
$$

在原文区间内直接证明该式至少为 $0.000061906645H_N$ 也足够。[Balance56.article](Route56/Balance56.lean#L90) 对每个偶数允许这两条充分条件任选其一。这里保留了未证明的假设。

[E16.difference](Route56/E16.lean#L150) 还给出一个不同的逐偶数不等式。对普通粗筛留下的 $p$，用 $k_p$ 记录 $N-p$ 中标签小于 17 的不同素因子数，用 $Q$ 记录 Angle.live 中满足 $k_p=1$ 且 $N-p$ 的素因子列表长度为 3 的项数。则

$$
D_{0.699998}(N)\ge 2\#\{p:k_p>0\}-\sum_p k_p-Q-H_N/10^{107}.
$$

该式仍需要三素因子计数和前两项之差的联合控制。

## 二阶矩的限制

[有限模型和精确证书](model56/README.md) 固定理想普通与移位粗筛总量、16 个一阶矩和 136 个无序二阶矩。对全部 44,542 个允许低标签序列，完整权重的最小期望值除以 $H_N$ 落在 $[79.9464244122,79.9464244123]$。再限定到 24,013 个有额外几何限制的序列，区间变为 $[79.9508581771,79.9508581772]$。两者都低于 80。只使用这些理想矩，无法保证原分配所需的约 94.346。需要利用更多算术信息，例如三因子分布，或者直接控制抵消后的余项。

这是**有限矩模型**的结论。证书由 Python 整数和有理数区间运算验证，未作为 Lean 输入。没有断言这些抽象分布能由实际素数实现，也没有得到真实筛和的反例。

## 复核

先依照 [POSITIVE.md](POSITIVE.md) 及其链接准备上游依赖，含外部来源的 [85 份文件](verification/linear52.sha256)。在 paper 目录执行以下命令，最后一个 Lean 编译目录应当尚不存在。

~~~sh
lake env python3 tools/rows56.py ../../bv-work ../../route-work ../../linear-work ../../signed-work ../../net-work ../../positive-work ../../balance-work --jobs 4
python3 -B model56/verify.py
~~~

两台主机分别用 Lean 4.36.0、mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 从[这批源码](verification/rows56.sha256)编译 32 个模块。两份[对象清单](verification/objects56.sha256)与[220 条声明的输出](verification/Check56.txt)一致。全部声明仅使用 propext、Classical.choice、Quot.sound 的子集。另以 DistriLake 0.2.0 单节点重放 [Check56](Check56.lean)，用 [Nero-Lean](verification/Nero56.json) 检查四个下游调用。根目录 verify.py 核对发布文件、已有记录，并重新计算两份有限模型证书。
