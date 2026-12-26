# 完整带符号筛和的无条件渐近正性

**1+1.699998 的无条件主定理仍开放。** [最新 Lean 结果](MIXED.md) 对每个充分大的偶数证明完整筛和 S > 60.91243913292 Hₙ，Joint.Pooled 参数降至 1.85744223。单首档有符号和已证明 F < 1.11971445122 Hₙ，证明 F ≤ 0.73315721247 Hₙ 即足以推出目标计数。

[Positive55.eventual](Route55/Positive55.lean) 证明，对每个充分大的偶数 $N$，

$$
S_N=\mathrm{sumAP}(N,\mathrm{small}(N,\mathrm{ordinary}),\mathrm{Joint.combined}(N))
>34.85502293\,H_N>0.
$$

同一定理给出 `Joint.Pooled N 3.305077`。这里的误差参数只用于筛和，不能解释成因子指数。原先按 $23333/10^9$ 分配的误差要求 $S_N/H_N$ 至少约为 $94.345979276$。本次完成了正性，**原文 §3.12 的无条件计数下界仍为开放问题**。正性证明不依赖 GRH 或外加论文断言，也没有得到分布估计的显式起点。

## 如何处理负贡献

上次的[四项下界](FOUR.md)留下 187 个标记行的净额。这里直接从[全部权重](Article169/Weight.lean)出发。对每个通过普通粗筛的素数 $p$，取 $N-p$ 的不同素因子组成的低标签序列 $s_p$。标签可以重复。记 $h_p$ 为其中标签小于 3 的项数，$M=\sum_p\binom{h_p}{2}$，$C_i$ 为标签 $i$ 在全部序列中出现的总次数，$C$ 为通过粗筛的素数个数。令 $d_i$ 为 [Duo55.fee](Route55/Duo55.lean) 除以 $10^7$。

[逐点比较](Route55/Positive55.lean)与[求和恒等式](Route55/D04.lean)给出

$$
 S_N \ge 18C-\sum_{i=0}^{15}d_i C_i-10.65 M.
$$

- [D01](Route55/D01.lean) 对长度至多 8 的序列将三标记的损失分配给包含在其中的标签对。同一位置对至多落入 6 个三元组，前三区间内的每对另扣 10.65。[D16](Route55/D16.lean) 用严格整数预算将更长的序列限制到长度 9 至 11。[D17](Route55/D17.lean) 将长度 9 的枚举分段后交给内核核验。由此无需假设遗漏行的符号。
- [D15](Route55/D15.lean) 为 16 个区间分别选择筛层级，逐段证明筛函数和倒数质量上界。费用与区间宽度、筛函数上界的加权和精确为 $13.8025170470689194056161$。[L11](Route55/L11.lean) 和 [D10](Route55/D10.lean) 分别给出所需乘积密度的下界和上界。
- [D03](Route55/D03.lean) 将 $M$ 写成无序素数对的实际筛计数。[Double55](Route55/Double55.lean) 覆盖六个标签对类别。[D05](Route55/D05.lean) 给出倒数和上界 $0.09475$，[D07](Route55/D07.lean) 给出筛函数上界 $1.342892$。模数误差由 [L17](Route55/L17.lean) 统一控制。
- 令 $E$ 为 [Charge55.totalErr](Route55/Charge55.lean)。[Band55.small_error](Route55/Band55.lean) 在同一前缀分布条件下给出 $E\le H_N/10^{139}$。[Prefix54.eventual](Route54/Prefix54.lean) 对所有充分大的 $N$ 给出这个条件。以下各界在同一 $N$ 上成立。

|量|Lean 使用的界|
|---|---|
|$18 C$|$\ge (230.4478301755216752-54/10^{139})H_N$|
|$\sum_i d_i C_i$|$\le (13.8025170470689194056161\cdot1.000001\cdot12.90234)H_N+44.4905661 E$|
|$10.65M$|$\le 17.507861363076621 H_N+191.7 E$|

## 与目标的距离

[Sharp54.account](Route54/Sharp54.lean) 中还要扣除

$$
 B_N=\mathrm{Top.total}+18\,\mathrm{OffDiagonal.count}
       -\mathrm{J07a.credit}-\mathrm{V17.saving}.
$$

[Positive55.eventual_count](Route55/Positive55.lean) 证明，对充分大的偶数，**若** $B_N\le34.85496102 H_N$，则 $D_{0.699998}(N)>3439258H_N/10^{12}$。这是一个充分条件。当前 [BL12.active24_eventually](Route55/L12.lean) 仅将前两项之和控制在 $324.475 H_N$ 以内。现有界不足以核销该费用。还可改进 $S_N$ 或同时估计 $S_N-B_N$。对 $N\ge E_7(14000)$ 的显式版本，还需要在这个范围内建立相应分布估计。全偶数结论未由本页推得。

## 重放

先按 [FOUR.md](FOUR.md) 和其中链接的依赖说明准备上游源码及编译目录。外部源码仍按原清单单独取得。以下命令在 paper 目录执行，最后一个目录应当尚不存在。

~~~sh
lake env python3 tools/rows55.py ../../bv-work ../../route-work ../../linear-work ../../signed-work ../../net-work ../../positive-work --jobs 4
~~~

两台主机用 Lean 4.36.0 和 mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 分别从[此批源码](verification/rows55.sha256)编译 46 个模块，得到相同的[对象清单](verification/objects55.sha256)和[330 条声明的核验记录](verification/Check55.txt)。所有公理均在 propext、Classical.choice 和 Quot.sound 范围内。另用 DistriLake 0.2.0 单节点重放 [Check55](Check55.lean)，用 [Nero-Lean](verification/Nero55.json) 复核四个下游调用。根目录 verify.py 检查本地文件和已有记录。
