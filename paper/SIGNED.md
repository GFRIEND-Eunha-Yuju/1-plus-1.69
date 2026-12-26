# 合并筛和的逐偶数下界

**1+1.699998 的无条件主定理仍开放。** [最新 Lean 结果](MIXED.md) 对每个充分大的偶数证明完整筛和 S > 60.91243913292 Hₙ，Joint.Pooled 参数降至 1.85744223。单首档有符号和已证明 F < 1.11971445122 Hₙ，证明 F ≤ 0.73315721247 Hₙ 即足以推出目标计数。

在 $b=349999/500000$、$N\ge E_7(14000)$ 为偶数的范围内，下面的有限和不等式已在 Lean 中证明。**原文 §3.12 的无条件计数下界仍然开放。** 此页只讨论 [原文路线](README.md)。

## 三组估计

用 $S$ 表示 Joint.combined 在普通筛截点上的实际筛和，$H_N$ 对应 Lean 中的 H N。[Ideal53.sharp](Route53/Ideal53.lean) 给出一套同时使用以下三个条件的充分判据。其他误差分配见[逐行预算](BARRIER.md)。

|估计|本次证明达到的界|这套判据要求的界|
|---|---|---|
|[合并筛和](Route53/S14.lean)|$S/H_N\ge -3043.252$，充分大时 $>-2990.17225746$|筛和的一个显式下界至少为 $94.34597928H_N$|
|[角域](Route52/Transfer52.lean)|保留 5 个秩和 19 个收费组|每组容差 $5/10^6$，共 24 项|
|[严格排除对](Route53/S15.lean)|计数 $\le 10.57629H_N$，可取 Pricing.Upper 参数 8.21017|Pricing.Upper 参数 $1/10^5$|

S14.original_lower 同时保留了另一条下界 $18\,\#\mathrm{survivors}-3165.516H_N$。原先的显式下界是 $-3347.13H_N$。S14.pooled 已给出 Joint.Pooled N 174.312。这个参数越小越好，计数证明采用 $23333/10^9$。[S18](Route53/S18.lean) 另证旧层级可回收至少 $0.00023H_N/\log N$。S15 使用不同筛权，两项增益尚不能相加。

## 从行表到一个余项

1. [Marked53.exact_obs](Route53/Marked53.lean) 将每个标记行的实际观测量写成符号乘以不同素因子子集的和，保留相同标签的重数。按[原表](Route52/Book52.lean)分出两项粗筛，权重为 12.6792453 和 5.3207547。第二项包含特殊键 [2001] 的作用。剩余 189 行中 87 行走下界，102 行走上界。三标记的 86 行全在上界一侧。
2. [Scheme53.restrict](Route53/Scheme53.lean) 保留与 $N$ 互素且通过截点检查的子集。[Test53](Route53/Test53.lean) 将两种预筛不等式用于这些真实计数。下界可先减去第三标记的上界，再加第四标记的下界。每个子集可以单独选择筛层级与截点。简单方案总是合法。
3. 对序列 $x(d)$，[Kernel53](Route53/Kernel53.lean) 的余项含 $x(\mathrm{lcm}(d,q))-g(q)x(d)$。取 $x(d)=X/\varphi(d)$，在每个合格子集及后续两代中，相关模数互素，[Ideal53.cancel](Route53/Ideal53.lean) 使这个差精确为零。对实际素数计数并没有这样的结论。

[Signed53](Route53/Signed53.lean) 先将带符号的筛估计合并为线性表达式 $B_a$。记 $A_N(d)$ 为筛前素数池中满足 $d\mid N-p$ 的个数。对任意合法方案 $a$ 和实数 $X$，[Ideal53.signed](Route53/Ideal53.lean) 证明

$$
 M_a(X) + B_a\bigl(A_N-X/\varphi\bigr) \le S,\qquad M_a(X)=B_a(X/\varphi).
$$

两项之和等于 $B_a(A_N)$，因此改变 $X$ 本身不会提高下界。保留符号可以先合并相同模数的贡献。仍需选出有效方案，估计主项、限制实际余项，再满足表中另两组条件。[Ideal53.article](Route53/Ideal53.lean) 的参数中完整保留了这些要求。

## 复核

先按 [BARRIER.md](BARRIER.md) 编译主库、外部 BV 库、Route52 和预筛适配器。本次 27 个模块依赖该适配器，需要与[源文件哈希](verification/linear52.sha256)相符的 85 个原包文件。复核时无法从原 GitHub 仓库取得公开副本，本仓库未包含这 85 个文件。随后在 paper 目录运行

~~~sh
lake env python3 tools/rows53.py ../../bv-work ../../route-work ../../linear-work ../../signed-work --jobs 4
~~~

两台主机在 Lean 4.36.0、mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 下重新编译了[本批源码](verification/rows53.sha256)，[对象清单](verification/objects53.sha256)与[核验日志](verification/Check53.txt)一致。[48 条声明](Check53.lean)中 sign_counts 不依赖公理，其余只用 propext、Classical.choice 和 Quot.sound。另用 DistriLake 0.2.0 单节点重放检查入口，用 [Nero-Lean](verification/Nero53.json) 检查四个定理的下游调用。根目录的 verify.py 用于核对源码与记录，重放证明需运行 Lean。

