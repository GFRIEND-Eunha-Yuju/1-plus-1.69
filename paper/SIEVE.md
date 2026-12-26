# 逐偶数筛与误差预算

**1+1.699998 的无条件主定理仍开放。** [最新 Lean 结果](MIXED.md) 对每个充分大的偶数证明完整筛和 S > 60.91243913292 Hₙ，Joint.Pooled 参数降至 1.85744223。单首档有符号和已证明 F < 1.11971445122 Hₙ，证明 F ≤ 0.73315721247 Hₙ 即足以推出目标计数。

[前一阶段的结果](BARRIER.md) 包括精确双标记分解、逐行预算和非对角计数改进。本文保留 Joint46 的推导。后续的[主项下界和角域证明](MOMENT.md) 已经解决其中 i = 11 的正部上界。

本轮补上了有限筛、例外集、行权合并和误差预算的证明。**还没有证明无条件的 1+1.699998。** 以下取 b = 349999/500000，N ≥ E₇(14000)。计数 D 按素数 p 去重。误差预算以 [H](Article169/Basic.lean) 为归一化尺度。

## 先看已无条件证明的界

[Joint.finite_joint](Article169/Joint.lean) 对每个这样的整数 N 和任意自然数 k 都成立，连偶性也不需要。记 Lₖ 为合并权的有限 Bonferroni 下筛，C 为高区间中 r < q 的排除对数。则

$$
D_b(N) \ge \frac{L_k - H_N/10^{100} - \operatorname{loss}(N,W)}{18}
         - C - H_N/10^{99}.
$$

右端可以为负。要推出原文的计数常数还需要下节中的解析估计。

* [Exceptions.every_row](Article169/Exceptions.lean) 逐行控制小乘积、粗筛后带平方因子的余数和整除 N 的素数。去掉并集后，每个行和改变至多 Hₙ/10¹⁰⁰。[Sift.row_error](Article169/Progressions.lean) 单独给出原行和与等差数列容斥和的误差。这是两种比较，合并筛并没有把它们逐行反复扣费。
* [Bonferroni.per_row](Article169/Bonferroni.lean) 对正部使用 2k+1 阶，对负部使用 2k 阶。得到逐行下界 lower − Hₙ/10¹⁰⁰。达到全深度时容斥精确，所涉模数仍可能非常大。
* [Joint.joint_error](Article169/Joint.lean) 先按表中系数合并有符号权，再做一次容斥。整个加权和的绝对误差至多 Hₙ/10¹⁰⁰。[Joint.pooled_iff](Article169/Joint.lean) 证明下筛存在性等价于主项加带符号余项的下界，主项参数 M 可任取。这里没有假定余项小。
* [OffDiagonal.sandwich](Article169/OffDiagonal.lean) 证明 C ≤ highB 及 B ≤ C + Hₙ/10⁹⁹，已处理低乘积与对角线。[Pricing.rounding](Article169/Pricing.lean) 验证第七层替换及向上取整，得到 6.633776680679。它只检查价格运算。

## 合并筛还缺什么

[Joint46](Article169.lean) 要求对每个达到阈值的偶数 N，同时找到 er、ea、eb，使 ea ≥ 10⁻⁹⁸ 且 er + ea + eb + 10⁻⁹⁸ ≤ 1/25000，满足以下三组不等式。

|输入|需要证明的估计|已处理的部分|
|---|---|---|
|[Joint.Pooled](Article169/Joint.lean)|某个深度 k 有 Lₖ ≥ (R − 18 er) Hₙ。|允许不同行互相补偿。等差数列筛恒等式、截断方向、整除 N 的例外误差已证。|
|[Joint.Groups](Article169/Joint.lean)|对 i = 3,…,11，扣费后正部和 ≤ (pᵢ + 16 ea/25) Hₙ。对 i = 0,…,18，区间收费和 ≤ (aᵢ + 16 ea/25) Hₙ。|[角域分解](Article169/Angle.lean) 与价目汇总已证。第 20 个区间收费恒为零。28 组共用 17.92 ea，余量覆盖清理误差。|
|[Pricing.Upper](Article169/Pricing.lean)|C ≤ (adjusted · log(500000/349999) + eb) Hₙ。|[严格排除对](Article169/Q16.lean) 按 r 求和，要求 log r > 0.41175 log N、r < q、qᵇ < r、rq < N 和 N − rq 为素数。|

[联合推导](Article169.lean) 中 joint_count 从 Joint46 推出 D₀.₆₉₉₉₉₈(N) > (3439258/10¹²) Hₙ，joint_exponent 推出 r⁵⁰⁰⁰⁰⁰ ≤ q³⁴⁹⁹⁹⁹。两者都保留该参数。既没有用 GRH，也没有把预印本里的估计当公理。全偶数 1+1.9996 的输入仍见 [OPEN](OPEN.md)。

## 逐行方案与可复算账表

[Analytic46](Article169.lean) 是另一组充分条件。toJoint46 已证明它蕴含 Joint46。它要求 [RowsAt](Article169/FiniteSieve.lean)、[AngularBounds 和 Upper](Article169/Pricing.lean)。这一方案的角域每项使用 ea/2，包含最后一个自动为零的收费项。每个 N 都可以选择下表其中一种分配。

|方案|两条粗筛之外的标记行|行预算 er|角域 ea|排除 eb|
|---|---:|---:|---:|---:|
|标准|189|0.0000132|0.000010|0.000010|
|仅用 [9,9] 的非负性|188|0.0000309|0.000005|0.000004|

1. [账表](rows.tsv) 有 1 条粗筛和 190 条标记，index 从 0 开始。原表见 [Ledger](Article169/Ledger.lean)。before、price、tolerance_numerator 和 target_numerator 的公分母都是 70000000000000000，amp 与 combined_amp 的公分母都是 10⁷。price 已包含符号。替换过的八行只按最终价格入账。
2. [Q01.switch_count](Article169/Q01.lean) 把 [2001] 的行和写成第二个粗筛计数减第一个粗筛计数。两条粗筛的分界依次是 100/1149 和 21/200，合并后的权重为 12.6792453 和 5.3207547。表内 [2001] 的 target_numerator 现对应第二个粗筛的正下界。
3. 两个粗筛目标从各自价格扣 330/10⁹。其他活跃标记行给下筛的容差为 329/10⁹，另有 1/10⁹ 可覆盖行误差。[Budget.paid](Article169/Budget.lean) 及 [FiniteSieve.budget](Article169/FiniteSieve.lean) 验证加权误差及总预算。可选方案用 [9,9] 的非负性覆盖该行，在角域和排除项上付出更严格的要求。
4. OPEN_ROOT 和 OPEN_MARK 标记尚缺的数值下界。NONNEGATIVE 表示只在可选方案中免去该行的数值下界。这里没有把 190 行的数值目标标成已证。

## 重放与核验范围

按 [README](README.md) 编译。下列命令从 paper 目录执行。ranks.py 校验 [Zenodo 24739367](https://zenodo.org/records/24739367) 源包 SHA-256 后执行其中的 advance-replay.py，按素因子个数重组费用。请在隔离环境中使用 Python 3.10 或更新版本。

```sh
mkdir -p scratch
python3 -B tools/rows.py > scratch/rows.tsv
cmp rows.tsv scratch/rows.tsv
python3 -B tools/ranks.py Source-and-computations.zip scratch/Ranks.lean
cmp Article169/Ranks.lean scratch/Ranks.lean
```

脚本检查了 32,044 个模式，其中 15,629 个有正费用。提取的只有按组分摊的两类费用，原程序的早期指数和行总价不参与最终结论。[Ranks](Article169/Ranks.lean) 核验汇总整数恒等式。Lean 没有逐一证明模式的解析上界，也没有验证 Python 程序本身的正确性。最终使用的行总价来自替换后的 Ledger。

[第一次构建记录](verification/clean3.txt) 与[独立复核记录](verification/clean1.txt) 对应同一批 [336 个模块](verification/sources.sha256)。[审计输出](verification/Audit.txt) 展示条件和定理签名。[公理清单](verification/Article169.txt) 与证明所需参数必须一起看。
