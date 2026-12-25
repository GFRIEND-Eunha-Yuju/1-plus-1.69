# 筛主项、净损失与排除对

本页说明 [Zenodo 24739367](https://zenodo.org/records/24739367) 定理 3.12 的一条补充推导。原文和数表的作者见 [README](README.md)。下面的有限乘积证明独立于原文的筛积分估计。

**仍然缺少逐偶数的解析估计。** 已证明的是无条件的主项下界、角域第 11 组的消失及一个排除对上界。目标计数定理 [count47](Article169.lean) 仍接收 Analytic47。[exact47](Article169.lean) 证明它和上一版 Joint46 等价，因而可以沿用旧分支上的任何进展。

## 1　要比较的是哪两个量

设 N 是任意达到 E₇(14000) 的偶数，L = log N，b = 349999/500000。沿用 [原定义](Article169/Basic.lean) 的奇异级数和尺度 $H_N=C_N N/L^2$。令 X 为小于 N、满足 N−p > 1 且 p 不整除 N 的素数 p 的个数。筛集 S 是所有小于 $N^{100/1149}$ 且不整除 N 的素数。记

$$
V=\prod_{q\in S}\left(1-\frac1{q-1}\right),\qquad
M=18XV.
$$

[sharp_density 和 main_bound](Article169/Sharp.lean) 给出

$$
V\ \ge\ 9.236\,C_N/L,\qquad M>115.23\,H_N.
$$

[端点复核](Endpoint.lean) 直接将主项下界用于 N = E₇(14000)。检查文件只在本地证明作用域内把幂塔定义标成 irreducible，避免 elaborator 试图计算整个自然数。内核检查的项直接应用 main_bound，见[端点输出](verification/Endpoint.txt)。这项复核不要求 Analytic47，也不推出该端点的表示计数下界。

**M 是常数权 18 的筛主项。** 设 T 为筛后非空标记的有符号总和。设 $F_q$ 为素数池中，N−p 的最小筛因子恰为 q 的 p 的个数。令 $V_{<q}$ 是只用 S 中小于 q 的素数形成的密度。定义

$$
\Delta=18\sum_{q\in S}
    \left(F_q-X\frac{V_{<q}}{q-1}\right)-T.
$$

[Deficit](Article169/Deficit.lean) 逐项证明模型和为 $1-V$，实际合并筛和恰为 $M-\Delta$。原带符号总和另有至多 $H_N/10^{100}$ 的差异。这里没有对各项先取绝对值。由 [U06](Article169/U06.lean) 可固定截断深度为 $k=\lceil\lfloor\log_2 N\rfloor/2\rceil$。

[criterion](Article169/Deficit.lean) 给出精确判据

$$
\mathrm{Joint.Pooled}(N,e_r)
\quad\Longleftrightarrow\quad
\Delta\le M-(R-18e_r)H_N,\qquad
R=\frac{66042479488916429880849833}{700000000000000000000000}.
$$

特别地，$\Delta\le(20.88+18e_r)H_N$ 是一个充分条件。这个固定界比右侧的精确判据更强，尚未证明，后续可以直接保留 M。主项和误差允许同时很大，单看 M 不能推出实际筛和为正。

## 2　显式常数从哪里来

1. [U05](Article169/U05.lean) 证明 $X>(\log 2)N/L$，并计入素数池的剔除项。
2. 令 S′ 为 S 与 N 的所有奇素因子之并，$F=\prod_{p\in S'}(1+1/p)$。[Moment](Article169/Moment.lean) 证明按平方自由约数 d 展开的权 $1/d$ 的对数一阶矩恰为 $F\sum_{p\in S'}\log p/(p+1)$。[First](Article169/First.lean) 用倍数计数和 Chebyshev 函数控制前段。[Principal](Article169/Principal.lean) 单独处理大于截点且整除 N 的素数。
3. [Ramp](Article169/Ramp.lean) 在奇整数上用步长 2 望远求和，得到任意有限奇整数集上 $\sum_d (u-\log d)_+/d\le u+u^2/4$。在上一步的约数集取 u 为一阶矩均值上界的两倍，得到 $F\le (100/1149)L+6$。
4. [Normalize](Article169/Normalize.lean) 处理 N 的奇素因子修正与无穷乘积的方向。[Sharp](Article169/Sharp.lean) 检查至 101 的奇素数，再控制乘积尾部，得到 $FV\ge 0.8039 C_N$。结合 $L\ge10^{16}$ 即得所列常数。
5. [U07](Article169/U07.lean) 的最小筛因子分解和 [U04](Article169/U04.lean) 的标记拆分用于还原 T 和实际筛和。[Stops](Article169/Stops.lean) 还允许正负权分别按深度和乘积截断。

## 3　角域与排除对

* [Top](Article169/Top.lean) 证明在清理后的平方自由余数有 11 个素因子时，排序后标记编号之和不超过 2。只可能全为 0、末位为 1 或 2、或末两位为 1。[Six](Article169/Six.lean) 在更大的六种列表集合上核验权重非正。[Top.rank11](Article169/TopRank.lean) 因此证明第 11 组正部恒为零。
* [U20](Article169/U20.lean) 按去掉一个素因子后的集合重排正部和，按素因子换序收费项。[Top.Bands](Article169/TopRank.lean) 还需秩 3 至 10 的八组上界、十九个等差数列收费和的上界。每个余数最多有三个不同的收费素因子，见 [U17](Article169/U17.lean)。这个点态上限不能直接替代收费和的估计。
* [Quadratic](Article169/Quadratic.lean) 对每个严格排除对固定 r，在 $r<q\le N/r$ 上同时筛 q 及 N−rq 的小因子。每个 r 可选一组有限平方权，空集系数为 1。平方展开保留交叉项。令 Q 为这些二次型之和，严格排除对数至多为 $Q+H_N/10^{100}$。还需选择有效权重并估计 Q，或直接证明 [Pricing.Upper](Article169/Pricing.lean)。

## 4　根定理与验收

[finite47](Article169.lean) 对任何允许的二次型方案给出无条件不等式，其中 A′ 表示 [Top.total](Article169/TopRank.lean) 的八组正部和与十九个收费和之和。

$$
D_b(N)>\frac{115.23H_N-\Delta-A'}{18}-Q-\frac{H_N}{10^{98}}.
$$

右端可以为负。[Analytic47](Article169.lean) 列出仍需同时满足的三组解析估计和总预算。只有提供这些输入后，count47 才给出 $D_b(N)>(3439258/10^{12})H_N$，exponent47 才推出整数幂界。新证明没有引入 GRH 或未经证明的外部公理。

[重建方法](README.md) · [模块清单](verification/sources.sha256) · [独立构建一](verification/clean1.txt) · [独立构建二](verification/clean3.txt) · [公理清单](verification/Article169.txt) · [声明和依赖审计](verification/Audit.txt)
