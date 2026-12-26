# 带符号筛、五个剩余秩与 Selberg 权

本文记录 Analytic48。后续推导见 [Analytic49 与实际筛和的误差界](NET.md)。

对照 [Zenodo 24739367](https://zenodo.org/records/24739367) 定理 3.12。作者和版本见 [README](README.md)。以下是本仓库的补充推导。所有小数均表示精确有理数。

**结论仍有条件。** 设 $N\ge E_7(14000)$ 是偶数，$b=349999/500000$，$L=\log N$，$H_N=C_N N/L^2$。实际目标为 $D_b(N)>(3439258/10^{12})H_N$。以下三个数值估计尚缺证明。

|[Analytic48](Article169.lean) 的输入|逐偶数需达到的界|已完成的部分|
|---|---|---|
|[Joint.Pooled](Article169/Joint.lean)|实际带符号筛和至少为 $(R-18e_r)H_N$|主项超过 $188.4019H_N$，局部偏差有双向加权界|
|[Five.total](Article169/Five.lean)|五个秩和累计收费扣除节省后至多为 $(P+A+18e_a)H_N$|秩 8 至 11 的正部消失，19 个费率项合成 3 个累计和|
|[Pricing.Upper](Article169/Pricing.lean)|严格排除对数至多为 $(\mathrm{adjusted}\log(500000/349999)+e_b)H_N$|任意合法层级下的显式 Selberg 上界和合计端点误差|

允许 $e_r,e_a,e_b$ 依赖于 $N$，并须同时满足 $e_r+e_a+e_b+10^{-98}\le 1/25000$。常数 $R,P,A$ 见 [常数定义](Article169/Signed.lean) 和 [审计文件](verification/Audit.txt)。旧的 Analytic47 蕴含 Analytic48，见 [from47](Article169.lean)。新条件允许在各个秩与费率之间调剂误差。

## 1　主项与真实筛和

设 $X$ 是小于 $N$ 且满足 $N-p>1$ 和 $p\nmid N$ 的素数个数。筛集 $S$ 为小于 $N^{100/1149}$ 且不整除 $N$ 的素数，$V(U)=\prod_{q\in U}(1-1/(q-1))$。常数权 18 的主项为 $M=18XV(S)$。

* [V12.pool_lower](Article169/V12.lean) 证明 $X>0.92129N/L$。对 $1,2,3,5,30$ 五种缩放取对数阶乘的线性组合，逐项比较 von Mangoldt 权重，再扣除素数幂及素数池之外的项。
* [Dilate.amplified](Article169/Dilate.lean) 改进了奇整数调和和的估计。对奇素数集的任意子集取平方自由乘积 $d$，再取 $j=1,3,\ldots,159$。各个 $dj^2$ 互异，因为分解中奇数次的素因子恰好给出 $d$。[单射证明](Article169/X03.lean) 不要求 $d,j$ 互素。[倒数平方和](Article169/X07.lean) 至少为 $1.23$。将[截断对数权](Article169/Ramp.lean)的截点增加 320 即可同时覆盖这些奇平方倍数。
* [Dilate.density 与 main_bound](Article169/Dilate.lean) 因而给出 $V(S)\ge11.361C_N/L$ 和 $M>188.4019H_N$。[端点文件](Endpoint.lean) 还对 $N=E_7(14000)$ 单独应用后一个定理，保留幂塔的符号表达式，见[内核输出](verification/Endpoint.txt)。

令 $F_q$ 为素数池中 $N-p$ 的最小筛因子恰为 $q$ 的 $p$ 的个数，$X_{<q}$ 为筛去所有更小素数后的存活个数。设 $\delta_q=F_q-X_{<q}/(q-1)$。令 $T$ 为存活素数上全部非空标记的带符号修正和。[V02.sumAP_eq](Article169/V02.lean) 和 [Moment.split_sum](Article169/Deficit.lean) 给出实际筛和

$$
M-\Delta,\qquad
\Delta=18\sum_{q\in S}\delta_q V(S_{>q})-T .
$$

这里 $\delta_q$ 按实际存活数取中心。[原来的偏差](Article169/Deficit.lean) 用 $XV(S_{<q})$ 取中心，两种写法汇总后相同。由 [X02.suffix_le](Article169/X02.lean) 和 [Credit.suffix_lower](Article169/Credit.lean)，

$$
3.6923\frac{\log q}{L}\le V(S_{>q})\le 75C_N\frac{\log q}{L}.
$$

记 $E_\pm=\sum_{q\in S}\max(\pm\delta_q,0)\log q$。[Credit.deficit_le](Article169/Credit.lean) 证明

$$
\Delta \le B_N=\frac{18}{L}(75C_N E_+-3.6923E_-)-T.
$$

其中 $-T$ 在 [V20](Article169/V20.lean) 先分出恰有一个低档因子的 16 项费用，只在至少两个不同低档因子的余数上保留带符号修正。没有低档因子的修正恒为零。低档指编号小于 16。

**正性还差什么。** 精确条件为 $\Delta\le M-(R-18e_r)H_N$。较强的充分条件为 $B_N\le(94.0555+18e_r)H_N$。主项下界本身无法控制 $E_+,E_-$ 或 $T$。固定常数的充分条件可能损失过多，仍可直接使用精确条件。另有[双重 Buchstab 分解](Article169/V04.lean)和[截停于 $N^{0.43}$ 以内的分布误差条件](Article169/X11.lean)，均未假定 EH 或 GRH。

## 2　角域支出

[X08.budget](Article169/X08.lean) 用边界的 1149 倍向下取整，证明对每个清理后的余数，标记费用之和严格小于 1149。[X01.mem_enum](Article169/X01.lean) 证明任何可行的有序标记都在枚举中。[Pattern.score_eq](Article169/Pattern.lean) 用递推统计子序列出现次数，并证明这一计算与逐行表格完全相等。

|秩|整数预算下检查的列表数|权重乘以 $10^7$ 后的上界|
|---:|---:|---:|
|[8](Article169/Rank8.lean)|2,886|−23,037,739|
|[9](Article169/Rank9.lean)|568|−83,617,927|
|[10](Article169/Rank10.lean)|73|−510,418,868|

整数预算放宽了对数约束。表中列表数可以多于论文的角域模式数。核验文件逐段证明符号，并在每个秩证明各段拼接恰为完整枚举。连同 [Top.rank11](Article169/TopRank.lean)，[Five.vanish](Article169/Five.lean) 得到秩 8 至 11 的约化正部之和恒为零。秩 3、4 可能同时含两个编号 24 的素因子，见 [V16.two_level24_examples](Article169/V16.lean) 对任意大的偶数构造的例子。这里没有采用更强的唯一性假设。

[累计费用](Article169/V19.lean) 只需前 1、5、19 个区间的三项累计计数，系数依次为 5660377、2264151、7924528，公分母为 $10^7$。[实际节省](Article169/V17.lean) 为收费超过正部权重的超额之和。若使用旧版 Joint.Groups 的逐项假设，剩下的 5 个秩和 19 个收费项最多用去 $24(16/25)e_a H_N$。[Balance.count_groups](Article169/Balance.lean) 将角域的预算系数降为 $64/75$，保留原有逐项上界。

## 3　排除对与计数

给定整数 $1\le d\le N^{3/25}$。固定严格排除行 $r$，取所有由小于 $r$ 的不同素数组成且乘积不超过 $d$ 的集合 $s$，包括空集。写 $a_p=(1+\mathbf 1_{p\nmid N})/p$，

$$
G(N,r,d)=\sum_s\prod_{p\in s}\frac{a_p}{1-a_p},\qquad
Q(N,d)=\sum_{r\in\mathrm{rows}(N)}\frac{\lfloor N/r\rfloor-r}{G(N,r,d)}.
$$

[完整周期计数](Article169/V06.lean) 与[区间端点](Article169/V05.lean) 给出[二次型误差界](Article169/X05.lean)。[对角化](Article169/Y05.lean)、[反演](Article169/Y06.lean)、[系数绝对值界](Article169/Y13.lean) 和[约数和估计](Article169/Y09.lean) 合并为 [Selberg.upper](Article169/Selberg.lean)。严格排除对数至多为 $Q(N,d)+2H_N/10^{100}$。尚未证明这个上界足以达到原文的价格。

设 $A_5$ 为 [Five.total](Article169/Five.lean)。[finite48](Article169.lean) 无条件给出

$$
D_b(N)>\frac{188.4019H_N-B_N-A_5}{18}-Q(N,d)-\frac{102H_N}{10^{100}} .
$$

右端可能为负。[sufficient48](Article169.lean) 给出使这个有限界达到目标常数的一条充分条件。更灵活的 [count48 与 exponent48](Article169.lean) 仅要求本页开头的 Analytic48，仍须建立三组估计。全偶数的定理 4.1 另见[未完成部分](OPEN.md)。

[源码清单](verification/sources.sha256) · [独立构建一](verification/clean1.txt) · [独立构建二](verification/clean3.txt) · [公理清单](verification/Article169.txt) · [依赖审计](verification/Audit.txt)
