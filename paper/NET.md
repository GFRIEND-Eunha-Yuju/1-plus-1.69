# 合并筛和的误差界与三个待证估计

本文记录 Analytic49。后续推导见 [高窗扣除与二次筛的限制](CUT.md)。

[原文](https://zenodo.org/records/24739367) §3.12 的目标为，对每个 $N\ge E_7(14000)$ 的偶数，都有
$D_b(N)>(3439258/10^{12})H_N$，其中 $b=349999/500000$，$L=\log N$，$H_N=C_NN/L^2$。以下是本仓库的推导，未把原文结论当作前提。

**目标仍未闭合。** [finite49](Article169.lean#L266) 无条件给出

$$
D_b(N) > \frac{T_N-U_N}{18}-\operatorname{price}(N,\lfloor N^{0.249}\rfloor)-13H_N/10^{100}.
$$

右侧可能为负。$T_N$ 是 [Net.score](Article169/Net.lean)，$U_N$ 是 [angular49](Article169.lean#L257)。[Net.lower](Article169/Net.lean) 直接扣除真实排除对数，得到另一条关于 $D_b(N)$ 的下界。

## 怎样得到正下界

[Analytic49](Article169.lean#L275) 要求对同一个 $N$ 同时找到三个实数，使下表成立。它们可依赖 $N$，且须满足 $e_r+e_a+e_b+2/10^{99}\le 1/25000$。常数见 [Signed](Article169/Signed.lean) 和 [Pricing](Article169/Pricing.lean)。

|待证估计|目标|当前证明涉及的量|
|---|---|---|
|合并筛和|$T_N\ge(R-18e_r)H_N$|真实筛和与 $T_N$ 相差至多 $H_N/10^{106}$|
|角域|$U_N\le(P+A+18e_a)H_N$|五个秩的余项、七个三因子格和一项累计收费|
|严格排除对|$\operatorname{OffDiagonal.count}(N)\le(\operatorname{adjusted}\log(500000/349999)+e_b)H_N$|提高了 Selberg 支撑上限，得到严格更低的主项|

[from48](Article169.lean#L280) 把[前一版条件](MOMENT.md) 转成上述条件。[count49](Article169.lean#L286) 和 [exponent49](Article169.lean#L292) 都需要 Analytic49。后者给出的表示为 $N=p+rq$，其中 $p,q$ 为素数，$r$ 为 1 或素数，$r^{500000}\le q^{349999}$。

## 筛主项和实际筛和

[Z12.pool_lower](Article169/Z12.lean) 给出初始素数池大小 $X>0.9383N/L$。[Dilate.density](Article169/Dilate.lean) 给出局部乘积至少为 $11.361C_N/L$。因而常数权 18 的[主项](Article169/Net.lean) 超过 $191.88047H_N$，前一版为 $188.4019H_N$。若能证明净损失至多为 $(97.53407+18e_r)H_N$，则由 Net.pooled_of_deficit 得 Joint.Pooled。**目前还缺这一步的净损失估计。**

令 $m=\lceil N^{100/1149}\rceil-1$，$z=\lceil N^{1/100}\rceil$，$S$ 为不整除 $N$ 且不超过 $m$ 的素数集。以 $X_q$ 表示用 $S$ 中小于 $q$ 的素数筛过后的数量。令 $\delta_q$ 为在 $q$ 处首次剔除的数量减去 $X_q/(q-1)$。对 $2\le k\le m$ 定义

$$
t_k=\prod_{p\in S,\ p>k}\left(1-\frac{1}{p-1}\right),\qquad
w_k=\frac{\log k}{\log m}\prod_{\substack{k<p\le m,\ p\mid N\\ p\ \mathrm{prime}}}\frac{p-1}{p-2}.
$$

[Late](Article169/Late.lean) 从首次剔除的精确恒等式出发。常数权 1 的最终留存数为 $X_z t_{z-1}-\sum_{q\in S,\ q\ge z}\delta_q t_q$。Late.estimate 将其中各个 $t_k$ 换成 $w_k$，保留每个 $\delta_q$ 的符号。

* [Window.comparison](Article169/Window.lean) 证明对全部素数的区间乘积乘以 $\log m$ 后与 $\log k$ 相差至多 5.78。[Transfer.error](Article169/Transfer.lean) 恢复整除 $N$ 的局部因子，得到 $|t_k-w_k|\le120C_N/L$。
* [Early](Article169/Early.lean) 用二次筛证明 $X_z\le64001H_N$ 和 $\sum_{q\in S,\ q\ge z}|\delta_q|\le2000000H_N$。结合 [奇异因子界](Article169/K03.lean) 与 [显式阈值](Article169/K15.lean)，Late.approximation 得到替换误差至多 $H_N/10^{108}$。
* 将 Late.estimate 乘以 18 并减去精确的 Credit.debit，得到 $T_N$。[Net.split](Article169/Net.lean) 依据 [Z20](Article169/Z20.lean) 把修正拆成单标签、双标签及至少三个低标签的部分。Net.accuracy 对合并后的真实筛和给出 $H_N/10^{106}$ 的误差界。Net.signed_accuracy 对原始带符号行和给出 $2H_N/10^{100}$ 的误差界。

Net.pooled 和 Net.of_pooled 表明两种下界可相互推导，每次只需在 $e_r$ 中增加 $10^{-107}$。因此缩小替换误差本身不会解决 $T_N$ 的大小问题。

## 角域与排除对

[Z16.total_split](Article169/Z16.lean) 分出标签 24 至少出现两次的项。秩 3 留下七格 $[i,24,24]$，$0\le i<7$，各按 $18-\operatorname{debit}(i)$ 计。其余部分只需秩 3 至 7 且标签 24 至多出现一次的余项。[J19](Article169/J19.lean) 用三项累计和计算实际收费。[angular49_eq](Article169.lean#L260) 证明 $U_N$ 与 Five.total 完全相等。

[Barrier.price_floor](Article169/Barrier.lean) 证明，对 $1\le D\le N^{0.12}$，二次筛主项至少为 $4.77H_N$。[Level.no_small_plan](Article169/Level.lean) 进一步说明，在旧支撑族的任意子族内选择合规的二次权，若 $e_b\le1/25000$，主项仍超过排除对目标的两倍。这一限制只涉及该方法的主项。它既没有给真实排除对数建立下界，也没有断定每种误差分配都满足这个单项限制。

[Level.better 和 Level.upper](Article169/Level.lean) 把层级提高到 $\lfloor N^{0.249}\rfloor$，证明主项严格减小，真实排除对数至多为新主项加 $2H_N/10^{100}$。新上界能否达到表中常数仍待证明。

## 核验范围

[源码重建](verification/clean3.txt)及[独立复核](verification/clean1.txt)使用同一份[模块清单](verification/sources.sha256)。[阈值端点测试](verification/Endpoint.txt) 只实例化主项和初段筛上界。[公理输出](verification/Article169.txt) 与[类型及依赖审计](verification/Audit.txt) 一起阅读，保留的参数清楚列在签名中。
