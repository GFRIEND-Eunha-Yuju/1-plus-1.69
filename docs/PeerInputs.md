# 期刊定理与七项外部输入

见 [JournalR44 的显式参数](../lean/JournalR44.lean#L160)。下表是对引文的人工核对。项目中没有引入替代这些参数的公理。行号对应本次保存的 Lean 源码。

## 逐条对照

|参数|纸面依据|专门化与代码位置|
|---|---|---|
|p|Topacogullari, Acta Arithmetica 181 (2017), §2.2–2.4, Theorem 2.3, pp.149–151。[原文](https://www.impan.pl/shop/en/publication/transaction/download/product/111262#page=9) [DOI](https://doi.org/10.4064/aa8643-5-2017)|JournalR44.T23 true，第 120 行。权零，平凡特征，Γ₀(q)，∞ 与 0，伸缩矩阵为 1 和 Fricke。h,n>0 和两个符号，每个层级先选谱基，再遍历正半轴上的光滑紧支撑测试。|
|d|Pascadi, Forum of Mathematics, Pi, Lemma 3.9, §3.1 和 §3.2。[期刊原文](https://doi.org/10.1017/fmp.2026.10025)|JournalR44.DI 第 127 行，前两式。取 ∞，μ=1/q，K,N≥1/2，N<n≤2N，系数限制到这个区间后全平方范数正好是区间范数。上界为 Cε(K²+N^(1+ε)/q)∑\|aₙ\|²，常数只依赖 ε。包括例外谱。SieveR44.Large 第 137 行与 Lemma16.estimate_fin。|
|r|Topacogullari, Lemma 2.7 第一式。[原文第 153 页](https://www.impan.pl/shop/en/publication/transaction/download/product/111262#page=11)|JournalR44.First 第 130 行，PointR44.L27 第 132 行。取正号，T,n≥1，q₀=1，∞ 可用 1/q 表示，(q,q/q)=1。左边是 n 乘 Whittaker 系数模方按 cosh 加权的谱和。|
|u|同一引理第三式。[原文第 153 页](https://www.impan.pl/shop/en/publication/transaction/download/product/111262#page=11)|PapersR44.PointH 第 143 行。偶权从 2 到 T，(k−1)! n \|ψ\|²。与 r 共享右侧形式 Cε[T²+(qnT)^ε √gcd(q,n) √n/q]，允许不同常数。|
|m|Blomer–Harcos–Michel, Annales scientifiques de l’École Normale Supérieure 40 (2007), §2.1.3 及式 (2.15)。[原文第 706 页](https://www.numdam.org/item/ASENS_2007_4_40_5_697_0.pdf#page=10) [DOI](https://doi.org/10.1016/j.ansens.2007.05.003)|JournalR44.BHM 第 132 行。取平凡特征和正整数 n。全纯项使用原 Fourier 系数除以 n^(k/2)，其左侧等于项目 hc 的 4π 倍。Maass 项为 mc/4，其上界多 n^(2θ) 且 θ=7/64，见式 (2.4)–(2.5)。两常数可取最大值。|
|k|[Kim–Sarnak, Appendix 2, JAMS](https://doi.org/10.1090/S0894-0347-02-00410-1)，亦见 [Pascadi 定理 3.3](https://doi.org/10.1017/fmp.2026.10025) 和 [BHM 式 (2.5)](https://www.numdam.org/item/ASENS_2007_4_40_5_697_0.pdf#page=7)。|PapersR44.Gap 第 151 行。所有层级的非零权零尖点特征函数，λ=1/4+t²，普通谱 t≥0，例外谱 it>0。虚部绝对值≤7/64 等价于 λ≥975/4096。Lemma04、PapersR44.nonzero 和 LinksR44.gap 处理正性与非零性。|
|l|Lindenstrauss–Venkatesh, Geometric and Functional Analysis 17 (2007), Theorem 1 及 §6.3。[原文](https://math.huji.ac.il/~elon/Publications/cusp.pdf#page=2) [期刊 DOI](https://doi.org/10.1007/s00039-006-0589-0) [同行评审记录](https://cris.huji.ac.il/en/publications/existence-and-weyls-law-for-spherical-cusp-forms/)|SpectrumR44.Weyl 第 172 行。按重数计算 aλ≤x 的尖点特征值，N(x)∼cx。a,c>0，可依赖层级。SpectrumR44.resolve、CountR44.scale、CountR44.change、SpaceR44.law、OrderedR44.bases 负责改变量、重新编号、排序与组装。|
|g|额外假设|R7.GRH 对每个正模数的每个 Dirichlet 特征，在开临界带内 L 函数的零点实部均为 1/2。没有采用 EH、素数对猜想或预印本结论。|

## 纸面对象的解释和 Lean 接合

1. 取各论文中使用的完整正交归一尖点谱基，见 Topacogullari §2.3 和 [BHM §2.1.1](https://www.numdam.org/item/ASENS_2007_4_40_5_697_0.pdf#page=6)。存在量词只取这样的选择，未把任意正交族都当成完备基。面积为双曲面积在基本域上的限制。全纯 Petersson 积分含 y^k。Maass 取权零。主域有限面积，光滑有界尖点测试均在尖点 L² 内。Fourier 常数项消失在每个整矩阵坐标下等价于沿宽度取平均为零，该宽度整除 q。SpectrumR44.contains/equal 在 Lean 中证明给定谱空间等于这些测试的闭线性张成，故不额外假设项目要求的 Parseval 等式。
2. Weyl 专门化取分裂伴随群 PGL₂，K=PO(2)，空间是维数 2 的上半平面。Γ 取 Γ₀(q) 的投影，保留完整谱而不另取反射不变子空间。它含模 4q 的射影主同余核。代表矩阵模 4q 为可逆标量时行列式模 4 是 1，因而整数可逆代表行列式为 +1，且左下项被 q 整除。Killing 度量与双曲度量相差正常数，故允许 a>0，维数给出 x 的一次幂。每个特征空间的维数等于完整特征基中该值的重数。此处用的是论文定理 1 的一般同余子群情形。
3. TraceR44.geometry 第 126 行已证混合尖点模数为 c√q、(c,q)=1，Kloosterman 第二参数含 q 模 c 的逆元。相同尖点时模数为 q 的正倍数。若 q=1，Fricke 本身在模群内，按同一尖点解释。测试函数在零邻域为零。RawR44 的离散项和连续项共轭第一个系数，均含 √(hn)/cosh(πt)。连续项对所有奇异尖点求和，并在整条实轴积分，因子 1/(4π)。全纯部分只留正号。R10.Kuz.transform 的 J 核在零点采用可去奇点的导数值。原文谱和按惯常光滑紧支撑情形解释，项目的 Concrete23 另要求 HasSum 和 Integrable，均在下游导出。
4. 离散与连续系数取水平 Fourier 积分除以 W₀,it(4πny) 的极限。TraceR44.at_height 第 159 行和 Lemma14 处理离散谱，Lemma15 与 Lemma19 处理连续谱，连续谱的系数识别只需对几乎处处 t 成立。没有从单个高度除以可能为零的径向因子。Eisenstein 归一化取 [Pascadi §3.1](https://doi.org/10.1017/fmp.2026.10025) 的右半平面级数及其延拓。R42.GermR42.axis 识别正则值。K-Bessel 归一化的正频系数为 2√n 倍 Whittaker 系数，前者模方是后者的 4n 倍。全纯 ψ 为原系数除以 (4πn)^(k/2)。全纯换基用 Lemma08 和 Lemma11，无需跨论文强行指定相同的基。
5. LinksR44.selected 第 128 行把混合迹输入送入 R42。FinalR44 第 141、148 行的定理在第 145、157 行分别调用 Cut59.mixed23_b170 和 Cut59.exact_mixed23。JournalR44.data 取 v 为定理 2.3 在 ∞、∞ 的专门化。没有把同尖点结果作为混合尖点的替代。
