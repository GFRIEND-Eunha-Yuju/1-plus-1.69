# 统一截断的正下界和实际筛和的剩余估计

本文使用 0.499 的分布幂次。[0.4999 证明与连续模型](WIDER.md) 使用另一组半径。这两种半径的净余量要求均已被[严格反驳](BARRIER.md)。

**原文 §3.12 仍未闭合。** [计数结论](Article169.lean#L431) 和 [整数指数结论](Article169.lean#L436) 依赖 [Analytic51](Article169.lean#L391)。下述主项下界不要求 GRH。所有有限估计中，若未另作说明，$N$ 是达到 $E_7(14000)$ 的偶数。$D$ 表示 $D_{0.699998}(N)$，计数对象是素数 $p$。项目的计数定义见 [Basic](Article169/Basic.lean)。

## 从逐行筛和到非负差值

在已清理的候选中，只保留余数 $N-p$ 没有小于 $N^{100/1149}$ 的素因子、且不在高窗的点。按低于 $N^{0.2945}$ 的不同素因子个数分类。至少两个这样的素因子时，该点已经进入原角域扣除。把它从主和与扣除中同时删去，负权部分留下非负收益 [gain](Article169/Savings.lean)。

余下的主和 $M$ 由[空标签和 16 个单标签](Article169/F03.lean)构成。[三类角域损失](Article169/Savings.lean) $C$ 对应两个三因子情形和一个四因子情形。令 $h$ 是落在上述受限集合内且符合因子界的点数。[CoreFits.interval](Article169/CoreFits.lean#L64) 给出

$$
3.1698113\,h \le M-C \le 18D .
$$

[严格正性的充要条件](Article169/CoreFits.lean#L73) 是存在一个已经满足清理、粗糙度和因子条件的表示。不能把这个存在命题当作现成的筛法估计。[原始有符号和的恒等式与下界](Article169/Assembly51.lean) 保留了负权收益。[后续证明](Route52/J14a.lean) 将原始和下界从 $-43756H_N$ 提高到 $-3347.13H_N$，没有推出预算内的 Joint.Pooled。

[analytic51_iff](Article169.lean#L396) 消去了两个有符号的实误差参数，剩下 $M-C\ge\text{target51}\,H_N$。[target51](Article169.lean#L386) 严格为正。[from50](Article169.lean#L414) 检验了上一版条件可以推出这一要求。在该要求下 [count51_sharp](Article169.lean#L424) 给出的下界系数是 $3439258746544/10^{18}$，严格大于原文的 $3439258/10^{12}$。这里没有验证该要求对每个 $N$ 成立。

## 正性证明的适用范围

令 $x=N-2$，$d_0=\lfloor N^{0.205}\rfloor$，$G(d)$ 是 [G19.support](Article169/G19.lean) 的 Selberg 分母，$U(d)=x/G(d)$。按[乘积模数的对数分层](Article169/I11.lean)，早段截断的素因子数均值损失至多 $0.19401$。因此早段贡献至少为 $14.50782\,U(d_0)$。晚段的[扣分总系数](Article169/G10.lean) 小于 $13.93085$。在两段都用 $d_0$ 时得到

$$
\text{common}>0.57697\, U(d_0)>0 .
$$

[Reserve51.common_lower](Article169/Reserve51.lean#L45) 无条件成立。对晚段因子 $q$ 直接沿用 $d_0$ 时，$q d_0^2$ 的幂次上限达 $0.7045$，超过此处用的分布范围。为了把模数限制到 $Q=\lfloor N^{0.499}\rfloor$，取 $d_q=\lfloor\sqrt{\lfloor Q/q\rfloor}\rfloor$。令 $b_q$ 是相应的晚段扣分，$q$ 遍历与 $N$ 互素的晚段素数。[变截断修正](Article169/Reserve51.lean#L54) 满足

$$
\Delta=\sum_q \frac{b_q}{q-1}\big(U(d_q)-U(d_0)\big),
\qquad \text{mainTerm}=\text{common}-\Delta .
$$

因此还需控制 $\Delta$。实际下界另含 [rebate](Article169/Diagonal51.lean)，即回补权减去高窗的加权扣分。三类[角域上界](Article169/Assembly51.lean#L27) 分别来自 [I13](Article169/I13.lean)、[G18](Article169/G18.lean) 和 [I14](Article169/I14.lean)。它们给出可写成有限求和的 switched，尚需估计这些和的总量。

## 素数分布和剩余预算

[有限比较](Article169/Diagonal51.lean) 保留有符号的算术级数误差。对于所有充分大的偶数，[External51.asymptotic](External51.lean) 无条件证明

$$
|\text{mainTerm}-\text{actual}|\le 2H_N/10^{140}.
$$

这里 actual 是带 $\log p$ 的两段二次筛和。证明使用 [sx349 仓库的无条件最大型 Bombieri–Vinogradov 定理](https://github.com/sx349/goldbach-small-cofactor-asymptotic-lean/blob/f815085bd882047751d83ab8defa752b9bc86f86/Vendor/GoldbachLean/LeanLab/PNTPort/BVMax/Uncond.lean#L24)，具体作者与代码来源见该仓库记录。接入时仅导入该定理及其源码依赖。未使用该项目的 GRH 主定理。[Distribution51.eventual](Article169/Distribution51.lean#L53) 将最大型定理转成 $q\le Q$、$y_q=N-2$ 的误差总和上界 $N/(1+\log N)^{135}$。证明需要吸收一个未显式给出的常数，无法由此断言起点小于指定幂塔。

设 $L=\log N$，[Assembly51](Article169/Assembly51.lean) 定义

$$
\begin{aligned}
\mathrm{net}&=\text{mainTerm}+\text{rebate}-L\cdot\text{switched},\\
T&=2H_N/10^{140}+LH_N(2/10^{100}+37/10^{150}).
\end{aligned}
$$

[External51.net_bound](External51.lean) 无条件给出充分大时 $\mathrm{net}-T\le 18LD$。当时提出的充分条件为

$$
L\cdot \text{target51}\,H_N + T\le \mathrm{net}.
$$

这就是 External51.Margin。[J17a.not_margin](Route52/J17a.lean) 已经反驳此条件。保留带符号分布误差的 [signed51](Article169.lean#L460) 也无法通过同一扣费得到主结论，其前提已被 J17a.not_signed_margin 排除。[explicit51](Article169.lean#L468) 的两个输入在显式起点已不相容，见 J17a.threshold_incompatible。上述结果均未闭合全偶数 $1+1.9996$。

## 核验与复现

Lean 4.36.0，编译器提交 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9，Mathlib 提交 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。两次独立构建均从空的项目输出目录分阶段完成，每个模块只计一次。[源码清单](verification/sources.sha256) 有 336 个模块，并发输出的 [clean1](verification/clean1.txt) 中有模块名与耗时连写，保留了原始行。核验程序按已锁定的完整模块名、耗时及 PASS 数逐项核对。两份构建的[对象哈希](verification/objects51.sha256) 逐项相同。[审计](verification/Audit.txt) 遍历 52,734 个常量。源码词法检查包含注释，唯一命中是 I15 第 3 行数学术语 “partial summation”。[定理参数](verification/External51.txt) 与公理输出须一并查看。

DistriLake 0.2.0 扫描 336 个模块和 652 条导入边，在单节点重放 Audit、Endpoint。双机构建由独立脚本完成。[Nero-Lean 的 7 项调用](verification/Nero51.json) 在调用 Lean 时设置最大递归深度 16384，使用原审计器复核。

默认构建见 [README](README.md)。可选模块另有 [114 个外部源文件的固定哈希](verification/sx51.sha256)、[独立构建记录](verification/BV51.txt) 和[定理类型及公理输出](verification/External51.txt)。从本目录运行以下命令。将外部仓库和新建的重编译目录放在项目以外，避免污染默认源码清单。

~~~sh
lake build Article169
git clone https://github.com/sx349/goldbach-small-cofactor-asymptotic-lean.git ../../sx349-51
git -C ../../sx349-51 checkout --detach f815085bd882047751d83ab8defa752b9bc86f86
lake env python3 tools/external51.py ../../sx349-51 ../../replay-bv51 --jobs 4
~~~

脚本逐文件比对外部源码，在新目录中按依赖顺序重编译，再检查可选模块的输出。第二台主机已用该脚本从同一份锁定源码独立重编译，核对输出一致。该接入无需把 114 个外部源文件复制进本仓库。
