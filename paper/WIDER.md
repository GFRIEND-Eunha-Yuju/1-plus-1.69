# 把模数范围推到 $N^{0.4999}$

**充分大时的分布估计成立。下述两个净余量条件均已被[反驳](BARRIER.md)。** 这份补充将 [上一版](THIN.md) 的分布幂次从 0.499 改为 0.4999，并将早段支撑半径改为 $d_0=\lfloor N^{(0.4999-100/1149)/2}\rfloor$。晚段用 $Q=\lfloor N^{0.4999}\rfloor$ 和 $d_q=\lfloor\sqrt{\lfloor Q/q\rfloor}\rfloor$。所有对数均为自然对数。

## 在 Lean 中已经证明的内容

[Wider51](Wider51.lean) 单独导入固定版本的无条件最大型 Bombieri–Vinogradov 定理。[all_coefficients](Wider51.lean#L200) 对充分大的 $N$ 及所有满足 $|c(q)|\le54\,\tau(q)^3$ 的系数给出对数加权素数和与预期主项的比较。[score_error](Wider51.lean#L273) 将它用于两种截断的二次筛。对上述选定的半径，[comparison](Wider51.lean#L317) 无条件给出

$$
|\text{actual}-\text{mainTerm}|\le(10^{-140}+10^{-150})H_N
$$

对所有充分大的偶数成立。由此得到 [net_bound](Wider51.lean#L341)

$$
\text{net}-T\le18\,(\log N)D_{0.699998}(N).
$$

这里 $\text{net}=\text{mainTerm}+\text{rebate}-(\log N)\,\text{switched}$，$T$ 是 [Assembly51](Article169/Assembly51.lean) 的误差总额。[Lean 签名与公理](verification/Wider51.txt) 中保留了当时提出的两项条件。

|希望得到的结论|已反驳的充分条件|
|---|---|
|[exponent_of_surplus](Wider51.lean#L373) 的整数指数结论|对所有充分大的偶数证明 $\text{net}>T$|
|[count_of_margin](Wider51.lean#L353) 的定量下界|对所有充分大的偶数证明 $\text{net}\ge T+(\log N)\,\text{target51}\,H_N$|

[Barrier52.not_surplus 与 not_margin](Route52/Barrier52.lean) 证明两者均不成立，所列条件蕴含式无法给出表示或计数。上述分布估计也没有给出原文的显式起点。复核方式见 [THIN 的复现说明](THIN.md#核验与复现)，同一个外部重编译脚本会依次检查两个应用文件。

## 参数选择的连续模型

以下是单独的数值诊断。它没有被用作 Lean 前提，也没有给出实际筛和的上下界。尤其是模型不含高窗、角域或回补。

定义 $\rho(t)=1$ 对 $0\le t\le1$，在 $1<t\le2.5$ 令 $\rho'(t)=-\rho(t-1)/t$，并记 $F(x)=\int_0^x\rho(u)\,du$。设 $z=100/1149$，$\theta$ 是分布幂次，$r$ 是早段半径幂次，$s=r/z$。在 [16 个区间](Article169/Ledger.lean) 上取 $b(t)$ 为 [debit](Article169/V20.lean) 与 9 的较大者。用 $F$ 模拟截断分母随半径的变化。归一化后的模型量取为

$$
\begin{aligned}
\delta&=\int_0^1\frac{F(s)-F(s-u)}{uF(s)}\,du,\\
C&=18(1-\delta)-\int_z^{0.2945}\frac{b(t)}t\,dt,\\
V&=\int_z^{0.2945}\frac{b(t)}t\left(\frac{F(s)}{F((\theta-t)/(2z))}-1\right)dt.
\end{aligned}
$$

[整数区间程序](tools/model51.py) 只检验上述模型的 $C-V$。在 paper 目录运行 `python3 tools/model51.py` 和 `python3 tools/model51.py --fine`。先对延迟方程逐格向外取整。$\rho$ 在该范围内为正且单调下降，可由首次零点之前 $\rho(t)\ge 1-\log t$ 排除零点。差商是递减函数在 $[s-u,s]$ 上的平均值，随 $u$ 递增。晚段积分分别夹住正的 $1/t$ 与分母比，避免对符号不定的差直接取端点。最后对结果向外取六位小数。两组网格检查分别为 $200000,25000$ 和 $310003,51001$，整数缩放分别为 $10^{15}$ 和 $10^{17}$。

|$\theta$|$r$|[第一组](verification/model51.txt)|[第二组](verification/model-fine51.txt)|
|---|---|---|---|
|0.499|0.205|[−0.059000, −0.058717]|[−0.058955, −0.058764]|
|0.499|$(0.499-z)/2$|[−0.022930, −0.022647]|[−0.022880, −0.022690]|
|0.4999|$(0.4999-z)/2$|[0.013260, 0.013574]|[0.013320, 0.013510]|

这解释了为何需要检查更大的分布范围。第三行只反映所列主项模型。扣除 switched 后，实际净余量在充分大的二的幂上严格低于门槛。
