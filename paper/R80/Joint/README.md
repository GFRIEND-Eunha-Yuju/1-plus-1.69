# R80　大导子的显式估计与单剩余类归约

**原文无条件的 `1+1.699998` 仍未闭合。** 目标是在每个偶数 `N ≥ E 7 14000` 上证明
`D(b170,N) > (3439258 / 10^12) H(N)`，其中 `b170 = 349999 / 500000`。本轮未引入 GRH、EH 或文章主定理作为公理。

[Close80.printed](Close80.lean#L67-L68) 的完整接口为
`(∀ N, Even N → threshold ≤ N → Close80.Remaining N) → Statement312`。
[public_point](Close80.lean#L70-L78) 给出公开定义下的计数界和 `LiLiu` 表示，仍带同一点的条件。[负向类型测试](type-test.txt) 记录了直接把 `Close80.printed` 赋给 `Statement312` 时的类型错误。全偶数的 `1+1.9996` 也未在此给出。

## 联合筛下界

令 `H = H N`、`S = Budget64.S N`、`E₀ = Charge55.totalErr N` 和 `L = log N`。以下的行误差额度与余因子的幂指数是不同的量。

- [A80N17.floor_bound](A80N17.lean#L799-L807) 对原文阈值以上每个偶数证明 `S ≥ 66.023646478620453540 H − 21.536237400000395362374 E₀`。
- [A80N17.pooled_of_error](A80N17.lean#L879-L888) 把足以得到 `Joint.Pooled N 1.699998` 的条件从 R79 的 `E₀ ≤ 0.045360516894429522 H` 放宽到 `E₀ ≤ 0.105738582206555617 H`。更精细的有符号费用见 [pooled_signed](A80N17.lean#L853-L865)。
- [A80N17.eventual](A80N17.lean#L812-L837) 无条件地在充分大偶数上证明 `S > 66.023646478620453539 H`、`Joint.Pooled N 1.573486266181120033`、同值的行误差上界和 `Joint.Pooled N 1.699998`。充分大所需的起点未被压到指定的塔函数值。

## 从大导子到一个剩余类

1. [Witness80](Witness80.lean#L54-L66) 取出上游 PNTPort 中 Perron 截断、双线性大筛、分块与 Type II 证明给出的见证。设 `c = log 4 + 4`，`C₀ = 8 + 24(6/π)`。内核检查了 Type II 不等式在 `K = 2(24 C₀ √c + 4 C₀ c) ≤ 12000` 处的证明。脚本依赖指定上游证明的构造形式。
2. 令 `l = log x`、`B = 10^30 l^7`、`Q = ⌊√x/B⌋`。对 `x ≥ 2`、`l ≥ 10^30`，[Large80.estimate](Large80.lean#L34) 无条件给出
   `∑_{B < d ≤ Q} ∑*_{χ mod d} |ψ(x,χ)| / φ(d) ≤ 0.00000005 x / l²`。
   星号表示本原特征。这里按点选择 `A = 2 + log_l(10^30)`，使 `l^(A+5) = B`。这个上界只计大导子部分。
3. 取 `0 < k < ⌊4096 L⌋ + 2`，`m = min(N−2, ⌊(k √N / (4096 L))²⌋)`。[Grid80](Grid80.lean) 和 [A80N05](A80N05.lean#L289) 覆盖网格上的取整和截断，给出 `log m ≥ 0.99999 L`。特别地，步骤 2 的模数上限覆盖原筛的模数。
4. [Signs80](Signs80.lean#L88) 在余数 `N` 处按导子合并带符号的特征投影。利用 Möbius 反演和 `∑_{e|d} φ(e) = d`，若每个相关小模数的单类误差和坏素数幂误差之和至多为 `U`，则导子 `d` 的整组投影绝对值至多为 `d U`。[Weight80.mean](Weight80.lean#L31) 给出 `∑_{d≤Q} d/φ(d) ≤ 4Q`。[Residue80.transfer](Residue80.lean) 计入诱导误差和大导子。
5. 因此只需对上述每个 `m` 及满足 `1 ≤ q ≤ min(⌊N^0.4999⌋, 10^30 (log m)^7)`、`gcd(q,N)=1` 的模数验证

   `|ψ(m;q,N) − m/φ(q)| ≤ 5.3 × 10^(-32) m / (log m)^9`。

   [Single80.Test](Single80.lean#L16-L18) 只涉及 `N mod q` 这一类。[结果](Single80.lean#L106-L130) 为 `normal ≤ 0.0689`、`E₀ ≤ 0.10535039 H` 和所需联合筛正性。若正性失败，必有一个具体的网格点和小模数违反该不等式。
6. [Scale80](Scale80.lean) 从已形式化的 Siegel–Walfisz 定理推出 `∀ᶠ N in atTop, Single80.Test N`。要沿此路覆盖指定起点，一项充分条件是在指数 8 的同一组有效常数 `c > 0, K ≥ 0` 下有 `K · 20! · 10^30 / (0.053 c^20) ≤ 0.99999 E₆(14000)`。已有存在性定理没有给出这个数值比较。
7. [Correct80.fixed_gap](Correct80.lean#L256) 是另一项充分条件。若有活跃本原实特征 `χ mod b`，`b ≤ 10^30 (0.99999 L)^7`，`1/2 ≤ β ≤ 1`，可把第 5 步的主项改为 `(m − 1_{b|q} Re χ(N) m^β / β)/φ(q)`，系数改为 `2.18 × 10^(-32)`。当 `b < 10^20` 时另需 `1−β ≥ 10^(-100)`。该版本证明了修正量如何经反演传递。它没有证明例外零点的存在、间隔或修正后的分布估计。

## 计数还缺什么

[Close80.Remaining](Close80.lean#L50-L56) 在每个偶数上取充分条件的析取，保留 [R79](../../R79/Joint/README.md) 的路径。可以针对不同的偶数选择不同路径。新条件有三组。

| 估计 | 逐点尚须证明的界 |
| --- | --- |
| 短窗 | [shortCost ≤ shortLimit](Close80.lean#L18-L25)，可选减小误差系数后的原短窗，或截点 0.228218 的净费用 |
| 合并窗口 | [Select80.count](Select80.lean#L91) 要求 `Window78.cost + Select80.charge ≤ 0.1993769983024887624 H + 6.18971045742329664 H/L + Select80.refunds`，也可选 [Window80.count](Window80.lean) |
| 标记行 | [markedCost ≤ markedLimit](Close80.lean#L29-L34)，其中 `H` 的系数提高到 `24.647476363507023378637`，须保留其余费用与返还项 |

[Select80](Select80.lean#L71-L90) 对两种净费用取较小者，分别使用左侧排除和倾斜价格，避免把同一笔返还用两次。该费用不超过 `min(4.00000000000005 E₀, 3.93113430000001 E₀ + 0.00047498456662 H)`。R79 合并窗口的纯主项额度为 `0.19683563194911399 H`。各项的定义和符号均须和所选路线一起使用。

[Close80.obstruction](Close80.lean#L80) 给出一个重要的逻辑检查。任何充分大的偶数计数反例仍通过单类分布测试和两项联合筛测试，却必须同时超出三个费用预算。仅凭筛正性不能在现有推导中宣布计数闭合。

## 构建与审计

Lean 4.36.0，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。项目配置的 Mathlib 提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。复用了准备好的上游对象，没有重建全部上游或独立核对 Mathlib 缓存的 Git HEAD。见 [上游清单](upstream.tsv)，核对 344 个公开文件的 Git blob，其中 335 个与工作副本逐字节一致，9 个仅差文件末尾换行。另核对 [R74](../../R74/SieveBounds/README.md) 的 24 份支持代码。

20 个并行成员分别提交 `A80N01` 至 `A80N20`。DistriLake 0.2.0 在一个节点按并发参数 20 重建 29 个模块，包含全部成员文件。Nero-Lean 检查 [Single80.pooled 的调用](join.json) 和 `Close80.printed`。核心目录从空输出重建 33 个模块，含 [Audit80](Audit80.lean)。补充模块 `Correct80` 随后在核心对象上单独编译。两部分均以 leanchecker 重放。公开定理的公理核对分为 [604 项](declarations.txt) 和 [13 项](correct.txt)。依赖追踪覆盖 [25 个核心入口](trace.txt) 和 [3 个修正项入口](trace-correct.txt)，检查可读取的证明体和声明类型。参数依赖仍以各定理完整的类型为准。

复核前请将上述上游、项目、R74 至 R79（含 `Level79`）及 Mathlib 对象目录加入 `LEAN_PATH`。从本目录运行，`BUILD` 应指向一个新的空目录。大导子常数提取须能读取上游证明体。

```bash
sha256sum -c SHA256SUMS
export BUILD="$(pwd)/build-r80"
export JOBS=3
python3 replay.py
bash check-kernel.sh
bash check-correct.sh
bash check-types.sh
LEAN_PATH="$BUILD:$LEAN_PATH" lean -j2 --tstack=1048576 Trace80.lean
```
