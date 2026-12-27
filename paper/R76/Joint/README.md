# 逐偶数筛估计与三组剩余费用

**`1+1.699998` 的无条件计数定理仍未闭合。** 这里的无条件结论包括联合筛下界、候选计数和带显式扣项的表示数下界。文章计数结论的入口 [Close76.printed](Close76.lean#L67) 仍有一个函数参数。仅查看公理列表无法判断该参数是否已获证明。

固定 `b170 = 349999 / 500000`。按 [Fits](../../Article169/Basic.lean#L9) 定义，`D b170 N` 数满足下列条件的素数 `p < N`。补数 `N-p` 本身是素数，或者等于两个素数的乘积 `r q`，其中 `r ≤ q` 且 `r ≤ q^0.699998`。目标是在每个满足 `E 7 14000 ≤ N` 的偶数上证明

```text
D b170 N > (3439258 / 10^12) H N.
```

## 联合筛

记 `S = Budget64.S N`，`H = H N`，`E₀ = Charge55.totalErr N`。第一行和第二行从文章阈值起逐偶数成立。后两行适用于所有充分大的偶数，阈值未在这两行中指定。

| 结论 | 证明 |
|---|---|
| `S ≥ 65.058996053481312874 H − 40.504052400000585040524 E₀` | [B76N17.floor_bound](B76N17.lean#L688) |
| `E₀ ≤ 0.032405665750143059 H` 蕴含 `Joint.Pooled N 1.699998` | [Sieve76.pooled_of_error](Sieve76.lean#L19) |
| `S > 65.058996053481312873 H`，`Budget64.rowFee N ≤ 1.627077956466627847` | [Sieve76.eventual](Sieve76.lean#L41) |
| `Joint.Pooled N 1.627077956466627847` 和 `Joint.Pooled N 1.699998` | [Sieve76.eventual](Sieve76.lean#L41) |

[上一轮](../../R75/Joint/README.md) 的主系数为 65.04547779206312064897，误差系数为 55.334241100001585040524。本轮 [B76N17.joint_error](B76N17.lean#L165) 让单因子、双因子与三因子的估计共用模数误差，并细分配对积分的区间。[B76N12.prefix135](B76N12.lean#L361) 只覆盖公式列明的前缀范围。尚未证明从文章阈值起的全范围误差界。[Joint.Pooled](../../Article169/Joint.lean#L91) 的实数参数是行误差额度。它的数值变化不改变 `b170`。

## 三组解析估计

### 首带及其余区间

[Short76.cost](Short76.lean#L17) 保留配对费用，扣去可证的重复计费和剩余贡献。[Fusion76.short](Fusion76.lean#L29) 得到逐偶数下界

```text
#Band59.short > 0.62876351077119910 H + 0.6362587925065194 H / log N
                − (3592432402273 / 119878800000 + 9) E₀ − Short76.cost N.
```

这些短表示可直接计入 `D`。原系数为 0.6284429378743807，本轮还保留了 `0.10597 × Next75A15.singlePairs N` 的额外抵扣。[Middle76.reduce](Middle76.lean#L29) 显式支付了侧指数低于 0.216 的费用和水平不低于 0.55249 的末端费用。[剩余费用](Middle76.lean#L22) 包括仍未估计的配对项和中间区间。

### 正筛权与表示的重叠

[Clip76.check](Clip76.lean) 在整数尺度 30000 上逐项核验低区间的多项式。[Shared76.common](Shared76.lean#L60) 把负分按素因子标签求和。[Fusion76.joined](Fusion76.lean#L59) 把两种下界中符号相反的同一三次矩合并，最后才代入它的下界。[Clip76.combine](Union76.lean#L36) 证明首带与正筛权候选互斥，另两带的重叠每项最多占 0.018 分，因此可保留短表示数的 `80/89`。

对充分大的偶数，[Fusion76.support](Fusion76.lean#L80) 给出超过 `2.6993048996 H` 个素数 `p`，使 `N-p > 1` 无平方因子、至多有三个素因子，最小素因子大于 `N^0.1165`。再并入[另一个互斥的至多四素因子集合](Support76.lean#L17)，总数超过 `3.3252167506 H`。三素因子和四素因子的补数不能直接计入目标计数。[Fusion76.combined](Fusion76.lean#L73) 因而仍扣除非对角项、三素因子正权和两个较早区间内的长补数。

### 秩三、四和非对角项

[B76N06.high](B76N06.lean#L465) 将秩五至七费用的主系数从 23.832821205 降至 13.39427546677，保留抵扣，误差项为 `239.9775084 E₀`。[Sieve76.low_count](Sieve76.lean#L61) 因此得到

```text
18 D > 51.664720586711312873 H − 280.481560800000585040524 E₀ − Sieve76.low N.
```

[B76N10.empty_upper](B76N10.lean#L1523) 另行支付没有低标签的行。[Sieve76.marked_count](Sieve76.lean#L71) 留下有低标签的行与非对角素数对，扣项定义见 [Sieve76.marked](Sieve76.lean#L52)。

## 排除一种直接代入方法

[Barrier76.estimate](Barrier76.lean#L58) 以 `c H` 代替非对角计数上界，保留混合预算中的其他项。[必要条件](Barrier76.lean#L70) 为 `c < 5.164456066585448`。对 [B76N09.bill](B76N09.lean#L249) 这类上界，如果所有行满足 `t r > 0` 且 `k r × t r ≥ 4`，则通过该预算必须有某行满足 `t r > 0.5086148803429315`。[Barrier76.half_excluded](Barrier76.lean#L91) 排除了所有行水平都不超过一半时的这种直接代入。此限制只约束指定上界公式。它没有给出真实非对角计数的下界，也没有排除其他证明路线。

## 主定理的缺口

[Remaining](Close76.lean#L35) 是八个充分条件的析取。对于每个达到阈值的偶数，证明其中任意一项就能调用 [public_point](Close76.lean#L70)。下面列出三种直接可用的条件。

| 所需上界 | 尚未控制的部分 |
|---|---|
| `Short76.cost N + (3592432402273/119878800000 + 9) E₀ ≤ 0.62876007151319910 H + 0.6362587925065194 H / log N` | 首带配对与有序素商费用 |
| `Short76.combined N + 69.49 E₀ ≤ 5.1311632573470163 H + 3.32 H / log N` | 三个不相交或已去重的来源合计费用 |
| `Sieve76.low N + 280.481560800000585040524 E₀ ≤ 51.664658680067312873 H` | 秩三、四与非对角项扣去抵扣后的净费用 |

[Close76.obstruction](Close76.lean#L80) 无条件地说明，充分大偶数上的计数失败将迫使八条严格下界同时成立。尚未排除这种情况。本目录没有交付文章无条件主定理，也没有证明全偶数版本。

## 复核

采用 Lean 4.36.0，编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。[项目配置](../../lakefile.toml) 指定 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。本轮使用已准备好的上游对象，未独立核对缓存的 Git HEAD，也未从源码重建整套 Mathlib。

本轮两个批次各有 20 份并行模块。DistriLake 0.2.0 在一个节点以并发参数 12重建前 50 个模块。Nero-Lean 按 [join.json](join.json) 检查了有限误差条件的调用。最终用 [replay.py](replay.py) 从空目录编译 55 个模块，含 [Audit76](Audit76.lean)，并用 [leanchecker](check-kernel.sh) 逐模块重放。共核验 [626 项公开定理](declarations.txt) 的公理输出。实际定理的参数仍须查看声明。

已比对 GitHub 上的 186 个上游文件。177 个逐字节相同，9 个只差末尾的换行符。另核对了 R74 的 24 份支持代码。

将 [上游清单](upstream.tsv)、[R74 的支持模块](../../R74/SieveBounds/README.md)、[R75](../../R75/Joint/README.md) 以及项目和 Mathlib 的对象目录放在 `LEAN_PATH`。在本目录执行以下命令，`BUILD` 应指向新的绝对路径。

```bash
sha256sum -c SHA256SUMS
export JOBS=3
python3 replay.py
bash check-kernel.sh
LEAN_PATH="$BUILD:$LEAN_PATH" lean -j2 --tstack=1048576 Trace76.lean
```

[Trace76](Trace76.lean) 从十个入口遍历类型和可读的证明体，逐根去重，结果见 [trace.txt](trace.txt)。它检查指定的可疑依赖名称和无法解析的常量。该检查不能消除定理的显式参数。

