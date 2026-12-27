# R78 联合筛下界、计数估计与尚缺的逐偶数界

**原文的计数定理仍有条件。** 目标为每个满足 `E 7 14000 ≤ N` 的偶数证明
`(3439258 / 10^12) H(N) < D(b170,N)`，其中 `b170 = 349999 / 500000`。

[Close78.printed](Close78.lean#L55-L56) 具有类型
`(∀ N, Even N → threshold ≤ N → Close78.Remaining N) → Statement312`。
[public_point](Close78.lean#L58-L66) 同时给出与公开定义一致的计数下界与表示。
将 `Close78.printed` 直接赋给 `Statement312` 会出现类型错误。下面的无条件子结论都没有引入 GRH。尚未得到无条件的 `1+1.699998`，也没有给出全偶数结论。

## 联合筛下界

记 `S = Budget64.S N`、`E₀ = Charge55.totalErr N`、`H = H N`、`L = log N`。

* 对所有充分大的偶数，[A78N17.eventual](A78N17.lean) 无条件给出 `S > 65.064277384257460907 H`，以及 `Joint.Pooled N 1.626784549201286290`、`rowFee ≤ 1.626784549201286290` 和 `Joint.Pooled N 1.699998`。[R77](../../R77/Joint/README.md) 的下界系数为 `65.064275524186349837`，行误差上限为 `1.626784652538570238`。这里的 Pooled 参数表示行误差额度，不能用来降低目标指数。
* 对从显式阈值起的每个偶数，[floor_bound](A78N17.lean) 给出 `S ≥ 65.064277384257460908 H − 40.504052400000585040524 E₀`。[Effective78.pooled_of_error](Effective78.lean) 证明 `E₀ ≤ 0.03253605593243869 H` 足以推出 `Joint.Pooled N 1.699998`。
* [A78N12.total](A78N12.lean#L602-L609) 无条件证明 `E₀ ≤ residual + 0.014489871 H`。其中 `residual = 1.0000001 grid / L² + last`，包括至多 `4096 L + 1` 个网格单元的加权误差和末端误差。[pooled_of_grid](Effective78.lean) 仍需逐偶数证明 `residual ≤ 0.01804618493243869 H`。充分大偶数上的分布定理没有指定所需的起点。

## 从筛到计数

[Gap78.lower](Gap78.lean) 量化两个标签上的改进。[Net78.lower](Net78.lean) 在取筛上界前合并同一标签的收支，得到主项系数 `0.9853616129494378766`。[Exact78.book](Exact78.lean) 计入负权，不能再把同一笔改进相加。[Balance78.separate](Balance78.lean) 拆出已计费的部分，[Cover78.upper](Cover78.lean) 控制其上界为 `0.033186046309568886 H + 0.084500000000000845 markedErr`。

[Cover78.support](Cover78.lean) 对所有充分大的偶数证明

```text
#(Reduced77.other ∪ Balance78.rows) > 0.07510365193186996 H + A77N09.gain.
```

两集合不交。前者是短区间外的目标项，后者含平方自由、恰有三个或四个素因子的补数，每个素因子的对数尺度至少为 `0.105`，详见 [geometry](Cover78.lean#L39-L45)。因此不能直接用这个并集下界替代目标计数下界。

[Window78.eventual](Window78.lean) 对充分大的偶数证明以下两个下界，记 `C = Window78.credit + A78N19.improvement`。

```text
D > 0.17484273862846230 H + 6.16568954546229764 H/L − Window78.cost + C
D > 0.10867590469588333 H + 6.04386807470544197 H/L − Pair77.cost + C
```

两式中的成本不同。第二式沿用 R77 的成本，主项系数原为 `0.02210961691940945`。在显式阈值处，[Window78.earlier](Window78.lean) 保留非对角计数，将同一成本下的误差系数从 `48.185` 降为 `30.244`。[extends_pair](Close78.lean#L18-L23) 证明旧预算蕴含新预算。

## 尚待证明的逐偶数上界

[Remaining](Close78.lean#L25-L39) 是一组可选条件，每个偶数满足其中一项即可。例如下列任一不等式都足以完成该点的计数。

```text
Window78.shortNet + 29.528529 E₀
  ≤ 0.00185884849041234 H + 0.63745000412080076 H/L
Pair77.cost + OffDiagonal.count + 30.244 E₀
  ≤ 5.36211087412325264 H + 6.04386807470544197 H/L + Window78.credit
Sieve76.marked + 45.556006900000635560069 E₀
  ≤ 20.614943465846571334027 H + Ledger77.refund + A77N10.bonus
```

[obstruction](Close78.lean#L68) 证明任何充分大的偶数若违反原文计数界，必须同时满足六个严格不等式。还需要排除这种情形，并覆盖从原文显式阈值开始的整个范围。

## 复核

采用 Lean 4.36.0，编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。[项目配置](../../lakefile.toml) 指定 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。本轮复用已准备好的上游对象，未独立核对 Mathlib 缓存的 Git HEAD，未从源码重建全部依赖。

本轮有 20 份并行分工模块。DistriLake 0.2.0 在一个节点以并发参数 12 构建前 25 个模块。Nero-Lean 检查了 [筛误差调用](join.json) 和 `Close78.printed` 的条件调用。最终从空输出目录编译 29 个模块，含 [Audit78](Audit78.lean)，逐模块用 leanchecker 重放，并核对 [491 项定理公理输出](declarations.txt)。[Trace78](Trace78.lean) 检查了 12 个入口的类型和可读证明体，详见 [trace.txt](trace.txt)。公理和依赖检查保留各定理原有的显式参数。

[上游清单](upstream.tsv) 核对了 277 个 GitHub 文件，其中 268 个逐字节相同，9 个只差文件末尾的换行。另核对了 [R74](../../R74/SieveBounds/README.md) 的 24 份支持代码。请预先将上游模块、R74、[R75](../../R75/Joint/README.md)、[R76](../../R76/Joint/README.md)、R77（含 Pair77）和项目及 Mathlib 的对象目录加入 `LEAN_PATH`，然后在本目录执行

```bash
sha256sum -c SHA256SUMS
export BUILD="$(pwd)/build-r78"
export JOBS=3
python3 replay.py
bash check-kernel.sh
LEAN_PATH="$BUILD:$LEAN_PATH" lean -j2 --tstack=1048576 Trace78.lean
```

`BUILD` 须为新的空目录。
