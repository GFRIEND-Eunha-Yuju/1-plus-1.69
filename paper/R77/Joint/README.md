# R77 联合筛下界与剩余的三至五因子项

**结论仍有条件。** 本目录改进了对充分大偶数成立的无条件筛估计。文章的逐偶数计数下界仍缺一个证明。目标在 `b170 = 349999 / 500000` 时要求每个满足 `E 7 14000 ≤ N` 的偶数都有

```text
(3439258 / 10^12) · H(N) < D(b170,N).
```

[Close77.printed](Close77.lean#L34-L35) 的类型是
`(∀ N, Even N → threshold ≤ N → Close77.Remaining N) → Statement312`。
其中 `threshold` 对应上面的显式阈值。[public_point](Close77.lean#L37-L45) 用仓库的公开定义给出计数和表示。直接把 `Close77.printed` 赋给 `Statement312` 会得到类型错误。这里没有引进 GRH，也没有证明无条件的 `1+1.699998` 或全偶数结论。

## 逐偶数筛下界

写 `H = H(N)`、`E₀ = Charge55.totalErr N`、`S = Budget64.S N`。以下是两种不同范围的结果。

* 对每个达到显式阈值的偶数，[A77N17.floor_bound](A77N17.lean) 证明
  `S ≥ 65.064275524186349838 H − 40.504052400000585040524 E₀`。
  [Sieve77.pooled_of_error](Sieve77.lean#L20-L27) 由 `E₀ ≤ 0.03253601000935197 H` 推出 `Joint.Pooled N 1.699998`。[A77N12.endpoint](A77N12.lean) 已给出前段的显式估计。[pooled_tail](Sieve77.lean#L29-L33) 对尾段还要求 `A77N12.rest N 0.037228 ≤ 0.000130525129351969 H`。
* 对所有充分大的偶数，[Sieve77.eventual](Sieve77.lean#L41-L55) 无条件证明 `S > 65.064275524186349837 H`，并给出 `Joint.Pooled N 1.626784652538570238` 和 `Joint.Pooled N 1.699998`。[R76](../../R76/Joint/README.md) 相应的下界系数为 `65.058996053481312873`，行误差上限为 `1.627077956466627847`。`Pooled` 的第二参数是行误差额度，不能用来替换余因子的指数。

[A77N06.high](A77N06.lean) 把五至七因子项计入抵扣后的上界压到
`12.894847965775938446173 H + 20.589825 E₀`。
[Ledger77.account](Ledger77.lean) 核算短区间抵扣。[Sieve77.marked](Sieve77.lean#L82-L92) 随后证明

```text
18 D > 19.538732314960411390827 H − 61.093877400000585040524 E₀
       − Sieve76.marked + Ledger77.refund + A77N10.bonus.
```

## 同一个补数只扣一次

[Unified77](Unified77.lean) 先将第 1、2 个标签的贡献 `0.175 x + 0.16 y` 与 Richert 权相加，然后取正部。含第 0 个标签的项已由交错组合和抵扣控制。[Support77.high 和 cube_upper](Support77.lean#L65) 用三元组上界控制至少六个素因子的正权贡献。

[仍需估计的集合](Support77.lean#L16-L18) 记作 `left`。其中每个素数 `p` 都满足 `N−p` 无平方因子、恰有三至五个素因子、每个素因子的对数尺度至少为 `0.105`，且因子个数至多为 `3+x+y`。见 [geometry](Support77.lean#L37)。[Reduced77.disjoint](Reduced77.lean#L21) 证明它和目标表示互斥。

[Reduced77.support](Reduced77.lean#L67-L74) 无条件证明，对充分大的偶数，

```text
#(other ∪ left) > 0.04850424645942489 H + A77N09.gain N.
```

这里 `other` 只保留短区间之外的目标表示。并集的下界不能直接用于 `D`。[A77N09.off_diagonal](A77N09.lean) 给出的 `5.25343840868536930937468 H` 非对角上界含非负抵扣，且仅适用于充分大偶数。`finite_count` 在显式阈值上的主系数仍为 `10.506876817370775`。

## 怎样检验剩余估计

[Strip77](Strip77.lean) 处理到对数尺度 `0.22808`。[Close77.Remaining](Close77.lean#L15-L23) 给出四个充分条件，每个达到阈值的偶数只需满足其中一个。例如，若逐偶数证明

```text
Strip77.rest N + 35.529 E₀ ≤ 0.00163124594554088 H + 0.63727510571630905 H / log N,
```

则 [Strip77.short](Strip77.lean#L28-L32) 直接给出文章计数下界。这条余项估计仍未证明。

在充分大偶数范围，[Strip77.eventual](Strip77.lean#L44) 给出

```text
D > 0.06339794997937523 H + 5.963748024437799 H / log N
    − Strip77.cost N + A77N09.gain N,
Strip77.cost N = Strip77.rest N + (500/89) Support77.charge N.
```

[Close77.obstruction](Close77.lean#L47-L63) 证明在此范围内若目标计数下界失败，四个严格不等式必须同时成立。尚需排除这一情形，且显式阈值范围须另行核验。

## 复核

采用 Lean 4.36.0，编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。[项目配置](../../lakefile.toml) 指定 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。本轮复用已准备好的上游对象，未独立核对 Mathlib 缓存的 Git HEAD，未从源码重建全部依赖。

本轮有 20 份并行分工模块。DistriLake 0.2.0 在一个节点以并发参数 12 构建前 26 个模块。Nero-Lean 检查了 [筛误差调用](join.json) 和 `Close77.printed` 的条件调用。最终从空输出目录编译 33 个模块，含 [Audit77](Audit77.lean)，逐模块用 leanchecker 重放，并核对 [503 项定理公理输出](declarations.txt)。[Trace77](Trace77.lean) 检查了 11 个入口的类型和可读证明体，详见 [trace.txt](trace.txt)。公理和依赖检查保留各定理原有的显式参数。

[上游清单](upstream.tsv) 核对了 242 个 GitHub 文件，其中 233 个逐字节相同，9 个只差文件末尾的换行。另核对了 [R74](../../R74/SieveBounds/README.md) 的 24 份支持代码。请预先将上游模块、R74、[R75](../../R75/Joint/README.md)、[R76](../../R76/Joint/README.md) 和项目及 Mathlib 的对象目录加入 `LEAN_PATH`，然后在本目录执行

```bash
sha256sum -c SHA256SUMS
export BUILD="$(pwd)/build-r77"
export JOBS=3
python3 replay.py
bash check-kernel.sh
LEAN_PATH="$BUILD:$LEAN_PATH" lean -j2 --tstack=1048576 Trace77.lean
```

`BUILD` 须为新的空目录。
