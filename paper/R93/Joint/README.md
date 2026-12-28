# R93　合并行下界与窄区间计数

**原文的无条件 $1+1.699998$ 仍未闭合。** 本目录的无条件结论对每个满足 $N\ge E_7(14000)$ 的偶数成立。指数、价格和计数系数各有不同含义。下表只列已经证明的指数。

|结论|$b$|$D_b(N)/H(N)$ 严格下界|Lean 入口|
|---|---|---|---|
|保留原文计数系数|0.908628773378806812|$3439258/10^{12}$|[Count93.explicit_count](Count93.lean#L47)|
|仅要求正的计数系数|0.908628382752793544|$1.17\times 10^{-18}$|[Count93.count_pos](Count93.lean#L39)|

$H(N)=C_N N/(\log N)^2$。$D_b(N)$ 计数满足条件的素数 $p<N$。允许 $N-p$ 为素数，或 $N-p=rq$ 且 $r,q$ 均为素数、$r\le q$、$r\le q^b$。[Count93](Count93.lean#L62) 对两行都给出了 `GoldbachBelowTwo.LiLiu` 的存在性结论。[第一行的整数版本](Count93.lean#L55) 把最后一个比较写成 $r^{250000000000000000}\le q^{227157193344701703}$。所有有限小数都按精确有理值进入 Lean 证明。

[上一轮 R92](../../R92/Joint/README.md) 对应的两个指数参数为 0.9086363698108957 和 0.90863597918161658。第二行的计数系数随之下降。推导中没有把 GRH、论文陈述或其他未证的解析估计作为这两个结论的输入。

## 逐偶数合并筛

[Overlap93.fixed_rows](overlap/Overlap93.lean#L161) 给出

```lean
Joint.Pooled N 1.528047194487815277 ∧
Budget64.rowFee N < 1.528047194487815277 ∧
66.841549769099939179 * H N < Budget64.S N
```

`Joint.Pooled N er` 要求存在截断指标 $k$，使合并后的 Bonferroni 下界至少为 $(R-18\,er)H(N)$。这个 $er$ 是行误差参数。[Rows93.signed](Rows93.lean#L19) 保留了 $H/\log N$、`plus00` 及非负的 `A93N09.gain` 项。[Rows93.rows](Rows93.lean#L49) 把它们转为随 $N$ 变化的更低费用。这里控制的是合并行和，未逐一证明原文各行的独立预算。

[Interior93](Interior93.lean#L82) 在内部子区间上估计二次权重，[Quartic93](Quartic93.lean) 由此得到四阶项上界 $0.001790463146385 H$。[Best93.signed](Best93.lean#L111) 将这些估计与同一偶数上的交叉项合并，得到

$$D_{12}(N)>0.76655270598552022697 H(N)+\mathrm{credit}(N),\qquad \mathrm{credit}(N)\ge0.$$

这里 $D_{12}$ 对应 `Article169.D12`，允许尚未满足大小比例限制的双素因子余项。从这个结论到目标 $D_{0.699998}$ 仍须控制被剔除的表示数。

## 精确目标还需要什么

以下各项都是充分条件。可以对不同 $N$ 使用不同条件。[Overlap93.merged](overlap/Overlap93.lean#L172) 保留了这种选择，也保留了要求对每个 $N$ 给出证明的前提。

1. **秩和。** [A93N02.total_upper](A93N02.lean#L992) 合计 19 个收费区间后，[Rows93.ranked](Rows93.lean#L94) 得到
   $$D_b(N)>\frac{3439258}{10^{12}}H(N)+\frac{\mathrm{limit}(N)-\mathrm{ranks}(N)}{18},\quad b=0.699998.$$
   这里的 `Rows93.ranks` 为第 3 至第 7 秩的和。仍需控制 `Rows93.ranks N ≤ Rows93.limit N`，或直接证明 `Top.total N ≤ Rows93.cap N`。新 `cap` 比 R92 大超过 $0.000003623476756568 H$。

2. **窄区间。** 记 $C$ 为 `A93N11.excess N` 的基数，即两个嵌套素数对区域之间筛后余数为合数的有序对数。两区域分别使用下截点 $N^{0.41175}$ 和 $N^{0.41176401384}$。记 $J$ 为 `A93N10.hits N` 的基数，即内部素数行中已符合目标比例的不同余数个数。[Shell93.interval](Shell93.lean#L147) 证明
   $$0.00064165964140726897193 H+2J<C+2D_b,\qquad C<0.000925723264897430489674 H.$$
   [Shell93.sufficient](Shell93.lean#L155) 需要 $C-2J\le 0.00063478112540726897193 H$。现有上界不足。两个常数的差只描述这条估计路线。[A93N11.reject_mixed](A93N11.lean#L319) 排除了上一轮的一个实数模型。[A93N11.still_open](A93N11.lean#L351) 的另一组实数只满足其中列出的约束，不能据此断言有整数反例。

3. **同一行的重复计费。** [Overlap93.combine](overlap/Overlap93.lean#L84) 先保留三因子和四因子的全部标记，再逐行取扣除这些标记和已用金额后的正部。只对正部所在行的并集调用一次解析估计。`rebate + rest` 至少覆盖 `rebate` 与旧 `residual` 的较大值，且至多为 `unused` 加 $H/10^{99}$。[Overlap93.wave](overlap/Overlap93.lean#L109) 因而允许将第四阶和的充分条件放宽到 `pairWave N 4 ≤ Close93.fourth N + Overlap93.rest N`。[另一条充分条件](overlap/Overlap93.lean#L151) 使用加权欧拉和 `A90N09.Joint.mass N` 乘以 `B90N09.box N` 的基数，要求该乘积不超过 `Overlap93.limit N`。尚无这些上界的逐偶数证明。

[Close93.simultaneous](Close93.lean) 列出了同一反例必须同时满足的不等式。[主接口的反向测试](type-test.txt) 和 [欧拉和接口的反向测试](overlap/type-test.txt) 都要求 Lean 拒绝去掉前提的调用。`#print axioms` 本身不会显示函数类型里的未证输入。

## 复核范围

- Lean 4.36.0，编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。Mathlib 项目配置为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。可用缓存不含可解析的 Git HEAD，未独立核定缓存提交。
- 20 份并行工作文件 `A93N01` 至 `A93N20` 及 7 份合并证明组成核心。DistriLake 0.2.0 在一个节点上使用 20 个槽，27 个核心研究模块全部从源码构建。Lake 对 51 个上游输入目录发出缺少清单的警告。`overlap` 补充模块另行编译。
- 第二次从空目录重建 27 个模块及 [Audit93](Audit93.lean)，另编译 [Overlap93](overlap/Overlap93.lean)。29 个模块逐个用 `leanchecker` 重放。主目录的 [433 条公理报告](declarations.txt) 和补充目录的 [16 条报告](overlap/axioms.txt) 仅允许 `propext`、`Classical.choice`、`Quot.sound`。对 [20 个主入口](trace.txt) 和 [7 个补充入口](overlap/trace.txt) 跟踪声明类型及可见证明体，检查缺失声明、`exact_article73`、`sorryAx`、GRH 和旧条件根。该诊断按名称筛查，条件仍以具体定理类型为准。
- [上游清单](upstream.tsv) 的 692 个模块以及公开 R74 的 24 个支持源文件与基准提交 `26307cc9f348dd661a6134f3030bb10e284d6af0` 中对应 Git blob 比对。上游对象和 Mathlib 复用缓存，本轮没有全量重建。增量验证不对缓存的源码来源作独立认证。
- Nero-Lean 的 `join.py` 分别核对了 [计数](count.json)、[两条](join.json)[存在性结论](fine.json)、[合并行](overlap/rows.json) 和 [条件接口](article.json) 的类型、调用与公理。

### 复现

先将原项目、Mathlib、PNTPort、Article169 和 [上游清单](upstream.tsv) 中已构建模块的对象目录加入 `LEAN_PATH`。使用绝对路径，包含 R92 的核心、`pooled` 和 `mixed` 三个目录。不要包含已有的 R93 构建目录。在当前目录运行以下命令，`BUILD` 应指向新目录。

```bash
sha256sum -c SHA256SUMS
export BUILD="$(pwd)/build-r93"
export JOBS=3
python3 replay.py
bash check-kernel.sh
bash check-types.sh
LEAN_PATH="$BUILD:$LEAN_PATH" lean -j2 --tstack=1048576 Trace93.lean
bash overlap/check.sh
```

