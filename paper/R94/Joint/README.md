# R94　逐偶数合并筛下界与平方自由余项

**原文的无条件 $1+1.699998$ 仍未闭合。** 本轮在原阈值和目标指数上证明了一条允许第一项为平方自由合数的计数定理。要求第一项为素数时，已证指数见下表。

全文取偶数 $N\ge E_7(14000)$，$H=H(N)=C_N N/(\log N)^2$。$D_b(N)$ 计数素数 $p<N$，其中 $N-p$ 是素数，或 $N-p=rq$，素数 $r\le q$ 满足 $r\le q^b$。$b_{170}=349999/500000$。所有有限小数都按精确有理数使用。

## 已证的素数结论

| 保留的计数系数 | 本轮的 $b$ | [R93](../../R93/Joint/README.md) 的 $b$ | 本轮入口 |
|---|---|---|---|
| $D_b/H>3439258/10^{12}$ | 0.908627579340466383 | 0.908628773378806812 | [explicit_count](Count94.lean#L47) |
| 仅需正计数，本轮 $D_b/H>2.677\times 10^{-18}$ | 0.908627188714966441 | 0.908628382752793544 | [count_pos](Count94.lean#L39) |

[Best94.chen](Best94.lean#L66) 将 $D_{12}/H$ 的严格下界从 0.76655270598552022697 提高到 0.76656321887403938175。[Count94](Count94.lean#L62) 给出两条 LiLiu 存在性结论。[整数版本](Count94.lean#L55) 对第一行使用 $r^{1000000000000000000}\le q^{908627579340466383}$。两行均未使用 GRH。

## 目标指数下可以保证多少个候选整数

[Square94.explicit](correlation/Square94.lean#L146) 无条件给出互异整数构成的集合 $S$，满足

$$
|S|>6.9467771127926388861498\,H.
$$

对每个 $m\in S$，有 $m<N$，$m$ 平方自由，且 $N-m=rq$，其中 $r\le q$ 为素数且 $r\le q^{0.699998}$。此外，$m$ 是素数，或 $m$ 恰有 2 至 6 个互异的素因子，且每个素因子至少为 $N^{0.16666666666666666666}$。这里不能由 $|S|$ 的下界断言集合中存在素数。

1. [Annulus94](Annulus94.lean) 和 [Clip94](Clip94.lean) 允许按第一素因子选择上筛权、下筛权或零。先合并相同选择的行，每类只使用一次分布误差。
2. [Extent94](Extent94.lean) 对 $N^{1/6}<r\le N^{0.41175}$、$q>N^{0.58824}$、$rq\le N$ 的素数对给出体积下界。[Cover94](Cover94.lean#L37) 证明该区域满足指数约束，并将它与两个窄区域合并。
3. [Composite94](correlation/Composite94.lean) 同时计算素数与筛后合数。[Distinct94](correlation/Distinct94.lean) 处理交换 $r,q$ 导致的重数，剔除不满足指数条件的边界项。该边界损失至多 $H/10^{150}$。
4. [Square94.tiny](correlation/Square94.lean#L79) 以平方倍数的并集和望远镜求和证明，含有重复素因子的候选整数至多 $H/10^{150}$。

## 要求第一项为素数时还缺的估计

令 $C_k$ 为 [Square94.part](correlation/Square94.lean) 中恰有 $k$ 个素因子的合数个数，$C=\sum_{k=2}^6 C_k$。记 $G$ 为 [Composite94.credit](correlation/Composite94.lean#L209)，$U$ 为 [Ceiling94.refund](correlation/Ceiling94.lean#L148)。两者都已证明非负。若原文的严格计数下界在这个 $N$ 上失败，[Square94.window](correlation/Square94.lean#L161) 证明必须同时满足

$$
6.9467736735346388861498\,H+G/2
<C<
10.02208089270747445248\,H-U.
$$

[Square94.article](correlation/Square94.lean#L139) 要求逐偶数证明 $C\le 6.9467736735346388861498\,H+G/2$。目前只证明了上面的右端上界，没有证明该充分条件。去掉参数的调用在[反向类型测试](correlation/type-test.txt)中被 Lean 拒绝。此处的差额是计数差，不能用作完成比例。

## 逐偶数合并行与其他路径

[Rows94.fixed_rows](Rows94.lean#L165) 给出

```lean
Joint.Pooled N 1.528042983431117 ∧
Budget64.rowFee N < 1.528042983431117 ∧
66.841625568120522018 * H N < Budget64.S N
```

上一轮对应的常数为 1.528047194487815277 和 66.841549769099939179。合并行的正性已证。行费用参数与 $b$ 不同，合并行下界也没有逐一验证原文 190 行的各自预算。[Focus94](Focus94.lean#L50) 对共用同一项的两条估计取最大值，再计入独立的返还。

[Deviation94.failure](Deviation94.lean) 表明，若原文计数失败，宽区域中逐行上筛主项和非素数余项付款之差的绝对值之和，加上额外贡献，严格小于该区域主项的 $4.074902571061\times10^{-7}$ 倍。[Close94.simultaneous](Close94.lean#L22) 还列出同一反例需满足的角度秩、欧拉和及窄区间约束。[Close94.printed](Close94.lean#L75) 需要一个逐偶数成立的析取命题。见[反向类型测试](type-test.txt)。

## 复核与复现

- 使用 Lean 4.36.0，编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。项目指定 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。缓存的 Git HEAD 未能解析，未独立核实实际缓存提交。
- 20 个并行子任务的 A94N01 至 A94N20 和 12 个合并模块由 DistriLake 0.2.0 单节点 20 槽从源码构建。Lake 对 53 个上游输入目录提示缺少清单。独立空目录构建含 32 个主模块、4 个补充模块和两份审计模块，逐一用 leanchecker 重放。
- [主目录的 790 项](declarations.txt) 和 [补充目录的 54 项](correlation/axioms.txt) 公理检查只允许 propext、Classical.choice、Quot.sound。对 [25 个主入口](trace.txt) 和 [7 个补充入口](correlation/trace.txt) 递归遍历声明类型及可见证明体，检查无法解析的常量和名称中包含 exact_article73、sorryAx、GRH 或旧条件根的依赖。此检查不能排除定理类型中明写的假设。
- [上游清单](upstream.tsv) 的 720 个模块和 R74 的 24 个支持源文件已与基准提交 `dc8c0a697f313e514d75692589cbdc0b715d2074` 的 Git blob 核对。上游对象与 Mathlib 使用现有缓存，未作全项目从零重建。
- Nero-Lean 对七份接口分别执行类型核对、调用和公理检查，包括[计数](count.json)、[存在性一](join.json)、[存在性二](fine.json)、[合并行](rows.json)、[析取条件](article.json)、[平方自由计数](correlation/square.json) 和[五项合数条件](correlation/window.json)。

将原项目、Mathlib、PNTPort、Article169 及上游清单中的对象目录按绝对路径加入 `LEAN_PATH`。包括 R93 的主目录和 overlap，排除 R94 的已有对象目录。下列命令在本目录执行，构建目录须为空。

```bash
sha256sum -c SHA256SUMS
export BUILD="$(pwd)/build-r94"
export JOBS=3
python3 replay.py
bash check-kernel.sh
bash check-types.sh
LEAN_PATH="$BUILD:$LEAN_PATH" lean -j2 --tstack=1048576 Trace94.lean
bash correlation/check.sh
```

