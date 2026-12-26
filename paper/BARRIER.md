# 有符号筛的进展与两组净余量反证

**1+1.699998 的无条件主定理仍开放。** [最新 Lean 结果](MIXED.md) 对每个充分大的偶数证明完整筛和 S > 60.91243913292 Hₙ，Joint.Pooled 参数降至 1.85744223。单首档有符号和已证明 F < 1.11971445122 Hₙ，证明 F ≤ 0.73315721247 Hₙ 即足以推出目标计数。

**原文定理 3.12 尚未无条件闭合。** 这里考察 $b=349999/500000$，$D_b(N)$ 以不同的素数 $p$ 计数。目标是对每个达到 $E_7(14000)$ 的偶数证明 $D_b(N)>3439258\,H_N/10^{12}$。以下新证明无须假设 GRH。条件结论的额外输入在表格和 Lean 签名中列出。

## 三组实际估计

|对象|本页所述版本的界|仍需达到的界，取七项价格改进方案|
|---|---|---|
|[合并筛和](Route52/Checkpoint52.lean) $S$|在显式区间 $S\ge-3347.13H_N$，充分大时 $S>-3306.25225746H_N$|$S\ge(R-18\cdot21686/10^9)H_N$，系数约为 $94.346009$|
|[角域扣除](Route52/J07a.lean)|原 Groups 可精确缩至秩 3 至 7、收费编号 0 至 18 和一个非负条件。第十秩每个点还能返还至少 51.0418868 个权重单位|[Active](Route52/Transfer52.lean) 的 24 项上界，每项加 $5/10^6$|
|[严格非对角计数](Route52/J18a.lean)|在显式区间 $\mathrm{count}\le12.571214H_N$，已得到 Pricing.Upper N 10.205094|Pricing.Upper N $(1/10^5)$，即系数须降到 $\mathrm{adjusted}\log(500000/349999)+10^{-5}$|

[J11a](Route52/J11a.lean) 证明对充分大的偶数，普通粗筛和严格大于 $9.74131903H_N$，乘 18 后严格大于 $175.3437425H_N$。[J14a](Route52/J14a.lean) 将每个低素因子的扣分汇总为一阶矩，得到上表中的有限下界。[Checkpoint52.pooled](Route52/Checkpoint52.lean) 因此能给出充分大时的 Joint.Pooled N 188.922148。误差如此大时，该命题允许负值。

[Checkpoint52.reduction](Route52/Checkpoint52.lean) 也给出一条只求充分大时计数的充分条件。若净扣分不超过 $80.99776326H_N$，并有表中两组上界，就能得到目标常数。这个净扣分界尚未证明。普通粗筛的充分大下界不能代替显式阈值上的粗筛界。

## 逐行预算

[Book52.ledger](Route52/Book52.lean) 将普通粗筛、提高截点后的粗筛与 189 个其他标记行精确合并。特殊键 [2001] 等于两次粗筛的差。两项粗筛的系数分别为 12.6792453 和 5.3207547。所有行取同一个偶数、同一个素数池及同一个归一化。带标记行的符号已经包含在 obs 内。

[四套逐行目标](targets52.tsv) 每列均给出目标分子。分母是 $7\cdot10^{16}$，再乘 $H_N$。coefficient 列需除以 $10^7$。键 [] 和 [2001] 的目标分别用于两个粗筛和，其余键用于 obs。表格只记录所需的下界。运行 [book52.py](tools/book52.py) 可复算每个分子及合并预算。

在各列的行下界、Active N $(5/10^6)$ 与 Pricing.Upper N $(1/10^5)$ 同时成立时，以下结论成立。行容差以 $10^{-9}$ 为单位。末列为 $D_b(N)/H_N$ 的严格下界，另有可保留的非负返还项。

|方案|改进价格数|普通行容差|八个改价位置的容差|合并行误差上限|条件计数系数|
|---|---:|---:|---:|---:|---:|
|[seven](Route52/Transfer52.lean)|7|330|330|0.000021686|0.000005086591|
|[standard](Route52/Relax52.lean)|8|330|330|0.000013109|0.000013663|
|[uniform](Route52/Relax52.lean)|8|587|587|0.000023317|0.0000034555|
|[mixed](Route52/Relax52.lean)|7|330|1250|0.000023264|0.0000035085|

表中 seven 对应 Lean 的 `Seven52.Input .loose`，每行 330 ticks。Lean 的 `.seven` 使用 280 ticks。七项方案在 [6,7] 上使用 before 列，仍要求该行达到相应的原价格下界。四套方案中，两项粗筛均用普通行容差。角域误差共计 $24\cdot(5/10^6)/18$。再加排除对误差与小量 $181/(18\cdot10^{100})$，按 [Transfer52.transfer](Route52/Transfer52.lean) 与原文的 $1/25000$ 和计数常数核算。[Seven52](Route52/Seven52.lean) 另有免去某些对角行的方案，使用不同的角域与排除对容差。

[Pair52.buchstab](Route52/Pair52.lean) 对 $i\le j<16$ 的双标记行排除相同素数。当 $i=j$ 时有序对的和恰为该行两倍。先扣第三标记，再加第四标记。[Range52](Route52/Range52.lean) 从账本抽出八个改价位置，对第三标记指数至多 0.087033、第四标记指数至多 0.03 的分区验证平方条件。该范围没有覆盖全部积分区域。区域可用性、价格积分和带权分布余项需要分别证明。

## 两条充分路线已经排除

记 $L=\log N$，$T$ 为 [Assembly51.tolerance](Article169/Assembly51.lean)。在 [RowsFloor52](Route52/RowsFloor52.lean) 选定的子区间内，加权调和体积至少为 2.7368。[Radii52](Route52/Radii52.lean) 由两种方法控制 Selberg 分母，得到在原半径下 $\mathrm{triple1}\ge277N/L^2$。**这是所用上界表达式的下界。实际三因子计数没有由此得到下界。**

* 对 [Wider51](Wider51.lean) 的 0.4999 方案，[Barrier52](Route52/Barrier52.lean) 证明在充分大的 $N=2^k$ 上，主项与返还合计至多 $115N/L+T$。因而 $\mathrm{net}+162N/L\le T$。Surplus 和 Margin 均为假。[Uniform52](Route52/Uniform52.lean) 允许半径随两行标记变化。保持这组主项与返还，若半径处处至少为 1，且选定子区间内不超过 $N^{0.225}$，只扣这一个上界仍至少差 $3N/L$。
* 对 [External51](External51.lean) 的 0.499 方案，[J17a](Route52/J17a.lean) 在同一反例族得到 $\mathrm{net}+163.51808N/L\le T$。原 Margin 和保留有符号分布误差的充分条件都不成立。另有 threshold_incompatible，直接证明 explicit51 的两项要求在 $N=E_7(14000)$ 不相容。

反证只涉及这些特定筛式。它们没有反驳原文定理、Analytic51 或 Joint.Pooled 的目标。早期的条件蕴含式和已经证出的分布估计仍然有效。

## 复现

编译环境与[基础项目](README.md)相同。Lean 4.36.0 的提交为 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9。Mathlib 的提交为 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。先按 [THIN](THIN.md#核验与复现) 取得固定的 sx349 源码。以下命令从 paper 目录执行，每次指定全新的工作目录。

~~~sh
lake build Article169
lake env python3 tools/external51.py ../../sx349-51 ../../bv-work --jobs 4
lake env python3 tools/route52.py ../../bv-work ../../route-work --jobs 4
python3 tools/book52.py | cmp - targets52.tsv
~~~

默认的 Article169 构建不会自动调用上面的外部检查。两台独立主机分别编译了 [62 个模块](verification/route52.sha256)，得到相同的[对象清单](verification/objects52.sha256)和 [51 个声明的签名及公理记录](verification/Check52.txt)。[检查入口](Check52.lean) 也经 DistriLake 0.2.0 单节点重放。[Nero-Lean 八项调用](verification/Nero52.json) 在检查调用时使用最大递归深度 16384。运行仓库根目录的 verify.py 可离线核对清单与记录，重编译需执行上述 Lean 命令。

### 原包预筛的可选接入

[Mertens52.presieve](Route52/Mertens52.lean) 对任意有限素数集合证明实数端点的两变量乘积条件。取 $W=E_2(10000)$ 和 $\varepsilon=4/10^{10000}$。[PreGen52](PreGen52.lean) 用它满足原仓库两个预筛定理的 AllLevelsMertensCond 参数。上下界都保留了 wRem，尚不能据此给各行定价。

若已有原包相符的 lean 源目录，可在上述检查之后运行以下命令。

~~~sh
lake env python3 tools/pregen52.py ../../goldbach-below-two/lean ../../route-work ../../linear-work --jobs 4
~~~

使用的原包工作树快照为 e4d77937efc3876add04fae27839ea2f99710dc3，已逐一核对 [85 个源文件](verification/linear52.sha256)。复核时 [Nero 仓库](https://github.com/Nero-17/goldbach-below-two) 的 GitHub API 返回 404，无法确认公开下载渠道。此处仅提供适配器和哈希。前面的 62 个模块不需要这 85 个源文件。两台主机对这 85 个文件与适配器的重编译产生相同的[对象清单](verification/linearObjects52.sha256)及[公理输出](verification/PreGen52.txt)。原包保留了编译警告，包括旧名称和未使用变量。
