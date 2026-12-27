# R82 · 在显式阈值上闭合联合筛正性下界

对每个偶数 N ≥ E₇(14000)，[Prime82.pooled](Pooled82.lean#L65) 无条件证明 `Joint.Pooled N 1.699998`。[第 15 路](B81N15.lean#L1040) 使用另一种轮廓积分实现得出相同结论。两条路线共用一部分上游证明。更强的同时估计见 [Close82.rows](Close82.lean#L18)。

```lean
theorem rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.699998 ∧ 65.2011538577 * H N < Budget64.S N ∧
    Joint.Pooled N 1.619180301 ∧ Budget64.rowFee N < 1.619180301
```

这里的 1.619180301 衡量行费用。文章的余因子指数仍为 b170 = 349999 / 500000。**文章要求的 D 下界及 LiLiu 结论仍有条件。** 联合筛的正性不保证扣去其他窗口费用后仍有足够多的表示。

## 从狄利克雷特征到联合筛

1. [边界估计](Line82.lean) 使用 R81 的例外零点唯一性，把低模数对数导数估计放到选定矩形的边上。[普通情形](Ordinary82.lean) 直接移动积分线，[近零点情形](Near82.lean) 计算单个极点的留数。经过平滑及去平滑，得到带真实次项的特征和估计。
2. [Prime82.project](Pooled82.lean) 同时处理非例外特征、远离积分线的修正项及近零点留数。[Weight82.nodal](Node82.lean) 把唯一模型修正后的每个正节点偏差压到 0.000003 N / log N。[Grid82.bias](Mesh82.lean) 在 4096 网格上传递到总误差估计。
3. [Floor82](Floor82.lean) 在无例外时证明原始总误差 ≤ 0.000186 H。有候选零点时，证明存在满足幅值界的 Y，使修正后误差 ≤ 0.000186 H。后者用导子分解后给出无条件的 S 下界。未把修正后误差直接当作原始总误差。

## 计数还缺什么

[Close82.Remaining](Close82.lean#L71) 允许每个 N 选取不同的充分条件。新加入的三条是合并窗口费用、标记行费用和秩三四的净余费，另保留 R81 的所有充分条件。[Select82](Select82.lean) 将第 19 路非对角返还与第 20 路净估计同时计入，扣除目标常数后合并窗口的 H 系数为 0.2014556578011548016。所有对数项和返还均须按定义保留。[Close82.alternative](Close82.lean#L108) 给出若计数界不成立且无候选零点时三个净费用必须同时超过的数值。

[Close82.printed](Close82.lean#L83) 仍需证明 `∀ N, Even N → threshold ≤ N → Close82.Remaining N`。直接将它赋给 Statement312 的[类型测试](type-test.txt)按预期失败。没有声明完成全偶数 1+1.9996。

## 复核

20 路并行任务中，R82 收入第 01 至 16、18 至 20 路的 19 份研究文件。第 17 路成果由 [R81](../../R81/Joint/A81N17.lean) 导入。Lean 4.36.0，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。Mathlib 配置为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。复用已构建的上游，未独立核对 Mathlib 缓存的 Git HEAD。核对了[上游清单](upstream.tsv)的 408 个公开 Git blob 和 24 个 R74 支持文件。

DistriLake 0.2.0 单节点 20 并发重建 28 个研究模块。另在空输出目录重建含 [Audit82](Audit82.lean) 的 29 个模块，并用 leanchecker 逐一重放。[466 项定理检查](declarations.txt) 和 [33 个入口追踪](trace.txt) 可复核。Nero-Lean 分别验收 [Prime82.pooled](join.json) 与保留前提的 Close82.printed。编译有两个未显式引用参数的提示，见 Pooled82.lean 第 18 行。

先把项目、Mathlib、PNTPort 以及 R74 至 R81 的依赖对象加入 LEAN_PATH，含 R80 的 Correct80。以下命令在本目录运行，构建目录需为空。

```bash
sha256sum -c SHA256SUMS
export BUILD="$(pwd)/build-r82"
export JOBS=3
python3 replay.py
bash check-kernel.sh
bash check-types.sh
LEAN_PATH="$BUILD:$LEAN_PATH" lean -j2 --tstack=1048576 Trace82.lean
```
