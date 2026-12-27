# R86 · 非对角计数与三、四因子余项

对每个偶数 $N\ge E_7(14000)$，[Close86.rows](Close86.lean) 无条件给出

$$ S(N)>66.841366575971383557 H_N,\qquad
\mathrm{rowFee}(N)<1.528057371883846143. $$

同时得到 `Joint.Pooled N 1.699998` 和 `Joint.Pooled N 1.528057371883846143`。这两个数控制逐行误差。要得到 $1+1.699998$，还需证明 $b=349999/500000$ 时的计数结论。

**文章定理 3.12 仍为条件式。** [Close86.printed](Close86.lean) 需要每个在上述范围内的偶数满足 `Close86.Remaining`。只统计证明所依赖的公理无法检测这个参数。[类型负测](type-test.txt) 检查将该函数直接赋予无条件计数命题时 Lean 会拒绝。

## 已证明的解析估计

1. [A86N17](A86N17.lean) 给出包括标记组合的有符号筛和下界，主系数比 [R85](../../R85/Joint/README.md) 增加 0.218343932771281946。
2. [Prefix86](Prefix86.lean) 与 [Uniform86](Uniform86.lean) 把实际外层素数乘积的同余估计推进到所有相关导子。允许保留至多一个 Page 候选的带符号投影，修正后的绝对误差和至多为 $N/(10^{102}\log^3 N)$。候选存在时，其导子至少为 $10^{100}$。
3. [Response86](Response86.lean) 证明该例外投影的筛权系数绝对值至多为 $8.001617521\cdot 10^{-40}C_N/\log N$。[Cost86](Cost86.lean) 给出 $\mathrm{OffDiagonal.count}(N)\le 2.854462295816931 H_N$。[Erase86](Erase86.lean) 也提供一条删除因子的独立路线。
4. [Rank86.joint](Rank86.lean) 用新非对角估计重新推导联合界，并从返还中扣除已替换的旧项。[B86N18](B86N18.lean) 给出 $\mathrm{residual}(N)\le1.890831287 H_N$。[B86N11](B86N11.lean) 单独处理两个小因子命中的行和混合命中行，总计至多 $0.078958177 H_N$，包含相应未使用的额度。

## 尚需证明的估计

记 $G=D_b(N)-3439258 H_N/10^{12}$。[Close86.thin_bound](Close86.lean) 给出

$$0.01267420923605943 H_N < \mathrm{thinCost}(N)+0.178G.$$

`thinCost` 等于 `B86N11.due` 扣除 `B86N11.refund` 和 $0.178$ 倍的 `Close86.credit`。其中 `due` 仅涉及正费用的三、四因子行，要求 `Base60.b + A81N07.u ≤ 1`。若能证明净费用至多为左端，即可推出 $G>0$，进而得到目标存在性。另一条充分路线是证明 `A85N05.other N ≤ 15.460983344622625556 * H N`。

## 复现与依赖范围

本目录包含 20 路并行任务的 23 个模块及合并验证使用的 7 个研究模块。Lean 4.36.0，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。Mathlib 配置 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。复用已构建的上游依赖，未独立核对 Mathlib 缓存的 Git HEAD。核对了[上游清单](upstream.tsv)中 476 个公开 Git blob 及 24 个 R74 支持文件。还需原项目的 Article169、PNTPort 与 Mathlib 环境。

DistriLake 0.2.0 单节点重建 30 个研究模块。另在空目录复编含 [Audit86](Audit86.lean) 的 31 个模块，再用 leanchecker 逐一重放。见 [628 项公理检查](declarations.txt)、[13 个入口追踪](trace.txt) 和[类型负测](type-test.txt)。Nero-Lean 分别核对 [Close86.rows](join.json) 和 Close86.printed 的接口。

先把上游项目、Mathlib、PNTPort 以及至 R85 为止的依赖对象加入 LEAN_PATH。以下命令在本目录运行，构建目录需为空。

```bash
sha256sum -c SHA256SUMS
export BUILD="$(pwd)/build-r86"
export JOBS=3
python3 replay.py
bash check-kernel.sh
bash check-types.sh
LEAN_PATH="$BUILD:$LEAN_PATH" lean -j2 --tstack=1048576 Trace86.lean
```
