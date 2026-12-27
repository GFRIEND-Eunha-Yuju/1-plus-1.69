# R90　移动分界与逐偶数误差估计

设 $N$ 为偶数，$N\ge E_7(14000)$。记 $H(N)=C_N N/(\log N)^2$。$D_b(N)$ 计数满足下列条件的素数 $p<N$。要么 $N-p$ 是素数，要么 $N-p=rq$，其中 $r,q$ 为素数、$r\le q$ 且 $r\le q^b$。

## 已证明的无条件结果

[Fine90.explicit_count](Fine90.lean) 与 [Fine90.one_plus_1p90915102997538](Fine90.lean) 对每个上述偶数给出

$$
D_{0.90915102997538}(N)>\frac{3439258}{10^{12}} H(N).
$$

表示结论使用原仓库的 `GoldbachBelowTwo.LiLiu 0.90915102997538 N`。相对 [R89](../../R89/Joint/README.md)，保持计数系数和阈值，指数从 $0.91461917011694$ 降到 $0.90915102997538$。两条定理只接收 $N$、偶性与阈值条件。[类型检查](Audit90.lean) 使用原仓库的计数、归一化因子和参数。

[Anchor90.chen](Anchor90.lean) 给出 $D_{12}(N)>0.761958993124234371331 H(N)$。这里 $D_{12}$ 允许任意两素数之积。分界取 $371/1149$。[Anchor90.weighted](Anchor90.lean) 对三因子项按标记次数合并计费，全区域支付三分之二，去掉锚点后的尾区再支付三分之一。[Tail90.tail_bound](Tail90.lean) 单独估计尾区，避免重复回收同一笔费用。

## 原文指数的剩余问题

[Close90.rows](Close90.lean) 继承了逐偶数的 $S>66.841366575971383557H$ 以及 `Joint.Pooled N 1.528057371883846143`。这里的参数表示行预算。对 $b=349999/500000$，目前 [Close90.printed](Close90.lean) 仍需要每个合格偶数都满足 `Close90.Remaining`。本次新增的几种充分条件是逐点的，同一个 $N$ 满足其中一种即可。仍未证明它们覆盖全部偶数。

- [A90N07.spill_zero](A90N07.lean) 对每个 $N$ 消去高阶溢出项。[A90N15.loss_bound](A90N15.lean) 对上述偶数给出换筛损失至多 $0.001505933229H$。
- [Ledger90.balance](Ledger90.lean) 合并两者，得到 $1.012627331333H+\mathrm{credit}\le D_b+B_b+\mathrm{linearLoss}$。这里 $B_b$ 计入 $D_{12}$ 中未满足幂限制的部分。
- [A90N02.linear_lower](A90N02.lean) 支付零阶和一阶误差，保留二至五阶实际有符号和。合并 [配对估计](A90N09.lean) 后，[Ledger90.signed](Ledger90.lean) 给出 $0.299271729158387674H\le D_b+\mathrm{cost}$。因此只要严格证明 $\mathrm{cost}<0.299268289900387674H$ 即可完成原文计数界。
- [Close90.obstruction](Close90.lean) 还说明，若某个合格偶数违反原文计数界，必须有 $B_b>0.761955553866234371331H$ 且 $\mathrm{pairWave}(N,4)>0.388799613559136362648H$。定理保留了额外的非负项。这些必要条件尚未被排除。

## 复核范围

Lean 4.36.0，编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。Mathlib 项目配置为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。本次复用预建依赖，本地 Mathlib 缓存的 Git HEAD 无法独立确认。[上游文件表](upstream.tsv) 记录 604 个公开源码对象的 Git blob。此目录是增量包，需要准备好上游模块。

DistriLake 0.2.0 单节点 20 个并行槽复编 31 个研究模块。另从空输出目录复编 32 个模块，含 Audit90，再逐个用 leanchecker 重放。[公理清单](declarations.txt) 覆盖 950 个公开声明。[依赖追踪](trace.txt) 抽取 15 个入口。[负向类型检查](type-test.txt) 确认 Lean 拒绝把条件定理直接当成 Statement312。三个 Nero-Lean 接口分别检查[无条件结论](fine.json)、[行费用](join.json)和[原文条件定理](article.json)。

将 Mathlib、原项目、Article169、PNTPort、R89 及更早依赖的对象目录加入 LEAN_PATH，包括 Volume88 所在目录。使用绝对路径，并在本目录运行以下命令。BUILD 需指向空目录。

```bash
sha256sum -c SHA256SUMS
export BUILD="$(pwd)/build-r90"
export JOBS=3
python3 replay.py
bash check-kernel.sh
bash check-types.sh
LEAN_PATH="$BUILD:$LEAN_PATH" lean -j2 --tstack=1048576 Trace90.lean
```
