# R89　逐偶数计数与三因子筛

设 $N$ 为偶数，$N\ge E_7(14000)$。记 $H(N)=C_N N/(\log N)^2$。$D_b(N)$ 计数满足下列条件的素数 $p<N$。要么 $N-p$ 是素数，要么 $N-p=rq$，其中 $r,q$ 为素数、$r\le q$ 且 $r\le q^b$。

## 已证明的无条件结果

[Fine89.explicit_count](Fine89.lean) 对每个上述 $N$ 给出

$$
D_{0.91461917011694}(N) > \frac{3439258}{10^{12}} H(N).
$$

[Fine89.one_plus_1p91461917011694](Fine89.lean) 直接返回原仓库的 `GoldbachBelowTwo.LiLiu 0.91461917011694 N`。两条定理只接收 $N$、偶性与阈值条件。[类型检查](Audit89.lean) 直接使用原仓库的 $E,H,D$ 和 LiLiu。Lean 中的小数均为精确数。

[Fine89.chen](Fine89.lean) 还给出 $D_{12}(N)>0.713986464858148740117H(N)$，其中 $D_{12}$ 对第二种情形只要求 $r\le q$，没有幂次限制。

### 证明如何组装

1. [C89N03.chen](C89N03.lean) 对筛余集合 $V$ 证明 $2|V|\le 2D_{12}+M+|T|+2H/10^{100}$。$M$ 统计每个补数中大小低于 $N^{1/3}$ 的不同素因子，$T$ 为需要额外扣除的有序三素数情形。
2. [D89N01.joint_lower](D89N01.lean) 在合并级数与误差后得到 $2|V|-M>6.0217767223887317H$。第一矩的分带见 [C89N02](C89N02.lean)，另一独立上界见 [C89N07](C89N07.lean)。
3. [Embedding89](Embedding89.lean) 将 $T$ 嵌入切换区域。[Switch89](Switch89.lean) 处理乘积坐标可能与模数有一个共同素因子的情况。[D89N04](D89N04.lean) 在内层使用四次上界，在外层核对整数和，给出体积上界 $0.574109394762N/\log N$。
4. [D89N06](D89N06.lean) 控制小补数和平方项。[B89N05](B89N05.lean) 与 [Fine89.pairs](Fine89.lean) 对排除的双素数同时计入两个顺序，再除以二。[Fine89.log_cut](Fine89.lean) 给出所用对数的有理上界。最后使用 $D_{12}=D_b+B_b$。
5. [C89N08](C89N08.lean) 另有权重模型及带显式剩余量的估计。其中数值模型未作为上述无条件证明的输入。

## 原文目标仍有条件

原文取 $b=349999/500000=0.699998$，对应更严格的素因子约束。上述无条件结果没有推出此指数。[Close89.printed](Close89.lean) 的前提是每个合格的 $N$ 满足 `Close89.Remaining N`。同一文件的 `rows` 已证明 `Joint.Pooled N 1.699998`，其中的数字是费用参数。

令 $G=D_{0.699998}-3439258H/10^{12}$、$X=$ `Tight89.extra`、$U=$ `A88N14.unusedError`。[Tight89](Tight89.lean) 证明以下每一行的 $cH+X<F+0.178G$。若对每个合格 $N$ 能证明任意一行 $F\le cH+X$，即可获得严格正性。

| $F$ | $c$ |
| --- | --- |
| `Bill88.net N (Reduce88.survivor N)` | 0.091366186588897784 |
| `Bill88.net N (A88N04.three N)` | 0.1686550553736 |
| `Close87.net N` 减 $U$ | 0.2329065503736 |
| `Close87.left N` 减 $U$ | 0.30959053326 |

[Close89.absolute](Close89.lean) 已得 `Close87.net N` 至多 $0.803026554259086861H$。这项上界不足以解决第三行。若原文计数不等式失败，[Close89.obstruction](Close89.lean) 证明剩余两集合的大小分别超过 $0.516366706237087089H$ 和 $0.950573834241032123H$，另加同一个非负项 `Tight89.due N`。同一反例还必须满足 $B_{0.699998}>0.713983025600148740117H$。尚未排除这些条件同时成立。

## 复核范围

Lean 4.36.0，编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。Mathlib 项目配置为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。本次复用预建依赖，本地 Mathlib 缓存的 Git HEAD 无法独立确认。[上游文件表](upstream.tsv) 记录 563 个公开源码对象的 Git blob。此目录是增量包，需要准备好上游模块。

DistriLake 0.2.0 单节点 20 个并行槽复编 41 个研究模块。另从空输出目录复编 42 个模块，含 Audit89，再逐个用 leanchecker 重放。[公理清单](declarations.txt) 覆盖 911 个公开声明。[依赖追踪](trace.txt) 抽取 23 个入口。[负向类型检查](type-test.txt) 确认 Lean 拒绝把条件定理直接当成 Statement312。三个 Nero-Lean 接口分别检查[无条件结论](fine.json)、[行费用](join.json)和[原文条件定理](article.json)。

将 Mathlib、原项目、Article169、PNTPort、R88 及更早依赖的对象目录加入 LEAN_PATH，包括 Volume88 所在目录。使用绝对路径，并在本目录运行以下命令。BUILD 需指向空目录。

```bash
sha256sum -c SHA256SUMS
export BUILD="$(pwd)/build-r89"
export JOBS=3
python3 replay.py
bash check-kernel.sh
bash check-types.sh
LEAN_PATH="$BUILD:$LEAN_PATH" lean -j2 --tstack=1048576 Trace89.lean
```
