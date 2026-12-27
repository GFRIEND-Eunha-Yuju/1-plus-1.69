# R85 · 逐偶数筛下界与素数乘积的大导子估计

**已无条件证明**，对每个满足 $N\ge E_7(14000)$ 的偶数，
$$ S(N)>66.623022643200101611 H_N,\qquad
\mathrm{rowFee}(N)<1.540187590371139584. $$

这里 $S$ 对应 `Budget64.S`。相较 [R84](../../R84/Joint/README.md)，下界主系数增加 0.039302729815511611。关键是 [A85N17](A85N17.lean#L714) 在标记组合 [0,10] 上保留了 0.59 倍的交叉计数，同时扣掉相应的行误差。[Close85.rows](Close85.lean#L20) 的核验类型为

```lean
theorem rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.699998 ∧ 66.623022643200101611 * H N < Budget64.S N ∧
    Joint.Pooled N 1.540187590371139584 ∧ Budget64.rowFee N < 1.540187590371139584
```

**主计数下界和 LiLiu 仍有条件。** 行费和余因子指数是两个参数，$b_{170}=349999/500000$ 保持不变。这里没有假定 GRH、EH 或未经验证的文章主结论。

## 从行估计到计数

[Close85.margin](Close85.lean#L34) 把独立得到的 [第一笔返还](A85N08.lean) 和 [第二笔返还](A85N09.lean) 取最大值，避免重复抵扣。记 $B=\mathrm{Pool76.bill}-\mathrm{Ledger77.refund}$，则

$$ B+18\left(D_{b_{170}}(N)-\frac{3439258}{10^{12}}H_N\right)>\mathrm{limit}(N)>66.622960736556101610 H_N. $$

因此证明 $B\le 66.622960736556101610 H_N$ 即可。还可选择下列任一充分条件，同一个偶数只需满足一条。

| 估计 | 证明入口 |
|---|---|
| `marked N ≤ 6.019173618239588708120146187 * H N` | [marked_sufficient](Close85.lean) |
| `Window78.cost N ≤ pairLimit N` | [A85N15.count](A85N15.lean#L1172)，含例外分支 |
| `compact N ≤ 0.00166853196351730 * H N` | [compact_margin](Close85.lean#L77) 结合 [A85N11.higher](A85N11.lean) 和 [A85N12.rank_margin](A85N12.lean) 消去原始绝对误差项 |
| `eighth N ≤ 2.35179282 * H N` | [A85N06.margin](A85N06.lean#L923) |

[Remaining 和 point](Close85.lean) 也保留了短窗、秩与前序充分条件。`Close85.printed` 仍要求每个目标偶数都满足 `Remaining`。[类型负测](type-test.txt) 验证了直接把它用作 `Statement312` 会被 Lean 拒绝。[obstruction](Close85.lean#L147) 给出计数结论若失败，必须同时违反的多项界。

## 非对角项的另一条证明路线

[Product85](Product85.lean) 将 PNTPort 的双线性分块证明推广到两个模长不超过 1 的序列，在乘积限制下把总对数因子控制为 $(2+\log x)^2$。[High85](High85.lean) 的大导子界为 $50000\log^2(x)x/U$，条件包含 $\log x\ge100$、$U\ge1$、$\sqrt w\ge U\log x$ 和 $Q\le\sqrt x/U$。

令 $R$ 为原文中的外层素数集合，令 $P=\{(r,t)\in R^2:rt\le N\}$。[Pairs85](Pairs85.lean) 证明 $2\,\mathrm{OffDiagonal.count}(N)$ 至多为 $P$ 中 $N-rt$ 为素数的有序对数量。取 $U=10^{30}\log^7 N$。[AP85](AP85.lean) 证明

$$\sum_{q\in\mathcal M}\left|\#\{(r,t)\in P:rt\equiv N\pmod q\}-
\frac{\#P+\mathrm{small}(N,q)}{\varphi(q)}\right|
\le \frac{N}{10^{25}\log^4N}.$$

这里 $\mathcal M$ 限于 $1\le q\le N^{0.4999}$、与 $N$ 互素且没有 $R$ 内素因子的模数。带符号的小导子投影 [small](AP85.lean) 仍留在模型里。[Major85.sieve](Major85.lean) 用满足 `Upper` 的筛权给出真实非对角计数上界，[Close85.product](Close85.lean) 取它与 [A85N05](A85N05.lean) 原有上界的较小值。要据此闭合，还需选择有效筛权，估计主项、小导子投影与其余费用。

## 复现与依赖范围

本目录包含 20 路并行提交与合并验证使用的 8 个研究模块。Lean 4.36.0，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。Mathlib 配置 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。复用已构建的上游依赖，未独立核对 Mathlib 缓存的 Git HEAD。核对了[上游清单](upstream.tsv)中 448 个公开 Git blob 及 24 个 R74 支持文件。还需原项目的 Article169、PNTPort 与 Mathlib 环境。

DistriLake 0.2.0 单节点重建 28 个研究模块。另在空目录复编含 [Audit85](Audit85.lean) 的 29 个模块，再用 leanchecker 逐一重放。见 [613 项公理检查](declarations.txt)、[12 个入口追踪](trace.txt) 和[类型负测](type-test.txt)。Nero-Lean 分别核对 [Close85.rows](join.json) 和 Close85.printed 的接口。

先把上游项目、Mathlib、PNTPort 以及至 R84 为止的依赖对象加入 LEAN_PATH。以下命令在本目录运行，构建目录需为空。

```bash
sha256sum -c SHA256SUMS
export BUILD="$(pwd)/build-r85"
export JOBS=3
python3 replay.py
bash check-kernel.sh
bash check-types.sh
LEAN_PATH="$BUILD:$LEAN_PATH" lean -j2 --tstack=1048576 Trace85.lean
```
