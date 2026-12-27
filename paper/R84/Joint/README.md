# R84 · 190 行筛下界与计数预算

**对每个满足 N ≥ E₇(14000) 的偶数，无条件证明 S(N) > 66.58371991338459 H(N)。** 这里 S 是 `Budget64.S`。[Close84.rows](Close84.lean#L14) 也给出行费用上界及两个联合筛结论。证明不需要 GRH 或排除例外实零点。

```lean
theorem rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.699998 ∧ 66.58371991338459 * H N < Budget64.S N ∧
    Joint.Pooled N 1.542371076 ∧ Budget64.rowFee N < 1.542371076
```

**文章的主计数不等式和 LiLiu 结论仍有前提。** 行费用 1.542371076 与余因子指数是两个不同参数。余因子指数固定为 b170 = 349999 / 500000。

## 证明中用到的修正

- [Mixed84.joint_error](Mixed84.lean) 将 R80 扩展的单、双、三重支撑接到 R79 带修正的混合估计。它们合并消耗至多 1.00000000000001 倍的修正标记误差，另加 0.00000169 H。
- [Price84.directional](Price84.lean) 将 R81 的矩估计和 R79 修正的根项下界组合。对标记部分保留系数 18，另扣 0.00000234 H。
- [Sieve84.corrected](Sieve84.lean#L30) 合并两者后，修正标记误差的净系数为正数 0.022400499999820224005。额外扣除合计 0.000032722143155 H。若例外导子的素因子都在筛集内，使用 R82 的修正误差上界 0.000186 H。导子含筛集外素因子时，使用移除其倍数的上界。没有候选零点时直接使用原始误差估计。
- [Sieve84.signed](Sieve84.lean#L63) 同时保留非负的 `saved N` 和 66.587100635461 H / log N。相对于 [R82](../../R82/Joint/Floor82.lean#L86)，显式阈值下的主系数提高了 1.38256605568459。R81 对充分大偶数的更小行费用仍为独立的渐近结论。

## 距离文章目标的具体缺口

令 B = Pool76.bill N − Ledger77.refund N。[Close84.margin](Close84.lean#L24) 证明

```text
66.58365800674059 H + 66.587100635461 H / log N + saved N − 2 H / 10^143
    < B + 18 (D − 3439258 H / 10^12).
```

因而 [Close84.sufficient](Close84.lean#L51) 只需 B ≤ 66.583658006740589 H 即可推出目标。更完整的条件可以保留对数项和返还，或使用 [R83 的其他窗口](../../R83/Joint/Close83.lean#L34)。同一主项在这些分支中只计一次。

[Close84.printed](Close84.lean#L56) 的输入为 `∀ N, Even N → threshold ≤ N → Close84.Remaining N`。尚未证明该全称命题。[类型负测](type-test.txt) 确认省略输入后无法直接得到 Statement312。[Close84.obstruction](Close84.lean#L71) 同时给出假想反例所需的账单超支、R83 各路线的失败及例外零点或三项超支的限制。

## 复现与依赖边界

Lean 4.36.0，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。Mathlib 配置 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。使用预建上游，未独立核对 Mathlib 缓存的 Git HEAD。核对了[上游清单](upstream.tsv)的 444 个公开 Git blob 及 24 个 R74 支持文件。

DistriLake 0.2.0 单节点重建 4 个研究模块。另在空目录复编含 [Audit84](Audit84.lean) 的 5 个模块，使用 leanchecker 逐个重放。见 [18 项公理检查](declarations.txt)、[6 个入口追踪](trace.txt) 与[条件类型负测](type-test.txt)。Nero-Lean 分别验收 [Close84.rows](join.json) 和 Close84.printed。

把项目、Mathlib、PNTPort 和 R74 至 R83 的依赖对象预先加入 LEAN_PATH，含 R80 的 Correct80。以下命令在本目录运行，构建目录需为空。

```bash
sha256sum -c SHA256SUMS
export BUILD="$(pwd)/build-r84"
export JOBS=3
python3 replay.py
bash check-kernel.sh
bash check-types.sh
LEAN_PATH="$BUILD:$LEAN_PATH" lean -j2 --tstack=1048576 Trace84.lean
```
