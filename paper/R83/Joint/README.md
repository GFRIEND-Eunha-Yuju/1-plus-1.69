# R83 · 例外零点的必要区间与计数净费用

沿用 [R82 的联合筛下界](../../R82/Joint/Floor82.lean)。这里对每个偶数 N ≥ E₇(14000) 给出原始总误差的二分结论及更强的计数下界，均不使用 GRH。文章的目标为 D > (3439258 / 10¹²) H，余因子指数 b170 = 349999 / 500000。[Close83.printed](Close83.lean#L56) 仍需每个偶数满足至少一项充分条件。

## 分布估计

[Fade83.decaying](Fade83.lean) 在例外次项衰减时把修正误差转回原始误差。[Range83.unique](Range83.lean) 证明，若原始总误差大于 0.000285 H，则有唯一候选特征和零点。记 d 为其导子，β 为零点实部，L = log N。此时同时有

- d ≥ 10¹⁰⁰ 且 φ(d) < 10000 L²
- 1 / (5880 d² (1 + log d)) ≤ 1 − β
- (1 − β) L < log (10000 L² / φ(d))

这些约束保留了例外情形，不能用来宣布每个 N 的原始误差都小于预算。

## 净费用

[Close83.obstruction](Close83.lean#L114) 给出任何假想计数反例必须同时满足的五项超支不等式及 R82 条件的否定。新估计可以分别使用。

- [Tight83.row_margin](Tight83.lean) 将 R82 的显式下界与 R81 的带符号下界取较大值。扣除文章计数目标后，无条件可支付 65.201091951056 H − 2 H / 10¹⁴³ 的净账单。
- [Select83](Select83.lean) 在保留返还的同时把合并窗口的 H 系数提高至约 0.201646，已扣除文章计数目标。[Rank83](Rank83.lean) 替换旧返还并证明新的净估计。[Tight83.net_nn](Tight83.lean) 验证净返还非负。
- [Merge83](Merge83.lean) 用第 8 档提供标记行的替代返还，避免累加已支付的第 9 档。[Island83](Island83.lean) 以第四阶矩支付部分费用，保留活跃行剩余项。

设三项依次为合并窗口费用扣除返还、短窗口净费用扣除增益、秩分支的剩余费用，精确定义见 [Over](Close83.lean#L72)。若文章计数界失败，这三项除以 H 后须同时严格高于下表对应数字。

| 情形 | 合并窗口 | 短窗口 | 秩分支 |
| --- | ---: | ---: | ---: |
| 无候选零点 | 0.20097075053654380053 | 0.00169051540138233256 | 0.20000599789977894756 |
| 不存在落在上述区间内的候选对 | 0.20057475053654379483 | 0.001294515401382328 | 0.1997089978997789436 |

两行分别由 [plain](Close83.lean#L93) 和 [alternative](Close83.lean#L103) 推出。更高的容许费用仍需和实际净支出比较。[Remaining](Close83.lean#L34) 尚未对所有 N 证出。

## 复核

20 路并行复核后由主任务实现、编译和组装。Lean 4.36.0，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。Mathlib 配置 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。使用预构建上游，未独立核对 Mathlib 缓存的 Git HEAD。已核对 [436 个上游 Git blob](upstream.tsv) 和 24 个 R74 支持文件。

DistriLake 0.2.0 单节点重建 8 个研究模块。另在空目录重建含 [Audit83](Audit83.lean) 的 9 个模块并以 leanchecker 重放。见 [32 项公理检查](declarations.txt)、[6 个入口追踪](trace.txt) 和 [条件类型负测](type-test.txt)。Nero-Lean 核对 [Range83.unique](join.json) 与 Close83.printed。

先将项目、Mathlib、PNTPort 和 R74 至 R82 的依赖对象加入 LEAN_PATH，含 R80 的 Correct80。以下命令在本目录运行，构建目录需为空。

```bash
sha256sum -c SHA256SUMS
export BUILD="$(pwd)/build-r83"
export JOBS=3
python3 replay.py
bash check-kernel.sh
bash check-types.sh
LEAN_PATH="$BUILD:$LEAN_PATH" lean -j2 --tstack=1048576 Trace83.lean
```
