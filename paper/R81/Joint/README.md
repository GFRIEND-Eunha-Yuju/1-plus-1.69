# R81　显式实零点间距、联合筛下界及计数费用

本目录针对 [R80](../../R80/Joint/README.md) 开放的小导子估计和计数预算。这里的计数入口 [Close81.printed](Close81.lean) 仍需逐偶数证明 `Close81.Remaining`。[反向类型测试](type-test.txt) 保留了 Lean 对直接交付 `Statement312` 的拒绝。文章的目标指数仍为 `349999/500000`，行误差参数的任何改进都不改变这个指数。

## 已验证的结果

- [Gap81.lower](Lower81.lean) 对每个正模数 b 的非主二次特征证明 Re L(1,χ) ≥ 1 / (210 b (1 + log b))。证明先控制[对数平滑误差](Smooth81.lean)，再用[平方上的正性](Squares81.lean)和[有限换序](Harmonic81.lean)，最后把[截断尾项](Tail81.lean)的界传到 s = 1。
- [Gap81.gap](Gap81.lean) 对 1/2 ≤ β ≤ 1 且 L(β,χ) = 0 证明 1 − β ≥ 1 / (5880 b² (1 + log b))。[Page81.effective](Page81.lean) 将此界接入 R80 的修正项，消去使用真实零点时的额外间距条件。[第 5 路](A81N05.lean) 和 [Region81.isolate](Region81.lean) 给出公共零点排除区域。在 E₇(14000) 起，候选例外对和零点唯一，若存在则导子至少为 10¹⁰⁰。
- [第 11 路](A81N11.lean) 在 x ≥ 2 且 log x ≥ 10³⁸ 时证明 |ψ(x) − x| ≤ x / log¹⁴ x，给出正网格节点上的主特征界。[第 12 路](A81N12.lean) 使用两档模数范围和稀疏网格。[Choice81](Choice81.lean) 证明修正模型唯一，给出通过分布测试后的联合筛结论，以及该结论失败时超支的节点和模数。
- [第 17 路](A81N17.lean) 在指定起点以上对每个偶数给出 S ≥ 66.587100635527746096 H − 18.00000000000018 E₀，其中 E₀ 为 `Charge55.totalErr`。若 E₀ ≤ 0.157814742535950198 H，则 `Joint.Pooled N 1.699998`。对充分大偶数无条件得到 S > 66.587100635527746095 H 和 `Joint.Pooled N 1.542183257464048224`。这一条的充分大阈值没有显式化。
- [Select81](Select81.lean) 同时采用第 16、19、20 路的价格、返还与净下界。扣除目标计数后，合并窗口的 H 系数为 0.2000309564234999983，完整条件包含对数次项、净费用和返还。短窗口费用至少降低 0.00047498456662 H。[第 10 路](A81N10.lean) 把标记三因子和非对角项放在同一平方筛内。

## 验收边界与复现

任一计数窗口达到 [Close81](Close81.lean) 定义的预算即可推出该偶数的计数下界与公开接口的 LiLiu 结论。本次没有证明每个偶数都达到预算。`Close81.obstruction` 说明，充分大的假想计数反例会同时通过两项联合筛测试，并超出三个新预算。

20 路并行成员提交 A81N01 至 A81N20。Lean 4.36.0，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`，Mathlib 配置为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。使用已有上游对象，未重建全部上游或独立核对 Mathlib 缓存的 Git HEAD。核对了[上游清单](upstream.tsv)中的 377 个公开文件和 24 个 R74 支持文件的 Git blob。

DistriLake 0.2.0 使用单节点 20 并发重建 31 份研究模块。单独在空输出目录重建 32 个模块，含 [Audit81](Audit81.lean)，并用 leanchecker 逐个重放。[505 项定理检查](declarations.txt) 和 [32 个入口追踪](trace.txt) 记录公理依赖。Nero-Lean 核对 [Choice81.pooled](join.json) 与条件主定理的调用。

预先把项目、Mathlib、PNTPort 和 R74 至 R80 的依赖对象加入 `LEAN_PATH`，含 R80 的 Correct80。下列命令在本目录运行，构建目录需为空。

```bash
sha256sum -c SHA256SUMS
export BUILD="$(pwd)/build-r81"
export JOBS=3
python3 replay.py
bash check-kernel.sh
bash check-types.sh
LEAN_PATH="$BUILD:$LEAN_PATH" lean -j2 --tstack=1048576 Trace81.lean
```
