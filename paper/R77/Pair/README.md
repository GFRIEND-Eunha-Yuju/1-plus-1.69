# R77 补充结果 · 排除正权余项中的五因子情形

**已证明三、四因子的限制，文章计数下界仍有条件。** 本目录依赖 [R77 联合筛](../Joint/README.md)。两条路线可以逐个偶数选择。它们的计数下界不能相加。

## 新的定价

对没有第 0 个标签的补数，取第 1、2 个标签的计数 `x,y`。在原来的带符号权 `w = score + 0.175 x + 0.16 y` 上扣去如下费用。每一项都按无序选择的次数计算。

| 所选标签 | 每组费用 |
| --- | ---: |
| 11 | 0.0555 |
| 12 | 0.0405 |
| 22 | 0.0255 |
| 111 | 0.0115 |
| 112 | 0.0415 |
| 122 | 0.0715 |
| 222 | 0.1015 |

当 `x+y ≥ 3` 时费用至少为 `0.178`，覆盖原权上限。当 `x+y ≤ 2` 且补数有至少五个素因子时，原权严格小于 `−0.2945 + 0.175 x + 0.16 y`，二元费用已经足够。局部有限表见 [table](Pair77.lean#L19-L26)。从局部表推到逐偶数结论的证明见 [labels](Pair77.lean#L33-L58) 和 [geometry](Pair77.lean#L67-L96)。

剩余正权集合 `Pair77.rows N` 中的每个 `p` 都是素数。`N−p` 无平方因子，恰有三个或四个素因子，各自的对数尺度至少为 `0.105`。第 1、2 个标签合计至多两次，第 3 至 7 个合计至多一次。[disjoint](Pair77.lean#L202) 证明它们与目标表示互斥。

## 费用与计数

写 `E₀ = Charge55.totalErr N`。对达到文章阈值的每个偶数，[upper](Pair77.lean#L109-L123) 证明

```text
spent ≤ 0.024419457952541 H + 1.0425 E₀.
```

[separate](Pair77.lean#L143-L151) 的恒等式为 `Unified77.expense + rebate = charge + spent`。`rebate` 包含待估集合以外的开支和超过实际正权的部分，且非负。[charge_cap](Pair77.lean#L162-L168) 还保留了逐项的标签费用。

这一路线把短区间的截点从 `0.22808` 改成 `0.222`，以换取更窄的正权集合。[剩余费用](Pair77.lean#L170-L185) 为

```text
cost = rest + (500/89) (charge − rebate).
```

[逐偶数估计](Pair77.lean#L187-L193) 保留了非对角项和显式误差。对充分大偶数，[eventual](Pair77.lean#L195-L200) 无条件给出

```text
D > 0.02210961691940945 H + 5.963748024437799 H / log N − cost + A77N09.gain N.
```

`cost` 的上界仍待证明。正的主项系数本身不足以推出 `D > 0`。由于截点和剩余费用都变了，这里的主系数和 [Strip77](../Joint/Strip77.lean) 的主系数不能单独比较。

[printed](Pair77.lean#L212-L222) 保留 `∀ N, Even N → threshold ≤ N → Close77.Remaining N ∨ Pair77.bound N`。原有四个充分条件之外，新增加的选择是

```text
cost + OffDiagonal.count + 48.185 E₀
  ≤ 5.27554458634677876 H + 5.963748024437799 H / log N.
```

尚未证明这个析取命题。直接把 `Pair77.printed` 赋给 `Statement312` 的反向类型测试按预期失败。

## 复核

沿用 [上游版本与依赖说明](../Joint/README.md)。Lean 4.36.0，项目配置指定 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，复用上游对象。Nero-Lean 核验了 [条件调用](join.json)。本目录从空输出目录重编译并用 leanchecker 重放两个模块，检查 [16 项定理](declarations.txt) 和 [5 个入口](trace.txt)。

请将上一目录中编译的 R77 对象目录及其全部上游加入 `LEAN_PATH`，然后在本目录执行以下命令。`BUILD` 须为新的空目录。

```bash
sha256sum -c SHA256SUMS
export BUILD="$(pwd)/build-pair77"
export JOBS=2
python3 replay.py
bash check-kernel.sh
LEAN_PATH="$BUILD:$LEAN_PATH" lean -j2 --tstack=1048576 TracePair77.lean
```
