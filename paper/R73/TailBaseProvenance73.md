# RationalLedger71 五个 `tailBase` 常数独立来源复核

审计时间为 2026-12-27。目标是复核 `RationalLedger71.tailBase` 中的

```text
4.9861635  5.4753144  10.6415096  0.5660375  0.9666669
```

是否有当前源码中的正式来源定理。小数均按 Lean 的精确有理数语义处理。本文把常数来源、算术恒等式和完整 `tailBase` 的解析桥接分开。

## 结论

五个费率常数在常数层面均有正式 Lean 来源。来源链是

```text
R64A01.tariff_counts
  -> R64A01.price
  -> R66A08.exact_net
```

`R64A01.tariff_counts` 对整数系数作了逐列表证明，`R64A01.price` 在实数公式中使用了对应的小数，证明体通过 `tariff_counts`、`push_cast` 和 `ring` 完成。`R66A08.exact_net` 在第 506 行显式重写 `R64A01.price`。

因此，下面五个数字不应再标记为“没有 source theorem 的文字常数”。

仍然存在一个更高层的缺口。`R71/RationalLedger71.lean` 第 44--56 行把五个费率和五个标量密度直接写入 `tailBase`，但当前没有发现一个 theorem 将这五个标量密度逐项识别为 `R64A01.price` 中的 `cross`/`diag` 或相应的渐近量。新建的有理数审计只证明了系数一致和账本算术一致，没有填补这条解析桥接。

## 逐项来源

| `tailBase` 常数 | `R64A01.tariff_counts` 的整数系数 | 精确换算 | `R64A01.price` | 结果 |
|---|---:|---:|---:|---|
| `4.9861635` | `49861635`，第 31 行 | `49861635 / 10^7` | 第 48 行 | 常数来源已闭合 |
| `5.4753144` | `54753144`，第 32 行 | `54753144 / 10^7` | 第 48 行 | 常数来源已闭合 |
| `10.6415096` | `106415096`，第 33 行 | `106415096 / 10^7` | 第 49 行 | 常数来源已闭合 |
| `0.5660375` | `5660375`，第 34 行 | `5660375 / 10^7` | 第 49 行 | 常数来源已闭合 |
| `0.9666669` | `9666669`，第 35 行 | `9666669 / 10^7` | 第 49 行 | 常数来源已闭合 |

独立的重复路径在 `R64A10.lean` 第 161--182 行。其 `splitTariff` 给出相同的整数系数，`weighted` 给出相同的五个小数。

`R66A08.lean` 第 499--505 行的 `exact_net` 使用净系数，第 506 行为

```lean
rw [R64A01.price hn]
```

这证明了下游正式定理确实消费了 `R64A01.price`，而不是只复制了五个数字。

## Lean `ℚ` 精确恒等式

文件 `TailBaseProvenance73.lean` 使用 Lean 4.36.0 和 Mathlib pin 编译通过，所有恒等式由 `norm_num` 验证。

系数恒等式为

```text
4.9861635  = 49861635  / 10000000
5.4753144  = 54753144  / 10000000
10.6415096 = 106415096 / 10000000
0.5660375  = 5660375  / 10000000
0.9666669  = 9666669  / 10000000
```

脚本中出现的差值也逐项成立

```text
15.4539938 - 10.4678303 = 4.9861635
15.5507861 - 10.0754717 = 5.4753144
20.7169813 - 10.0754717 = 10.6415096
9.8490564 - 9.2830189 = 0.5660375
9.4572329 - 8.4905660 = 0.9666669
```

这些差值是算术恒等式。它们单独不能替代 `R64A01.tariff_counts` 或 `R64A01.price`。

## 五项加权账本的精确值

按 `RationalLedger71.tailBase` 使用的五个密度，五个扣费项分别为

| 项 | Lean 精确值 | 十进制值 |
|---|---|---:|
| `4.9861635 * 0.28461935413932` | `70957931750152564941 / 50000000000000000000` | `1.41915863500305129882` |
| `5.4753144 * 0.25003797069841` | `171129562688972791263 / 125000000000000000000` | `1.369036501511782330104` |
| `10.6415096 * 0.09379994996` | `31192908374339363 / 31250000000000000` | `0.998173067978859616` |
| `0.5660375 * 0.16202848347` | `733713581697201 / 8000000000000000` | `0.091714197712150125` |
| `0.9666669 * 0.06838314748` | `16525931296683603 / 250000000000000000` | `0.066103725186734412` |

五项总扣费为

```text
986046531848144445481 / 250000000000000000000
= 3.944186127392577781924
```

按当前账本所有六个 gross 项和六个扣费项重算，得到

```text
RationalLedger71.tailBase
  = 55634262253113313966396723 / 5000000000000000000000000
  = 11.1268524506226627932793446...
```

该值与当前 `R71/RationalLedger71.lean:123-125` 的 `tail_base_value` 一致。这里得到的是有限有理数算术核验，不是对密度输入的解析证明。

## 搜索结果分类

### 当前 Lean 源码

五个数字出现在以下正式源码位置

- `release/paper/R64/R64A01.lean:28-35` 的 `tariff_counts`
- `release/paper/R64/R64A01.lean:45-57` 的 `price`
- `release/paper/R64/R64A10.lean:161-189` 的重复 `splitTariff`/`weighted`
- `release/paper/R66/R66A08.lean:499-506` 的 `exact_net` 下游重写
- `release/paper/R71/RationalLedger71.lean:51-56` 的账本直接表达式

`R64A01.lean`、`R64A10.lean` 和 `R66A08.lean` 的禁用标记扫描没有发现 `sorry` 或 `admit`。源码中存在的 `#print axioms` 文本是审计命令，不是 axiom 声明。

### 数值脚本

以下文件直接保存了同一组数字

- `constanttail70.py:8`
- `tmp/R66A09constants.py:9-12`
- `tmp/R66A10_gen.py:230-234`
- `tmp/R66A10_pre.py:228-232`

脚本只作为交叉来源和复现材料。它们没有被当作 Lean proof term。

### 论文文件

在当前 `work66` 树中检索与目标相关的 `.tex`、`.pdf` 和 `.bib` 文件，没有发现包含这五个数字的独立论文文件。`release/paper` 在此审计中指 Lean 源码目录。外部论文若没有同步到该树，不能从本地搜索结果推断其正式审稿状态或把它作为本次来源定理。

## 精确缺口报告

### 已关闭的缺口

```text
G-coeff-01  4.9861635  <- 49861635 / 10^7  <- R64A01.tariff_counts
G-coeff-02  5.4753144  <- 54753144 / 10^7  <- R64A01.tariff_counts
G-coeff-03  10.6415096 <- 106415096 / 10^7 <- R64A01.tariff_counts
G-coeff-04  0.5660375  <- 5660375 / 10^7  <- R64A01.tariff_counts
G-coeff-05  0.9666669  <- 9666669 / 10^7  <- R64A01.tariff_counts
```

### 仍开放的缺口

```text
G-tailBase-bridge
```

需要一个真正的 Lean theorem，说明 `R71.tailBase` 中的五个密度标量如何从已证明的 `cross`/`diag` 公式、极限定理或明确的数值上下界得到，并说明采用这些密度时误差方向和阈值。当前 `RationalLedger71.tail_base_value` 只展开小数并调用 `norm_num`，它证明的是账本内部的有理数恒等式。

在这个桥接定理出现以前，以下表述仍然过强

```text
“tailBase 的五个密度项已经由 R64 的函数级定理完整推出。”
```

目前可以安全表述为

```text
“tailBase 的五个费率有 R64 的正式来源定理，账本算术已由 Lean ℚ 复核。密度输入到函数级估计的解析桥接仍待形式化。”
```

## 复现信息

远端复现根目录

```text
/data1/home/zhuty/results/proof_remote/lab3/gb170_01a2683d_r52/work66
```

审计文件

```text
results/tailbase_provenance73/TailBaseProvenance73.lean
results/tailbase_provenance73/TailBaseProvenance73.build.log
```

编译命令

```bash
cd /data1/home/zhuty/results/proof_remote/lab3/gb170_01a2683d_r52/work66/release/paper
source /data1/home/zhuty/results/proof_remote/lab3/gb170_01a2683d_r44/scripts/env
export PATH=/data1/home/zhuty/results/kr59_gfriend_20261204_2303/cache/toolchain/bin:$PATH
lake env lean /data1/home/zhuty/results/proof_remote/lab3/gb170_01a2683d_r52/work66/results/tailbase_provenance73/TailBaseProvenance73.lean
```

结果为 `RC=0`。

关键 SHA-256

```text
TailBaseProvenance73.lean  3a7268a05107846b1bdb7204654a7746adc76241e86b2640750956bbda7e512f
R64A01.lean               56a9109443bed9721be3694ce7ca42db1ea1032c63726d37bae5349d6b0a54d2
R64A10.lean               d4921ebb124edae875b78e276d50f455ee4fcd25df65b6b3ed7125b50f4701f8
R66A08.lean               319fa4b948186395635586105b3b2e47a14bd1fa6383cb1304dbc9d5c0d2fa66
RationalLedger71.lean     f6bb46457e89b01ba850b7f905bd99c775d3df4fed83888bf4c6576065656671
```

## Fresh-build 边界

本次独立算术文件的 fresh build 已通过，结果为 `RC=0`。对当前隔离树中的 `R64A01.lean` 做单文件直接编译时，Lean 报告

```text
object file '.../release/paper/Route60/Pool60.olean'
of module Route60.Pool60 does not exist
```

因此本报告确认的是当前源码中存在 `tariff_counts` 和 `price` 的证明体、它们的精确系数匹配以及 `R66A08.exact_net` 的源码依赖关系。报告没有声称在这次运行中重新构建了 `R64A01` 的完整依赖闭包。失败日志保存在 `R64A01.direct.log`。
