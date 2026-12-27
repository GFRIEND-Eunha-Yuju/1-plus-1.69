# TailNetCorrect / Reserve70 / Tail70 常数审计 R72

审计日期 2026-12-27。审计对象是 R71 发布树中的 `Tail70Base.lean`、`Tail70.lean`、`Reserve70.lean` 与 `RationalLedger71.lean`。审计没有改写 R71 文件，只新增本 R72 审计工件。

## 可复现环境

- Lean 4.36.0
- Lean commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- 脚本 `reproduce_tail_constant_audit.sh`
- 有理数证明 `TailConstantAudit72.lean`

脚本会重新执行源码 grep、SHA-256 记录和 Lean 编译。Lean 文件中的十进制字面量全部在 ℚ 上核验，关键等式使用 `norm_num`。

## 结论

### 1. Tail70 的十六个 gain 系数没有十倍错误

`Tail70Base.gain` 的整数系数按 10^7 缩放后与 `Tail70.moments` 的十六个十进制系数逐项相等。第十三项是

~~~text
21712685 / 10^7 = 2.1712685
~~~

符号也逐项一致。前六项为正，后十项为负。

### 2. R71 的 `Tail70` 已修正，第十三项与旧副本不一致

R71 `Tail70.lean:135` 是 `2.1712685`，与 `Tail70Base.lean:52` 一致。

旧 `dlraid70/Tail70.lean:135` 仍是 `0.21712685`。它是 stale copy，不能与 R71 发布文件混用。

### 3. Reserve70 的三项缩放和方向正确

`Tail70Base.hold` 的整数值

~~~text
11384540, 12798297, 39622642
~~~

除以 10^7 后正好得到 `Reserve70.reserve` 的

~~~text
1.1384540, 1.2798297, 3.9622642
~~~

`Reserve70.exact` 把 reserve 表达为正的 hold 贡献，`Tail70.moments` 也以 `+ reserve N` 放入左侧。没有发现 reserve 的符号反向。

R66 旧 reserve 的三项是 `1.1823903`、`1.2578616`、`3.9622642`。在当前 row-density ledger 下

~~~text
oldReserve = 0.241229214935212043454
newReserve = 0.237295752367260441410
oldReserve - newReserve = 0.003933462567951602044 > 0
~~~

所以采用 Reserve70 后，净账本确实减少这一项。这个方向与公式 `+ newReserve` 一致。

### 4. R71 `RationalLedger71` 的标签和十倍检查仍有错误

`RationalLedger71.lean:32` 的 `correctMixedCharge` 使用了

~~~text
0.21712685 * 0.027059116485093
~~~

源码 `Tail70Base.gain:52` 与 R71 `Tail70:135` 要求的系数是 `2.1712685`。因此该项少了十倍。

`RationalLedger71.lean:40` 的 `copiedMixedCharge` 反而使用了 `2.1712685`，数值上对应源码。两个标签实际反置。

Lean ℚ 精确结果是

~~~text
mixedSource       = 1.5827255675736905383072
mixedOldLabel     = 1.52984822103796870288375
差值              = 0.05287734653572183542345
~~~

这里的 `mixedSource` 使用源码系数 `2.1712685`，`mixedOldLabel` 使用错误的 `0.21712685`。

### 5. tailNet 和 final 的正确数值

按源码系数计算，Lean ℚ 得到

~~~text
tailNetSource = 8.0534051945169140581821446
finalSource   = 63.5644980929409120861821446
~~~

R71 当前名为 `tailNetCorrect`、`finalCorrect` 的定义得到的是

~~~text
R71-labeled finalCorrect = 63.6173754394766339216055946
~~~

它实际使用了错误的 `0.21712685`。因此上一版账本把目标缺口写成 `0.1290598304039801939`，数值上不成立。

目标系数是

~~~text
63.7464352698806141154997614285714
~~~

使用源码系数后的精确差额是

~~~text
0.1819371769397020293176168285714
~~~

上一版错误标签产生的差额是

~~~text
0.1290598304039801938941668286
~~~

两者之差正好是错误十倍项造成的

~~~text
0.05287734653572183542345
~~~

### 6. 其余符号方向

`Tail70.moments` 的结构是正的六个主矩，负的十个扣除项，再加正的 reserve。`tailNet` 采用 `+ tailBase + newReserve - mixedSource - 5.2213660 * ... - 16.7501726 * ...`，`final` 采用 `+ 55.756884337294 - (6.5195513 + 5.3207547) * 0.020758875562`。Lean 已核验符号向量一致。

`R71A10` 的正式上界系数是 `0.0207588755618`，账本使用的 `0.020758875562` 更大，Lean 已证明该取整方向安全。

## 常数来源完整性备注

以下来源已在 Lean 源码中直接找到。

- `0.213078564641308302` 来自 `R70A08.anchor`。
- `0.28461935413932` 与 `0.25003797069841` 来自 `R66A08.pair01` 与 `R66A08.pair02`。
- `0.09379994996`、`0.06838314748`、`0.16202848347` 出现在 `R66A19.feasible` 的 mass 条件中。
- `5.3207549` 在 `R66A08` 的原始价格说明中出现。
- `0.324675635938` 来自 `R71A10.explicit_sharp` 的三阶上界，`0.001956225477` 来自 `Quartic70` 的四阶上界，`55.756884337294` 来自 `R70A12.root_singles`。

`4.9861635`、`5.4753144`、`10.6415096`、`0.5660375`、`0.9666669` 在当前可审计树中直接出现于旧数值脚本和 R71 ledger，grep 没有找到对应的当前 Lean 定理字面量。它们没有在本次审计中被判定为十倍错误，但它们的正式来源链仍应补成 Lean 声明，才能把整个 `tailBase` 从数值账本提升为源码闭合。

## 审计判定

- `Tail70Base` 与 R71 `Tail70` 系数配对：PASS
- `Reserve70` 缩放与符号：PASS
- R71 `RationalLedger71` 的 `correctMixedCharge` 标签：FAIL
- 当前 `tailNetCorrect` 数值：FAIL，原因是使用了十倍抄写值
- 其余已检查的符号方向：PASS
- `1+1.699998` 完整闭合：本报告不作此声明，解析估计和最终 assembly 仍未完成
