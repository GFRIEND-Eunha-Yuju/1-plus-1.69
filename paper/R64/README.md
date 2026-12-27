# R64 · 逐偶数筛和与误差预算

2026-12-27，上海时间。此目录接续 [Route60](../MIXED.md)，由 Codex 与并行子任务在原有 Article169 代码上增补。**无条件的 1+1.699998、显式计数下界以及全偶数 1+1.9996 均仍开放。** 这批 Article169 证明没有采用 GRH、EH、预印本或外加解析公理。旧 Track G 的两个文件单列在文末。

## 无条件结果

[Finish64.progress](Finish64.lean) 适用于每个充分大的偶数 N。这里的量词是存在统一起点，未给出该起点和 `E 7 14000` 的大小关系。用 S 表示 [Budget64.S](Budget64.lean)，即普通截断下全部带符号权重的 `sumAP`。用 H 表示 `H N`。

| 量 | 已由 Lean 推出的估计 |
| --- | --- |
| 完整筛和 S | 大于 62.147104524651 H + 5.3207547 · Third58.refund N |
| 联合筛 | Joint.Pooled N 1.788849708069 |
| 正权候选数 | 大于 0.58940477912397 H |
| Base60.charge | 大于 0.733295504823556199231940 H |
| Shift59.shiftedNet N 0.2945 加上 (0.4725 + 100/1149) 倍的 short 数目 | 小于 1.11617067931 H |
| OffDiagonal.count | 不超过 5.253438408687352014 H |

退款项是非负的计数和。旧的 S 下界为 60.91243913292 H，旧联合筛参数为 1.85744223。参数是归一化误差，因子指数仍是 349999/500000。

[Rect64](Rect64.lean) 在第 1、2 带的三个矩形上分别计算损失，给出 0.09379994996、0.16202848347、0.06838314748 三个下界系数，每项另扣三倍 totalErr。[Pool64](Pool64.lean) 合并六组价格和三阶修正。[Candidate64](Candidate64.lean) 保留四因子候选上的未用额度，并利用 [R64A07.sieve_eq](R64A07.lean) 把三因子候选写成限制窗口的筛和。候选数中仍有不合格表示。

## 逐行预算

原表有 189 个普通标记行，另有普通和移动截断两项。不同记账方式对根行和差分行计数不同。[R64A15.ledger_cert](R64A15.lean) 直接算出保留表长度。三个合并行由其细分行支付，另外五或六个正行采用零下界。细分行误差在每次转用时均保留。

[Rows64.signed_bound](Rows64.lean) 对每个自然数 N 成立，给出

```
(R − 18 · feeR six) H ≤ S + deficit N six.
```

这里的 deficit 含两项粗筛和保留行加权误差，允许盈余抵扣短缺。下表中**每行的三个条件都待证**。任一行的三个条件在同一 N 成立时，已可推出严格计数下界。

| 路径 | 有符号亏损上界 | Joint.Groups 参数 | Pricing.Upper 参数 |
| --- | --- | --- | --- |
| standard，181 个保留行 | 0.00613 H | 0.00001 | 0.00001 |
| narrow，180 个保留行 | 0.0000026 H | 0.0000006 | 0.0000006 |

这两条路径不需要另给 Prefix54.Uniform。它们没有逐一证明被删行原有的数值目标。

## 总预算与明确的缺口

[Budget64.exact_joint](Budget64.lean) 双向消去 Joint46 中的三个实数见证。设 C 为 OffDiagonal.count，P 为 Pricing.adjusted · log(500000/349999)。每个合格 N 的剩余额度为

```
balance = 1/25000 − 10^(-98) − (R − S/H)/18 − (C/H − P).
```

原条件等价于每个达到阈值的偶数都满足 balance ≥ 10^(-98) 且 Joint.Groups N balance。排除误差允许负值。固定 er 为本轮 1.788849708069 时，必有 eb ≤ −1.788809708069 − 2·10^(-98)。这是针对这个固定 er 的必要条件，不能推广成任意方法都要达到的缺口。更强的实际 S 会直接增加可用额度。

[Finish64.Relief](Finish64.lean) 另列六个可逐 N 选择的充分条件。例如，单首档有符号和不超过 0.733293518652061199231940 H 即可使用这一分支。已证上界 1.11617067931 H 还不足以做到这一点。另一分支要求三、四因子活跃候选数之和不超过 0.58940133986597 H。

* 对充分大的偶数，只需证明最终逐偶数满足 Relief。
* 对指定阈值，[Explicit64](Explicit64.lean) 把分布估计所需参数落实到明确窗口。B 取 log(T)/(10000 log log(T))，K 取 2.302585 · E₆(14000)，T = E₇(14000)。[R64A17](R64A17.lean) 和 [R64A18](R64A18.lean) 证明了模数的覆盖和误差的吸收。窗口内的实际素数分布估计 Cut 仍待证明。
* [Finish64.printed_count 和 printed_integer](Finish64.lean) 明确接收 Printed，即从 T 起的 Cut 与 Relief。严格下界为 D > (3439258/10^12) H，整数结论为 N = p + r q，p、q 为素数，r 为 1 或素数，且 r^500000 ≤ q^349999。这两个结论均为条件定理。

## 核验范围

使用 Lean 4.36.0 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`，Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。两台 Linux 主机分别编译了 25 个证明模块及 [Audit64](Audit64.lean)，[196 条声明的公理记录](declarations.txt) 相同，只出现 propext、Classical.choice、Quot.sound 或无公理。参数和假设仍须查阅类型。

DistriLake 0.2.0 的单节点任务重编 Finish64 的 24 个项目模块和一个检查入口，共 25 个节点。Rows64 及 Audit64 在两机另行检查。Nero-Lean `18275034af1c8d8142f03514ddb24e9cce0b3839` 的 join.py 通过了 [Pool64.pooled 的下游检查](JoinPool.json)。这次复核沿用已编译的 Route60、Article169、BV 和 Mathlib 导入，没有重建全部历史依赖。

从目录所在仓库根运行下列命令。第一条仅检查清单和记录。第二条要求 LEAN_PATH 已含上述上游对象，指定一个空的外部输出目录。构建脚本直接编译 26 个模块，检查新打印的公理列表和存档是否一致。

```sh
python3 -B paper/R64/replay.py
python3 -B paper/R64/replay.py --build /path/to/empty-build-dir --jobs 4
```

## 旧 Track G 路线

[17 个分块的直接组装](legacy/G2MassAssembleNoTac.lean) 只需 MertensRSPremise 和 DusartBounds 即给出 G2Mass。[六项入口](legacy/MassRoot64.lean) 还保留 G4Stages、G2Rate、Rows、Repl46、Repl04、Repl24 及原有八个解析假设。已用历史依赖编译这两个入口。依赖的 RootFinalCond、ReplacementAssembly、MassPartG 系列来自独立的 GB170 工程，本目录未打包其完整环境。两个文件仅供对接，不在 Article169 的导入图或上述复编脚本中。

### 旧路线的源码重编记录

2026-12-27 上海时间，单独重编了 [702 个源文件](legacy/inputs.sha256)，并检查 701 条内部直接导入关系。清单使用外部 GB170 源码目录中的相对文件名，包含 340 个 Numeric 模块、340 个 MassPart 细分模块、17 个分块和 5 个组装模块。5 个组装模块为 STATEMENT、ReplacementAssembly、RootFinalCond、G2MassAssembleNoTac 和 MassRoot64。

其余直接导入为 Aggregate、FinalBinders、FinalClosure.EmptyClip3500、FinalClosure.PooledFast8、NetMassFiniteTight、PureSupport 和 ShardHelpers。此次构建复用了这些外部模块及其依赖的对象。公开仓库仅附两个新组装文件和清单，不含独立工程的完整 702 份源码。拥有对应工程时，可在该工程的平铺源码目录中用 `sha256sum -c /path/to/inputs.sha256` 核对输入，并按清单顺序编译到空输出目录，把该目录放在 LEAN_PATH 首位。

对 17 个分块、质量组装、原条件入口和六项入口逐一执行 `#print axioms`，共 [20 条记录](legacy/axioms.txt)，均仅出现三条标准公理。这里没有删除定理类型中的任何解析假设。以下命令可在配置好重编对象路径以后重放声明审计，其中 `records` 指向本目录下的声明记录。

```sh
records=/path/to/legacy/axioms.txt
{
  echo 'import MassRoot64'
  echo 'set_option maxRecDepth 120000'
  echo 'set_option maxHeartbeats 30000000'
  awk -F"'" '{print "#print axioms " $2}' "$records"
} | lean --stdin
```
