# R66 与 R67 的逐偶数下界

**无条件的 1+1.699998 仍开放。** 本目录证明了两个正下界，并保留了从这些下界到计数定理还需控制的项。最新的两个无条件入口为 [Strong66.eventual](Strong66.lean#L57) 和 [Recovery67.eventual](Recovery67.lean#L105)。二者都对每个充分大的偶数成立，未指定起点。证明没有引入 GRH、Elliott–Halberstam 假设或外部论文主定理。

[原文计数目标](../Article169/Signed.lean#L17) 要求每个偶数 $N\ge E_7(14000)$ 满足 $D_{0.699998}(N)>3439258\,H_N/10^{12}$。这里 $D$ 数符合条件的素数 $p$，定义见 [Basic.lean](../Article169/Basic.lean)。[Finish67.printed_integer](Finish67.lean#L106) 的结论使用整数幂 $r^{500000}\le q^{349999}$。它保留参数 `h : Finish67.Printed`。

## 完整筛和

记 $S_N$ 为 `sumAP N (small N ordinary) (Joint.combined N)`，$T_N$ 为 `Third58.refund N`，$E_N$ 为 `Charge55.totalErr N`。对每个超过或达到印刷阈值的偶数，[Strong66.raw](Strong66.lean#L31) 证明

$$
S_N>63.549675117916 H_N+232.190749692\,H_N/\log N
    +5.3207547 T_N-447.9181236 E_N.
$$

对所有充分大的偶数可吸收分布误差，保留两项正向修正。下表把这两项省去后比较同一筛和。[Joint.Pooled](../Article169/Joint.lean#L91) 的参数 $e$ 决定下界 $(R-18e)H_N$，其数值与余因子指数 $b$ 分开计算。

| 证明 | $S_N/H_N$ 严格下界 | $e$ |
|---|---:|---:|
| [R64](../R64/Pool64.lean) | 62.147104524651 | 1.788849708069 |
| [混合三元项](Pool66.lean) | 62.495148186998 | 1.769513949050 |
| [按前缀代价限制尾部](Peak66.lean) | 63.320100271941 | 1.723683277664 |
| [保留三行实际观测](Strong66.lean) | 63.549675117915 | 1.710929119554 |

[有限分类](Tail66Base.lean) 对前缀长度 0 至 11 分别作内核判定。对给定前缀，只有总成本容许的尾部单项与二元项参与判定。[Tail66.point](Tail66.lean) 在扣除三行保留量后给出逐点不等式。[Reserve66](Reserve66.lean) 把保留量原样换回实际观测值。三行合计贡献至少 $0.2407337651566 H_N-9 E_N$。重新分配三元项代价后，相对于 Peak66 的净提升为 $0.229574845974 H_N$。两次提升不能累加。

| 键 | 充分大时实际观测量除以 $H_N$ 的严格下界 | 证明与限制 |
|---|---:|---|
| [0,4] | 0.11932894069077 | [逐项估计](R66A04.lean) 和 [直接下筛的窗口限制](R66A04.lean#L691) |
| [2,4] | 0.059295750065 | [该行专用的分布误差](R66A05.lean) 和 [任意子族的直接筛限制](Barrier67.lean#L172) |
| [4,6] | 0.0063232876 | [直接下筛的子集限制](R66A06.lean#L871) |

这些行已有正下界，各自的旧预算目标仍然更高。对 [2,4] 行，当每个所选乘积与对应半径之积至多为 $N^{0.4999}$ 时，即使将负贡献截为零，完整直接主项至多为 $0.067067706 H_N$。任意子族也比原行目标至少少 $0.02274339 H_N$。这三处限制都只适用于对应的直接下筛主项。[R66A07](R66A07.lean#L879) 还处理了九个细行与两个合并行的带符号总亏损。没有把这组重叠估计再次加到 Strong66。

## 从首档三元项回收候选

对首档的三个互异素数，模数至多为 $N^{0.315}$。选择共同水平 $N^{0.184899}$，两者乘积至多为 $N^{0.499899}$。[Triple67.triples](Triple67.lean#L93) 给出第三二项矩下界 $0.0027949 H_N-3E_N$，对角项通过三阶基本对称多项式恒等式处理。

[Recovery67](Recovery67.lean#L69) 证明每个有 $k$ 个首档命中的干净补数至少可以回收 $0.6\binom{k}{3}$。这里 $k\le11$，删去的每个例外最多损失 165 个三元组。充分大时，正权候选数的下界从 [0.604024235911908](R66A11.lean) 提至 **0.605701175911907** 倍 $H_N$。正权集合仍含有三因子和四因子补数。

[Finish67.raw](Finish67.lean#L24) 直接计数只有一个首档命中且素因子数小于 3 的补数。记 $C_N$ 为第 3、4 秩实际归一化权重之和减去这两秩以外的非负余量。对印刷阈值以上的偶数有

$$
\#\mathrm{short}(N)>0.605701175911909 H_N-196.8 E_N-C_N.
$$

由于 [Band59.lower_count](../Route59/Band59.lean) 给出 $\#\mathrm{short}(N)\le D_b(N)$，只需证明 $C_N+196.8 E_N\le0.605697736653909 H_N$。目前缺少这个上界，尚不能从候选数推出存在合格表示。

## 计数证明还差什么

[Finish67.Sufficient](Finish67.lean#L84) 给出三种可按偶数分别选用的充分条件。

1. 证明上一节的 $C_N$ 上界。
2. 对 [Peak66.pending](Peak66.lean) 定义的净支出，证明 $\mathrm{pending}(N)+447.9181236 E_N\le63.549613211253 H_N$。这足以推出 [Ledger65.Paid](../R65/Ledger65.lean#L73)。[独立上筛](Strong66.lean#L105) 在保留指定回收项时只给出 $185.18223946793 H_N+769 E_N$ 的上界。两者相减得到一种充分回收量，并未确定真实净支出的大小。
3. 证明 [Explicit64.Cut](../R64/Explicit64.lean) 和 [Finish67.Relief](Finish67.lean#L64) 中任一付款条件。这里只能在充分大时自动得到所用的分布误差界。

选项还包括 [四阶加权估计](R66A12.lean)、[三阶投影](R66A13.lean)、[单锚点剩余支出](R66A14.lean) 和 [高低秩分摊](R66A15.lean)。对 [三阶](R66A19.lean#L499) 与 [七阶](R66A20.lean) 的限制结论仅涉及选定的矩约束。它们没有排除更强的素数估计。

## 核验与复现

Lean 4.36.0，编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`，Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。两台 Linux 主机核对了 62 个源文件及 [495 条公理记录](declarations.txt)。[Audit66](Audit66.lean) 检查 473 条，[Audit67](Audit67.lean) 检查 22 条。所列公理均属于 `propext`、`Classical.choice`、`Quot.sound`。公理清单不显示定理的显式参数。

配置已有的 Article169、Route52 至 Route60、BV 和 Mathlib 上游模块后，在仓库根目录执行以下命令。第一条检查记录，第二条在空目录中按依赖重编 R64 至 R67 的 93 个模块并比对公理输出。旧 Track G 的接口单独存放。

```sh
python3 -B paper/R66/replay.py
python3 -B paper/R66/replay.py --build /path/to/new-build-dir --jobs 6
```

Nero-Lean 检查了 [筛和参数](contracts/JoinSieve.json)、[逐偶数不等式](contracts/JoinRaw.json) 与 [条件计数接口](contracts/JoinConditional.json) 的类型和下游调用。DistriLake 0.2.0 在单节点上调度 57 个 R66 模块，再对 R67 的 5 个模块增量编译。另一台主机独立编译并比对相同文件。上述核验复用了已编译的上游库。
