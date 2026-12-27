# R87 · 逐偶数的有符号筛估计与剩余素因子区间

**无条件主计数仍开放。** 固定 $b=349999/500000$，$G(N)=D_b(N)-3439258H_N/10^{12}$。本文各界适用于每个 $N\ge E_7(14000)$ 的偶数。目标是 $G(N)>0$，其中 $D_b$ 按不同的素数 $p$ 计数。所有数值均按 Lean 有理常数解释。

## 可以直接核查的结论

[Close87.rows](Close87.lean#L19) 继承 [R86](../../R86/Joint/README.md) 的无条件估计

$$ S(N)>66.841366575971383557 H_N,\qquad
\mathrm{rowFee}(N)<1.528057371883846143. $$

`Joint.Pooled N 1.699998` 和 `Joint.Pooled N 1.528057371883846143` 都已证明。这两个数是行费参数。主计数中的指数仍为 $0.699998$。

[Balance87.direct](Balance87.lean) 直接保留短表示的个数，并扣除实际非对角计数。借助 [C86N13](C86N13.lean) 的混合项估计，得到

$$ 0.362632359159724178 H_N < \mathrm{Balance87.thinNet}(N)+0.178G(N). $$

这里的净费用是 [B86N11.due](../../R86/Joint/B86N11.lean) 扣除同一模块的 `refund` 及 `Balance87.credit`。二者均非负。[Close87.absolute](Close87.lean#L28) 已无条件证明该净费用加上 `receipts` 至多为 $1.338598H_N$。因此现有上界和充分上界的系数相差 $0.975965640840275822$。这是两条界的差，实际净费用仍需控制。

## 更小的剩余集合

[Panel87.signed](Panel87.lean#L23) 将 [C86N02](C86N02.lean) 的逐行有符号恒等式接入直接估计，消去 $b_{\rm side}=0,u=1$ 的一组行。这里 $b_{\rm side}$ 指 `Base60.b`，$u$ 指 `A81N07.u`。对剩余费用扣除 `Panel87.credit` 后，可用额度为 $0.309268195754724178H_N$。

接着按集合差移除下列行。各项上界施加于原有子集，每次只移除仍在集合内的行。证明用到了这些行的费用非负，无须假定子集两两不交。

| 被处理的部分 | 上界除以 $H_N$ | 证明 |
| --- | ---: | --- |
| 两个较小因子的对数尺度之和至多为 0.45 的指定三因子行 | 0.0125428218864 | [C86N05.sweep](C86N05.lean) |
| 四因子中费用至少 0.17615 的指定行 | 0.00994 | [C86N04.peak_bound](C86N04.lean) |
| 首素因子落在 $[0.16675,0.16935)$ 的指定行 | 0.010242614 | [C86N01.first_paid](C86N01.lean) |
| 全部素因子尺度至少 0.2945 的零侧带行 | 0.055723 | [C86N10.closed_slice](C86N10.lean) |

[Panel87.shape](Panel87.lean#L65) 确定了余行的必要条件。设 $m=N-p$，素因子尺度为 $\log q/\log N$。所有余行均满足 $u=0$，且属于以下两类之一。

- $b_{\rm side}=0$ 时，$m$ 有三个素因子，最小者的尺度在 $[0.16935,0.2945)$ 内，所有尺度都小于 $0.55$。
- $b_{\rm side}=1$ 时，$m$ 有三个或四个素因子。四因子的费用严格小于 $0.17615$。

[Close87.budget](Close87.lean#L33) 和 [Close87.density](Close87.lean#L38) 给出两个可以单独使用的充分条件。任一条件对每个达到阈值的偶数成立，就能推出目标计数。

1. `Close87.net N ≤ 0.220819759868324178 * H N`。
2. `((Panel87.remaining N).card : ℝ) ≤ 1.24056044869845 * H N`。

**上面两个全称界均未证明。** [Close87.printed](Close87.lean#L81) 与 [Close87.public_point](Close87.lean#L84) 保留 `Remaining` 前提。[类型负测](type-test.txt) 验证 Lean 会拒绝把条件定理直接赋给无条件计数命题。标准公理清单只描述证明项使用的公理。

## 与文章分项误差的关系

[Price87.upper](Article/Price87.lean) 将 R86 的非对角界写成 `Pricing.Upper N 0.488341416459300`。[Price87.separate](Article/Price87.lean) 证明，按 $8.001617521/2$ 乘上外层乘积区域规模及 $C_N/\log N$ 计算的固定主项，若要落入该分项的误差预算，则必须有 $e_b\ge0.488341416458941$。在另外两项误差非负时，这条固定定价无法满足 `Joint.from_groups` 的总预算 $1/25000$。该界限制的是这里采用的定价方式。对实际非对角计数没有据此给出下界。

## 复现

20 路任务各提交一个 C86N 模块，另有 4 个合并模块和独立的文章接口。Lean 4.36.0，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。Mathlib 配置 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。复用预建上游，未独立核对 Mathlib 缓存的 Git HEAD。核对了[清单](upstream.tsv)中 506 个公开 Git blob 及 24 个 R74 支持文件。

DistriLake 0.2.0 单节点重建 24 个研究模块。另在空目录复编含 [Audit87](Audit87.lean) 的 25 个模块，并用 leanchecker 逐一重放。见 [535 项公理检查](declarations.txt)和 [15 个入口追踪](trace.txt)。Nero-Lean 核对 [Close87.rows](join.json) 及 Close87.printed 的接口。文章接口模块单独复编、内核重放并检查[另外 6 项声明](Article/declarations.txt)。

先把原项目 Article169、PNTPort、Mathlib 与至 R86 为止的上游对象目录用绝对路径加入 LEAN_PATH。以下命令在本目录运行，构建目录需为空。

```bash
sha256sum -c SHA256SUMS
export BUILD="$(pwd)/build-r87"
export JOBS=3
python3 replay.py
bash check-kernel.sh
bash check-types.sh
LEAN_PATH="$BUILD:$LEAN_PATH" lean -j2 --tstack=1048576 Trace87.lean
bash Article/check.sh
```
