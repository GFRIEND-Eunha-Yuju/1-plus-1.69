# 显式计数与全偶数界

**1+1.699998 的无条件主定理仍开放。** [R66 至 R69](R66/README.md) 对每个充分大的偶数证明完整筛和大于 63.549675117915 Hₙ，正权候选数大于 0.608264787976764 Hₙ。Joint.Pooled 的筛误差参数为 1.710929119554。正权候选仍可能有三、四因子补数。[逐偶数计数下界](R66/Coupled69.lean#L108) 保留联合误差项，[原文计数定理](R66/Coupled69.lean#L133) 仍需证明每个达到阈值的偶数满足 Sufficient69。

[原文与补充材料](https://zenodo.org/records/24739367)由 Zihao Guo、Nero Ziyu Li、Zhengwang Luo、Zihao Shen 和 Ziang Yan 提供。本目录给出可单独编译的 Lean 4 计数推导、有限证书与仍缺的解析估计。**没有证明无条件版定理 3.12 或 4.1。** 论文和补充材料用于定义目标、提取有理数和检查计算，不把待证明的解析结论登记为公理。

[逐行预算与两项路线反证](BARRIER.md) · [0.4999 分布与模型复核](WIDER.md) · [统一截断的正下界和变截断误差](THIN.md) · [高窗扣除与二次筛的限制](CUT.md) · [合并筛和的双向误差](NET.md) · [前一版主项和净损失](MOMENT.md) · [有限筛与三组剩余估计](SIEVE.md) · [逐行目标](rows.tsv) · [最终声明](Article169.lean) · [原文命题与剩余输入](OPEN.md) · [公理与依赖审计](verification/Audit.txt) · [旧条件路线的证明源码](article73/Article73.lean)

## 结论与证据

|内容|当前 Lean 证据|
|---|---|
|§1 计数|[定义](Article169/Basic.lean)、[素因子分拆](Article169/P01.lean)、[表示等价](Article169/P02.lean)。每个符合条件的素数 p 只计一次。|
|主项与实际筛和|[Reserve51.common_lower](Article169/Reserve51.lean#L45) 给出统一截断时的主项下界。[Diagonal51.approximation](Article169/Diagonal51.lean) 对变截断保留有符号的素数分布误差。|
|角域与排除对|[Assembly51.angle](Article169/Assembly51.lean) 将角域损失限制在三项换序和与显式误差内。[Concentration.pairs](Article169/Concentration.lean) 给出排除对上界。[J18a](Route52/J18a.lean) 将非对角计数上界降至 12.571214 Hₙ。|
|§3.12 有符号筛|[逐行四组方案](targets52.tsv) 与 [从三组输入到计数](Route52/Transfer52.lean) 已验证。[实际筛和下界](Route52/Checkpoint52.lean) 仍不足以证明正性。|
|§3.12 清理后的入口|[finite51](Article169.lean#L382) 无条件，差值可为零。[from50](Article169.lean#L414) 从上版输入推出新版条件。[count51 与 exponent51](Article169.lean#L431) 保留该条件。可选的[充分大情形](THIN.md) 仍需净余量下界。|
|逐偶数有限下界|[Joint.finite_joint](Article169/Joint.lean) 对任意自然数深度成立。对全部 191 个行权合并后，剔除例外的绝对误差至多 Hₙ/10¹⁰⁰。仍需证明解析估计，才能推出正的计数下界。|
|§3.12 合并筛|[joint_count 和 joint_exponent](Article169.lean) 保留 Joint46 参数。逐行方案 Analytic46 已经推出 Joint46。|
|§3.12 显式目标|[explicit_count](Article169.lean) 对每个偶数 N ≥ E₇(14000) 给出 D₀.₆₉₉₉₉₈(N) > (3439258/10¹²) Hₙ，参数为 HighEstimates。|
|阈值与端点|[七层十进幂塔](Article169/P20.lean)、[奇素因子与奇异级数](Article169/P10.lean)、[欧拉乘积收敛及下界](Article169/P13.lean) 已证明。[at_threshold](Article169/Threshold.lean) 从定理 3.12 的命题推出端点计数 > 2.98069·10⁻⁶ N/(log N)²。|
|有符号筛|[190 行及 8 项替换](Article169/Ledger.lean)、[权上界](Article169/Weight.lean)、[逐行汇总](Article169/Rows.lean)、[误差与计数转换](Article169/Signed.lean) 已证明相应算术或推导。|
|排除区域|[对数边界](Article169/Sector.lean) 与[低乘积部分](Article169/Truncation.lean) 给出 B ≤ highB + Hₙ/10¹⁵⁰。只对高区间保留解析估计。|
|§4.1 全偶数|[all_even](Article169/AllEven.lean) 对 N ≥ 4 保留四组输入。已证明[区间覆盖与安全余量](Article169/Cells.lean)、[1,904 格证书](Article169/CellTable.lean)、[三角权下界的数值部分](Article169/P07.lean)与[两段排除价格的上界](Article169/P16.lean)。|
|与原代码的对应|[Identity45](bridges/Identity45.lean) 核对 D、H、E 和 LiLiu。[原包地址](https://github.com/Nero-17/goldbach-below-two) 本次访问返回 404。使用保留的 e4d77937efc3876add04fae27839ea2f99710dc3 源码快照，两个文件的[实际摘要](verification/nero-files.sha256)可核对。|

系数 3439258728378/10¹⁸ 是[同一组输入下](Article169/Rows.lean)的保守下界。格点余量给出 0.0000077597283896 的条件系数。两者都没有降低 Li–Liu 指数所需的解析证明门槛。指数 1+1.699998 使用 r⁵⁰⁰⁰⁰⁰ ≤ q³⁴⁹⁹⁹⁹。1+1.9996 使用 r²⁵⁰⁰ ≤ q²⁴⁹⁹。整数幂等价见 [P17](Article169/P17.lean)。

## 从干净环境复核

在本目录运行。Lean 4.36.0 与 Mathlib 提交已分别锁在 [lean-toolchain](lean-toolchain) 和 [lakefile.toml](lakefile.toml)。需有 elan、git 和获取固定依赖的网络。构建有较大的内核整数计算，建议预留至少 24 GiB 内存。

```sh
lake update
lake exe cache get
lake build Article169
lake env lean Audit.lean
lake env lean Endpoint.lean
sha256sum -c verification/sources.sha256
```

两份独立构建记录为 [clean1](verification/clean1.txt) 和 [clean3](verification/clean3.txt)。两次均由空项目输出目录开始，按导入顺序直接调用 Lean，复用已构建的 Mathlib 依赖。336 个模块的输入清单相同。审计同时检查常量类型、证明体、归纳构造器和公理。三条标准公理的输出只说明内核依赖，定理参数另见 [Audit](Audit.lean)。可选的 [Nero 桥接](bridges/Identity45.lean) 和旧条件路线不在默认构建目标内。 [External51](External51.lean) 单独编译，复现方式见 [THIN](THIN.md)。

## 数表复现

在本目录把 Zenodo 的 `Source-and-computations.zip` 放到指定位置。下列脚本读取固定 SHA-256 的压缩包，第二步执行包内的数学核验程序并记录每格数值。Python 仅负责生成 Lean 数据。Lean 自行检查导出的有理数运算和区间覆盖。函数估计到表格输入的证明仍见 [OPEN](OPEN.md)。

```sh
mkdir -p scratch
python3 -B tools/ledger.py Source-and-computations.zip scratch/Ledger.lean
python3 -B tools/cells.py Source-and-computations.zip scratch/cells.json
python3 -B tools/cellgen.py scratch/cells.json scratch/CellTable.lean
cmp scratch/Ledger.lean Article169/Ledger.lean
cmp scratch/CellTable.lean Article169/CellTable.lean
```

- 论文 Goldbach-1.70.pdf 的 SHA-256 为 `18646820570b07c914a7bf36f9a677683c5ccdb34e4a995029f6643e6313a459`。
- 补充包的 SHA-256 为 `b988c207026a675d51b9aa0bd811f6d5a1e4de384298c2fe8b3591edb69ebea3`。
- 原始方法及数表归原作者所有。本目录不分发原文 PDF、压缩包或上游 Mathlib 对象。

## R71 analytic-estimate snapshot

The public R71 directory adds the R70/R71 local-estimate modules and their replay manifest. It records stronger checked components while explicitly retaining the open Joint.Pooled margin and final ledger gaps. It does not claim an unconditional 1+1.699998 theorem.
