# R78 在对数个节点上定位联合筛误差

对每个达到原文阈值的偶数，若联合筛条件失败，[locate](Nodes78.lean#L228-L233) 保证存在一个网格节点，实际的算术级数误差和超过 `N/(50 log N)`。这条推论无条件成立。尚未排除这样的节点。

令 `L = log N`，记

```text
A(m) = ∑_{1 ≤ q ≤ N^0.4999, gcd(q,N)=1} |ψ(m;q,N) − m/φ(q)|
m(k) = min(N−2, floor((k √N / (4096 L))²))
k = 0, …, floor(4096 L)+1.
```

末节点恰为 `N−2`。这里的误差在每个模数取绝对值之后求和，沿用 [R78 的网格](../Joint/A78N12.lean#L386-L389)。[of_nodes](Nodes78.lean#L235-L241) 说明只要每个节点满足 `A(m(k)) ≤ N/(50 L)`，就可推出 `Joint.Pooled N 1.699998`。

## 较宽的内部节点条件

[pooled](Nodes78.lean#L154-L158) 和 [positive](Nodes78.lean#L192-L198) 实际只需以下两项。

* 对上述所有节点，`A(m(k)) ≤ 0.0004 N / (1 + log(1000000 L))`。
* 在末端，`A(N−2) ≤ 0.02 N / L`。

[调和权重](Nodes78.lean#L31-L72) 至多为 `1 + log(1000000 L)`。用相邻节点及两点间的长度控制中间误差，得到 [harmonic](Nodes78.lean#L109-L127) 的上界 `0.001432853515625 N`。再合并末端误差和前段估计，得到

```text
Charge55.totalErr N ≤ 0.03248 H(N)
Budget64.S N > 63.74870576230544190588 H(N) > 0
Joint.Pooled N 1.699998
Budget64.rowFee N ≤ 1.699998
```

[eventual](Nodes78.lean#L188-L190) 已无条件证明这两项对充分大整数成立，所用的分布定理未给出所需的显式起点。上面的节点条件是一条独立的充分条件，无须同时给出 [旧网格残差界](../Joint/Effective78.lean)。要覆盖从 `E 7 14000` 起的每个偶数，仍需有效的分布估计。即使筛误差满足预算，[原文计数下界](../Joint/Close78.lean#L25-L56) 仍需控制其余成本。

## 复核

依赖同一分支的 [R78 联合筛模块](../Joint/README.md)。用 Lean 4.36.0 和已准备的上游对象编译，运行 leanchecker 并核对 [15 个定理的公理](declarations.txt) 与 [5 个入口的依赖](trace.txt)。Nero-Lean 的 [调用说明](join.json) 保留两个分布条件。

在本目录运行以下命令，预先将 R78 及上游对象加入 `LEAN_PATH`。

```bash
sha256sum -c SHA256SUMS
mkdir build-nodes
export LEAN_PATH="$PWD/build-nodes:$LEAN_PATH"
lean -j3 --tstack=1048576 -DautoImplicit=false -DrelaxedAutoImplicit=false -R . -o build-nodes/Nodes78.olean Nodes78.lean > build-nodes/declarations.txt
diff -u declarations.txt build-nodes/declarations.txt
(cd build-nodes && leanchecker -v Nodes78)
lean -j2 --tstack=1048576 TraceNodes.lean
```
