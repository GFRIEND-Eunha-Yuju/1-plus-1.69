# A 144-cell bound for the first-band third moment

[Triples74.explicit_tight](Triples74.lean#L28) proves the following inequality for every even integer above the project threshold. It needs no uniform error hypothesis.

```lean
open Article169
example {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    Base58.triples N ≤
      0.020758821427014538269406886381453619352474368 * H N +
        3 * Charge55.totalErr N :=
  Triples74.explicit_tight hn he
```

[Triples74.uniform](Triples74.lean#L39) absorbs the error under `Prefix54.Uniform N`. [Triples74.eventual](Triples74.lean#L43) uses `Prefix54.eventual` to prove the bound `0.020758821427014538270 * H N` for all sufficiently large even integers. The decimal expressions in the theorem statements are exact rationals in Lean.

The strongest pooled consequence in this directory uses the [refund estimate](Triples74Refund.lean#L60). It gives `Joint.Pooled N 1.70952732500658742075` for all sufficiently large even integers. This is a sieve error parameter. The target `Joint.Pooled N 1.699998` remains open.

## Comparing the bounds

The baseline is commit [207e45c](https://github.com/GFRIEND-Eunha-Yuju/1-plus-1.69/tree/207e45c4cd615d8c6f7a53f34f959b05c6b2c07f). The search covered 2,984 tracked Lean files with verified Git blob IDs. It included `triples`, the expanded `Anchor57.start` sum, the sieve identity and the numerical constants. [TripleHistory74](TripleHistory74.lean) checks the theorem signatures and coefficient ordering. The table compares coefficients of `H N` with the same additive term `3 * Charge55.totalErr N`. The scan establishes a comparison of the displayed results only. It makes no claim of mathematical optimality. The four Lean files changed through [4fa4cc8](https://github.com/GFRIEND-Eunha-Yuju/1-plus-1.69/commit/4fa4cc854501ebd21f26865e960e8156fe75451e) were also checked for a smaller explicit upper bound. The subsequent refund and joint estimates in fee9738 and 64db684 still consume the 36-cell bound or require a further hypothesis.

| Source in namespace `Article169` | Coefficient |
| --- | ---: |
| [BM17.explicit000](../../Route57/M17.lean#L336), expanded sum | 0.021064856 |
| [BN17.explicit000](../../Route58/N17.lean#L282) | 0.02083677409 |
| [BP17.explicit000](../../Route59/P17.lean#L282) | 0.020769748806 |
| [R66A09.explicit000](../../R66/R66A09.lean#L597), with an extra diagonal on the left | 0.020759336862993 |
| [R66A10.explicit000](../../R66/R66A10.lean#L723) | 0.020758875562 |
| [R71A10.explicit_sharp](../../R71/R71A10.lean#L37) | 0.0207588755618 |
| [R74Triple36.explicit_sharper](../Triple/R74Triple36.lean#L50) | 0.020758875561722245103 |
| [R74TriplePooled.explicit_tight](../Triple/R74TriplePooled.lean#L30) | 0.020758875399581371646 |
| [TripleHistory74.rescaled36](TripleHistory74.lean#L36) | 0.0207588753995606148455355604451492769648020489088 |
| [Triples74.explicit_tight](Triples74.lean#L28) | 0.020758821427014538269406886381453619352474368 |

[Third58.third](../../Route58/Third58.lean#L40) uses `Prefix54.Uniform N` to absorb the error. [R71A13.triples](../../R71/R71A13.lean#L105) is a lower bound. The smaller coefficient `0.008814272644036686` occurs as the hypothesis `ht` of [pooled_of_triple_cap](../Ledger/RawPooledInterface74.lean#L44). That hypothesis remains open.

## Proof and consequences

1. [TripleScale74](TripleScale74.lean) combines the cutoff argument from R66A09 with [R70A12.density](../../R71/R70A12.lean). This also yields the separate 36-cell comparison in TripleHistory74.
2. [TripleGrid74Core](TripleGrid74Core.lean) adapts the R66A10 positive endpoint quadrature to 144 cells. The left endpoint is `100/1149`. The remaining nodes are `0.087 + i/8000` for `1 ≤ i ≤ 144`, ending at `0.105`. Upper and lower Taylor certificates check the width of each cell. Seven row modules verify all 433 shifted sums by kernel reduction. The index and cost modules check the compression and the total. [TripleGrid74.main000](TripleGrid74.lean#L44) discharges all these inputs with coefficient `0.00160891918284432`. The table entries need no external numerical assumptions.
3. [Triples74.direct](Triples74.lean#L33) substitutes the new upper bound into [R70A06.sieve](../../R71/R70A06.lean#L552). It preserves the positive logarithmic term and the refund. Under `Prefix54.Uniform N`, [direct_uniform](Triples74.lean#L52) gives a strict lower bound of `63.550079678111295038 * H N`.
4. [Triples74Pool](Triples74Pool.lean) follows the shared-mass argument in [R74TriplePooled](../Triple/R74TriplePooled.lean) with the new grid. It gives a separate lower bound of `63.5644988240341183 * H N` under the same hypotheses. [The eventual result](Triples74Pool.lean#L62) gives `Joint.Pooled N 1.71010558032480533` and a matching row fee for all sufficiently large even integers. The direct and shared-mass estimates are alternatives and their gains cannot be added.
5. [Triples74Common](Triples74Common.lean#L45) inserts the same 144-cell bound into [R74CommonScale](../Linear/R74CommonScale.lean), retaining the fourth-moment refund. It gives a strict lower bound of `63.568283767936023469063109627565 * H N` under the same hypotheses. [Triples74Common.eventual](Triples74Common.lean#L63) improves the pooled error and row fee from `1.709895341166445926` to `1.70989530566358836925` for all sufficiently large even integers.
6. [Triples74Refund](Triples74Refund.lean#L17) combines [RefundTail74.moments](../Refund/RefundTail74.lean) with the same common-scale argument. The refund is accounted for exactly once in the tail estimate. Its coefficient of the fourth moment is `11.4294179`. This gives `63.574907419762040542151449306861 * H N < Budget64.S N` under the same hypotheses. [AuditRefundGrid74](AuditRefundGrid74.lean) checks the eventual conjunction of this lower bound, the pooled estimate and the row fee.

[AuditGrid74](AuditGrid74.lean) checks the imported theorem types and proves that the step 4 coefficient falls short of `R - 18 * 1.699998` by more than `0.1819364458464958`. For step 5, [Triples74Common.comparison](Triples74Common.lean#L68) still gives a gap greater than `0.17815150194459064643`. For step 6, [Triples74Refund.comparison](Triples74Refund.lean#L66) gives a gap greater than `0.17152785011857357334`. These are gaps between sufficient estimates. The unconditional counting theorem remains open.

## Replay

Lean 4.36.0, compiler commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The [project](../../lakefile.toml) pins Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All 20 modules here were compiled from source in a new output directory. R66A10, R70A06, R70A12, R74TailSieve, R74CommonScale and RefundTail74 were also compiled from source. Other upstream objects were reused. The local Mathlib cache lacks a resolvable Git HEAD. This verification covers the patch and the named modules, with no full dependency rebuild.

From this directory, use the project toolchain and set `LEAN_PATH` to the built upstream modules including [R74/Triple](../Triple/), [R74/Linear](../Linear/) and [R74/Refund](../Refund/) and their dependencies. Set `BUILD` to a fresh empty external directory and run in Bash.

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
mkdir -p "${BUILD:?set BUILD to an empty external directory}"
test -z "$(ls -A "$BUILD")"
export LEAN_PATH="$BUILD:${LEAN_PATH:?set LEAN_PATH to upstream dependencies}"
for m in TripleGrid74Core TripleGrid74Cost TripleGrid74Index TripleGrid74Row{0..6} \
         TripleGrid74 TripleScale74 TripleHistory74 Triples74 Triples74Pool AuditGrid74 \
         Triples74Common AuditCommonGrid74 Triples74Refund AuditRefundGrid74
do
  lean -j2 -M32768 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    --tstack=1048576 -o "$BUILD/$m.olean" "$m.lean" > "$BUILD/$m.log" 2>&1
done
grep -h "^'Article169\." "$BUILD/AuditGrid74.log" "$BUILD/AuditCommonGrid74.log" "$BUILD/AuditRefundGrid74.log" | diff -u declarations.txt -
```
