# Joint coefficients and the common density scale

The [joint refund extension](JOINT.md) improves the eventual sieve error to
**1.709527360509444978**. The four base modules and their original result
are documented below.

For some natural number `n₀ ≥ threshold`, every even `N ≥ n₀` satisfies
`Joint.Pooled N 1.709895341166445926` and
`Budget64.rowFee N ≤ 1.709895341166445926`.
See [eventual_threshold](AuditLinear74.lean).
This is a bound on one sieve error. The proof gives no explicit value for
`n₀` and no representation theorem at `1+1.699998`.

## What the original linear inequalities imply

The [minimal R73 revision](../../R73/R73PooledSharperAudit.lean) keeps
the original `sharp_sum_lower` signature. The new
`sharp_sum_lower_with_gains` omits `Prefix54.Uniform N` and keeps the error
term. Write `h = H N`, `l = h / log N`, `r = Third58.refund N`,
`e = totalErr N`, `t = Base58.triples N` and `s = Budget64.S N`. It proves

    63.55007878819338957544 h + 232.26573920932482 l
      + 5.3207547 r - 447.6854255201258 e < s.

Set `C = 63.55007878819338957544 - 447.6854255201258 / 10^139`.
[R73Linear.feasible_iff](R73Linear.lean) characterizes **all** real triples
`(a,b,c)` for which `a h + b l + c r ≤ s` follows from
`R73Linear.Constraints`. The necessary and sufficient conditions are

    a ≤ C
    10^240 a + b ≤ 10^240 C + 232.26573920932482
    c ≤ 5.3207547.

The proof uses both endpoints of the allowed logarithmic range and tests
unbounded nonnegative refunds in this abstraction. `realized` verifies the
inequalities for the actual sieve given the pointwise prefix estimate.
The converse concerns real variables only. It places no upper bound on
the actual prime sum. `decomposition` records both unused margins exactly.
The R73-only eventual error bound is `1.710906693427068031`.

## Where the stronger bound comes from

[R74CommonScale](R74CommonScale.lean) uses the [R74 triple certificates](../Triple/)
and the existing R64, R70 and R71 inputs. The anchor, root, singles and
two triple estimates share the ordinary mass-density product. Its net
coefficient in `combined` is positive, `4.363582403136032634567059480`,
so one lower estimate suffices. The fourth-moment price uses the exact
product from `R71A14.integrated_refined` and `Quartic70.scale`.
The theorem `signed` retains the refund above four elevenths of the fourth
moment, the marked error credit, the logarithmic correction and the total
error. The pointwise lower bound with `Prefix54.Uniform N` is

    63.568283128884587451004606196517 H N < Budget64.S N.

The threshold argument uses `Prefix54.eventual`. The displayed scalar
coefficient remains more than `0.17815214099602666449` below
`R - 18 * 1.699998`. This difference measures a shortfall in the certificate.

## Replay scope

Lean 4.36.0, compiler commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
The four modules below were compiled from source with the existing
dependency objects for R70, R71 and R74 Triple. The audit imports both
lines together and checks the previous R73 call. The printed axioms
are confined to `propext`, `Classical.choice` and `Quot.sound`.
The full dependency tree was not rebuilt. The Mathlib cache did not
have a resolvable Git HEAD.

From this directory, put the compiled R70, R71 and R74 Triple modules
and their transitive dependencies on `LEAN_PATH`. Use a fresh output directory.

```sh
set -eu
sha256sum -c SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
for file in ../../R73/R73PooledSharperAudit.lean R73Linear.lean R74CommonScale.lean AuditLinear74.lean
do
  base=$(basename "$file" .lean)
  lean -j2 -M32768 -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=1048576 \
    -R "$(dirname "$file")" -o "$out/$base.olean" "$file"
done
```
