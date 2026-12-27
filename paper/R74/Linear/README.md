# Joint coefficients and the common density scale

The [three-price theorem](R74MarkedPrices.lean) also incorporates the
[recursive fourth-moment bound](../Marked/R74Quartic.lean) developed by
the Marked group. It gives the following **exact** coefficient for the
lower bound on `Budget64.S N` for all sufficiently large even integers.

    C = 63.5765475353329847184299121342423560584 - 404.54593981000418 / 10^139

The theorem `Article169.R74MarkedPrices.marked_threshold` proves
`C * H N < Budget64.S N`, `Joint.Pooled N ((R - C) / 18)` and
`Budget64.rowFee N ≤ (R - C) / 18`. The error lies strictly between
**1.70943620747486829983** and **1.70943620747486829984**.
The result uses no GRH premise and supplies no explicit numerical threshold.

The coefficient deficit for the pooled target is between
0.16988773454762939706 and 0.16988773454762939707.
With the first-band and fourth-moment estimates fixed, the sufficient
all-triples price in `target_of_all` improves to **0.022642297155827689**.
The available price is 0.025164090197377. The required reduction in this
route remains open. These are sieve coefficients, independent of the
exponent in the representation problem.

## Two third-moment prices with the earlier fourth bound

The [two-price theorem](R74LinearPrices.lean#L27) uses the
[joint refund extension](JOINT.md) and the existing
[144-cell estimate](../TripleGrid/Triples74.lean). For sufficiently large
even integers, [grid_threshold](R74LinearPrices.lean#L63) proves
**Joint.Pooled and rowFee bounds of 1.709527325006587420742**.
There is no GRH premise. The threshold is existential.

Write `X` for the ordinary mass-density product, `A` for the third binomial
moment of all early hits, `T` for the first-band triples and `E` for totalErr.
Given `A ≤ a X + 3 E` and `T ≤ t X + 3 E`, define

    d = 5.221366 (0.025164090197377 - a) + 11.840306 (0.001608923366003996712 - t).

For `d ≥ 0`, the proof retains a gain of at least `12.9023389317 d H N`.
Only the weighted sum of the two savings needs to be nonnegative. The
144-cell instance uses `a = 0.025164090197377`, `t = 0.00160891918284432`.
The exact coefficient of the resulting lower bound is

    63.5749074197620405421514493068623490584 - 404.54593981000418 / 10^139.

This remains about 0.17152785011857357335 below the pooled target coefficient.
With the 144-cell theorem fixed, [target_of_all_price](R74LinearPrices.lean#L82)
reduces that target to the sufficient estimate
`A ≤ 0.022617951478106122 X + 3 E`. **That estimate is open.**
Other approaches may use different estimates.

## Earlier bounds

The four base modules and their original result are documented below.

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

For the joint and grid results, continue with `R74JointInput.lean` and
`R74JointScale.lean` as described in [JOINT.md](JOINT.md). Include the
compiled [TripleGrid](../TripleGrid/) modules on `LEAN_PATH` and compile
`R74LinearPrices.lean` last. The three extension modules were freshly
compiled under the same Lean version. The six axiom checks in
`R74LinearPrices.lean` reported only the three standard axioms above.

Finally compile `R74MarkedPrices.lean` with the upstream `R74Marked` and
`R74Quartic` modules on `LEAN_PATH`. Its six printed axiom lists also
contain only the same three standard axioms.
