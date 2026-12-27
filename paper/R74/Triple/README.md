# R74 triple estimates for the signed sieve

This patch improves the pooled error from `1.710906694` in [R73](../../R73/R73PooledSharperAudit.lean) to **`1.71010561582766288`**. The improvement is `0.00080107817233712`. The [R74 scalar analysis](../Ledger/README.md) also refines the earlier rounding to `1.710906693427068031` using the original ledger. The present improvement uses additional moment estimates. The exponent in the counting problem remains `b170 = 349999/500000`.

## Results and hypotheses

For every even `N` with `threshold ≤ N`, [R74TriplePooled.explicit_tight](R74TriplePooled.lean) proves

    Base58.triples N ≤ 0.020758875399581371646 * H N + 3 * totalErr N.

The theorem `R74TriplePooled.lower` retains the logarithmic term, refund, marked error and total error. With the additional pointwise input `Prefix54.Uniform N`, the module proves

    63.5644981849826823 * H N < Budget64.S N
    Joint.Pooled N 1.71010561582766288
    Budget64.rowFee N ≤ 1.71010561582766288

`R74TriplePooled.eventual` uses `Prefix54.eventual` to discharge the prefix input for all sufficiently large even integers. This step gives no explicit threshold for that input.

The fixed error `er = 1.699998` would require the lower coefficient `R - 18 * 1.699998 = 63.746435269880614…`. The difference from the displayed uniform lower coefficient is about `0.181937084897932`. This difference measures the shortfall of the estimate. The actual sieve sum may be larger. Neither the angular and exclusion budget nor the full Goldbach claim follows here.

## What changes

1. [R74Triple36](R74Triple36.lean) rechecks the original 36-cell quadrature by kernel reduction and bounds the normalized cost by `0.001608923366003996712`. Combining it with `R71A10.scale_sharp` gives a triple bound with coefficient `0.020758875561722245103`. Using `R70A12.density` tightens it further to `0.020758875399581371646`.
2. Direct substitution in [R70A06.sieve](../../R71/R70A06.lean) preserves its multiplier `16.4389292`. The new direct estimate has main coefficient `63.55007879086009` and error coefficient `447.6854255201258`, including three times the multiplier.
3. [R74TailSieve](R74TailSieve.lean) uses `Tail70.moments` and `BP16.ledger` to change that multiplier to `6.5195513 + 5.3207547 = 11.840306`. It uses the full mixed coefficient `2.1712685` on `tri N 1 2`, charges the fourth moment at `16.7501726`, and uses the joint row reserve once. Applying the original `R71A10.explicit_sharp` now gives `63.5644980934957122686302626` as the main coefficient.
4. [R74TriplePooled.shared_mass](R74TriplePooled.lean) combines the common mass in the root, singles and both triple sums before applying `R71A08.base_tight`. Its net multiplier is positive. This is an alternative to the direct substitution, so the two gains are never added. The main coefficient improves while the retained logarithmic coefficient changes. The comparison concerns the final uniform bound.

## Verification

Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The [project manifest](../../lakefile.toml) pins Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The four files here were compiled into fresh output directories using existing compiled upstream dependencies. Thirteen upstream source files were compared by SHA-256 against the published snapshot. That comparison does not establish the provenance of every transitive object. No clean rebuild of the entire project or independent verification of the cached Mathlib revision is claimed.

[AuditTriple74](AuditTriple74.lean) checks the three interfaces on import. All 19 public declarations in the three proof modules have [axiom reports](declarations.txt) containing only `propext`, `Classical.choice` and `Quot.sound`.

To replay from this directory, use the project toolchain and set `LEAN_PATH` to the already built [R71](../../R71/) and earlier project dependencies including Mathlib. Use an empty external directory for `BUILD`.

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
: "${BUILD:?set BUILD to an empty external directory}"
: "${LEAN_PATH:?set LEAN_PATH to the upstream dependencies}"
mkdir -p "$BUILD"
test -z "$(ls -A "$BUILD")"
export LEAN_PATH="$BUILD:$LEAN_PATH"
for m in R74Triple36 R74TailSieve R74TriplePooled AuditTriple74
do
  lean -j2 -M24000 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    --tstack=1048576 -o "$BUILD/$m.olean" "$m.lean" > "$BUILD/$m.log" 2>&1
done
grep "^'Article169\." "$BUILD/AuditTriple74.log" | diff -u declarations.txt -
```
