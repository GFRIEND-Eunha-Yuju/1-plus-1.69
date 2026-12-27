# G2Rate sharp-price fresh audit

A fresh source compilation used a new remote directory with no old `PooledBase.olean`, `PooledSharp.olean`, or target object.

- `PooledBase.lean` passed with result `0`
- `PooledSharp.lean` passed with result `0`
- `G2RateThreshold73.lean` passed with result `0`
- Lean `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`
- Target theorem axioms were `[propext, Classical.choice, Quot.sound]`
- Fresh source scan found no `sorry`, `admit`, or custom `axiom`

The target constructs the exact witness `E 7 14000` from this explicit premise.

```lean
∀ N, InRange N → E 7 14000 ≤ N →
  pooledCT4SharpPrice N ≤
    (27799 / 1000000) * (CN N / Real.log N)
```

## Direct dependencies

`PooledBase.lean` imports `BuchstabQuadratic`, `ExcludedDensFIXC`, and `ExcludedCertCapTree4P6` in addition to Mathlib and Init.

`PooledSharp.lean` imports fresh `PooledBase` plus `TreeSampleEv`, `PatternCapTreeDensity`, and `FamilyRemChart`.

`G2RateThreshold73.lean` imports fresh `PooledSharp`.

The upstream modules were loaded from the pinned farm closure. They were not rebuilt in this run. The exact dependency output is in `direct-dependencies.txt` in the remote audit directory.

## Producer status

`PooledSharp.lean` proves the density reduction and the conditional rate assembly. It does not prove the sharp-price premise.

The signed branch controls a different quantity and uses the exact identity

```text
unsigned sharp price = signed price + lost-rejection price
```

Converting the signed allowance `278818/10^7` into the unsigned cap `27799/10^6` would require the negative bound

```text
lost-rejection price ≤ -(207/2500000) * CN/logN
```

No full eventual producer for that inequality was found. The four signed budget interfaces remain hypotheses without producers. The fresh compilation therefore validates the exact threshold adapter while leaving the analytic `PooledCT4SharpPriceEv` producer open.
