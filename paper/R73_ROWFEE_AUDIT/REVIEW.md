# Review notes

The exact source theorem in `Budget64` has the form

```lean
Joint46 ↔ ∀ N : ℕ, Even N → threshold ≤ N →
  Budget64.Test N
```

and `Budget64.Test N` is

```lean
1 / 10^98 ≤ Budget64.balance N ∧
Joint.Groups N (Budget64.balance N)
```

The correct D-bridge assignment is consequently rowFee, balance, and edgeFee. Replacing the pooled parameter with `1.699998` requires an additional comparison or equality. The audit does not infer either one from `Budget64.exact_joint`.
