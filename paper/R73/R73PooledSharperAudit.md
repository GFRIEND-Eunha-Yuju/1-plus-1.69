# R73 sharper Joint.Pooled audit

The [linear refinement](../R74/Linear/README.md) preserves the six original
declarations and adds `sharp_sum_lower_with_gains`. The results and build
record below describe the original six-declaration version.

## Result

A fresh kernel-checked theorem improves the current pooled error.

    Joint.Pooled N 1.710906694

The theorem is pointwise for every even N satisfying the current threshold and
the current Prefix54.Uniform input.

The existing Strong66 result is

    Joint.Pooled N 1.710929119554

The numerical improvement is

    1.710929119554 - 1.710906694 = 0.000022425554

## Typed proof route

The new theorem combines two existing typed results.

R70A06.sieve provides

    63.89133247382543 * H N
    + 232.26573920932482 * (H N / Real.log N)
    + 5.3207547 * Third58.refund N
    - 398.3686379201258 * totalErr N
    - 16.4389292 * Base58.triples N
    < sumAP N (small N ordinary) (Joint.combined N)

R71A10.explicit_sharp provides

    Base58.triples N <=
      0.0207588755618 * H N + 3 * totalErr N

R70A06 keeps the logarithmic term and the refund nonnegative. The current
uniform error estimate is then applied through Band55.small_error. Lean
checks the resulting lower bound

    63.55007878819 * H N <
      sumAP N (small N ordinary) (Joint.combined N)

The unrounded scalar before the conservative final rounding is

    63.89133247382543
      - 16.4389292 * 0.0207588755618
    = 63.55007878819338957544

The existing Strong66 lower coefficient is

    63.549675117915

The coefficient gain is at least

    0.000403670275

## Pooled conversion

The exact Bonferroni conversion is checked through Joint.full_lower. The new
coefficient satisfies

    R - 18 * 1.710906694 <= 63.55007878819

Therefore the fresh theorem returns the existential Bonferroni witness required
by Joint.Pooled.

## Search summary

The direct Pooled results found in the current R64/R66/R70 family include

    R66A01.pooled  1.784801944463
    R66A03.pooled  1.783409177651
    R66A09.pooled  1.788700813423179
    R66A10.pooled  1.788681815056
    Pool66.pooled  1.769513949050
    Peak66.pooled  1.723683277664
    Strong66.pooled 1.710929119554

The R66A02, R70A11 and R70A12 lower or balance results use different ledgers or
retain pending, charge, triple, or local-error terms. Their visible types do
not directly return a smaller Joint.Pooled proposition. R70A06.sieve is the
useful typed sumAP source after applying R71A10.explicit_sharp.

Pending theorems in Strong66 and Peak66 prove payment implications. They do not
produce a direct Joint.Pooled estimate.

The target Joint.Pooled N 1.699998 still needs the separate lower-sum margin

    63.746435269880614... * H N <=
      sumAP N (small N ordinary) (Joint.combined N)

This audit improves the current pooled error and does not close that target.

## Fresh compilation

Source

    src/R73PooledSharperAudit.lean

Source SHA-256

    7c846a6790012367aecead6da2297a8da611d6edf69aa9df8326b6d8157ac20d

Fresh target compilation

    bash dev66 R73PooledSharperAudit

Result

    PASS R73PooledSharperAudit
    guard anonymous peak 311400 KiB
    duration 126.20s

All six exported declarations report only

    propext
    Classical.choice
    Quot.sound

Lean 4.36.0 was used with commit

    611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9

The fresh target replay used current imported R70/R71 object files and a temporary
results/linear dependency overlay because the worktree source snapshot does not
contain the imported GoldbachBelowTwo source subtree. The original
src/GoldbachBelowTwo/Farm source was restored after the replay. This is a target
module fresh replay, not a full clean source rebuild.

## Files

    src/R73PooledSharperAudit.lean
    src/R73PooledSharperAudit.olean
    logs/R73PooledSharperAudit.log

