# Repl46 `[4,6]` no-credit audit

This audit focuses on the `[4,6]` replacement row. It records the source value, the transfer-error envelope, and the exact Lean obstruction to closing the replacement with the currently available data.

## Source data

The generated row source is

`GoldbachBelowTwo/Lower170/Wire/Transfer/RowCert/PairSplitEnc/RowsS/R_4_6/Row.lean`

It defines

- `P = 1335620762689461160985335500968638941796443411705410249089`
- `N = 913684087620778822566623292754381357345353760690223431761`
- `T = 0`
- `SC = 2^64`

and

`rowValue = (P + T - N) / (SC^3)`.

The exact Lean value of the shipped split certificate is

`26371042191792646151169513013391099028193103188449176083 / 392318858461667547739736838950479151006397215279002157056`

which is approximately `0.06721839040620396`.

The Track-G replacement target is

`16892263231 / 250000000000 = 0.067569052924`.

The fixed integral error is `etaIntFix = 5 / 10^7`. The exact remaining deficit is

`33634687040103623321272437476993794163144851540913475123425789 / 95780971304118053647396689196894323976171195136475136000000000000`

which is approximately `0.00035116251779603237` and is strictly larger than `3511625 / 10^10`.

The source one-stage field has the formal theorem

`source_one_stage_credit_eq_zero`

and the exact source certificate has no positive `T` contribution available as a credit.

## Transfer remainder audit

The project file

`GoldbachBelowTwo/Lower170/Wire/Transfer/RowCert/Table1Eval.lean`

proves the exact decomposition

`idealTable1H = X * densT1 + errPar - errChild + errGrand`.

The same file's `eval_of_dens` consumes three `HasPPRemRealizationU` inputs through absolute bounds and pays the aggregate fee `3 * (δPP * H N)`. The scaled wrapper in `Table1EvalT.lean` requires the corresponding condition

`R - etaIntFix + 3 * δPP ≤ T`.

The generated cell files provide cell coverage certificates. The targeted audit found no `[4,6]` theorem that supplies a signed realization strong enough to turn `errPar - errChild + errGrand` into an independently verified positive credit. The current interfaces expose the signed expression algebraically and control it by absolute error bounds.

## Kernel-checked obstruction

`R72Repl46NoCredit.lean` imports the exact replacement audit and proves the following.

- `source_one_stage_credit_eq_zero`
- `source_credit_cannot_pay_deficit`
- `no_credit_below_deficit_plus_error`
- `zero_credit_transfer_fails`
- `nonpositive_credit_transfer_fails`
- `signedTransferRemainder_lower`
- `absolute_transfer_lower_envelope_fails`
- `absolute_transfer_credit_must_cover`

For three remainder terms satisfying `|ePar| ≤ δ`, `|eChild| ≤ δ`, and `|eGrand| ≤ δ`, Lean proves

`-3 * δ ≤ ePar - eChild + eGrand`.

Thus the existing absolute-error interface yields a lower envelope of the form

`rowValue - etaIntFix - 3 * δ`.

Lean proves this is strictly below the Track-G target for every nonnegative `δ`. If an additional credit `c` is claimed to reach the target through this envelope, Lean proves the necessary condition

`replacementDeficit + 3 * δ ≤ c`.

This is a refutation of the current no-credit route. It does not rule out a new main-term certificate or a new signed remainder theorem. Such a theorem would need to be supplied independently for `[4,6]` before `Repl46` can be closed.

## Verification

The new file was checked on a separate lab1 build using Lean 4.36.0 with commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and the pinned Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

The checked declarations report only

`propext`, `Classical.choice`, and `Quot.sound`.

The complete `Repl46` producer remains open. This audit does not claim a complete `1+1.699998` closure.
