# R73 row-fee bridge audit

Status: **OPEN / UNVERIFIED**.

This is an additive patch audit. It does not claim a successful Lean replay.

## What the patch establishes at the statement level

`Budget64.exact_joint` uses the exact ledger assignment

- pooled error `er = Budget64.rowFee N`
- group error `ea = Budget64.balance N`
- pricing error `eb = Budget64.edgeFee N`

The candidate bridge `d_b170_of_joint46` follows this assignment and closes the fee inequality from the definition of `Budget64.balance` before calling `Joint.from_groups`.

The requested decimal `1.699998` is kept separate. The patch only derives `Joint.Pooled N 1.699998` from the explicit comparison `Budget64.rowFee N ≤ 1.699998`. The theorem `target_er_1p699998_to_D_b170_of_exact_rowFee` requires the stronger equality `Budget64.rowFee N = 1.699998`. No existing producer inspected in this audit proves that equality. `Pool64.pooled` instead produces `Joint.Pooled N 1.788849708069`.

## Fresh replay attempts

Toolchain

- Lean 4.36.0
- compiler commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`

Attempt `r73_rowfee_fresh` used a new output directory and reached import checking, then failed because the current `LEAN_PATH` lacked `PresieveLower.olean`. The exact error is in `compile_missing_dependency.log`.

The missing object was located in the project’s existing dependency outputs under `results/r73deps` and `tmp/r46mods`. A second single-file attempt `r73_rowfee_fresh2` used those paths and a new output directory. The command was bounded at 120 seconds. It exited with status `124`, produced an empty log, and produced no `.olean`. The remote host was concurrently running approximately 898 Lean processes.

There is therefore no accepted fresh replay and no `#print axioms` output for this patch. The patch is published only as an audit artifact. Older release files were not modified or deleted.
