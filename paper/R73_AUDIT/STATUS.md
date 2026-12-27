# R73 parameterized Pooled-to-D bridge audit

Status: **OPEN / UNVERIFIED**.

This directory is an audit submission. It does not claim that the new bridge has passed a fresh Lean replay.

The proposed source contains these declarations.

- `Article169.R73PooledToDBridgeCorrected.pooled_to_D_b170`
- `Article169.R73PooledToDBridgeCorrected.target_er_1p699998_to_D_b170`
- `Article169.R73PooledToDBridgeCorrected.parameter_roles`

The source explicitly documents that `1.699998` is used as the `Joint.Pooled` error parameter in the target specialization. `b170 = 349999 / 500000` is the exponent used in `D b170 N`.

## Fresh replay attempts

Toolchain requested by the project

- Lean 4.36.0
- compiler commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`

Attempt `r73_corrected_fresh2` used a new output directory. It did not reach type checking because the remote launcher rejected the source path with a root-directory error. The exact output is in `compile_root_guard.log`.

Attempt `r73_corrected_fresh3` copied the same source into the launcher root and used a new output directory. The command was bounded at 120 seconds and exited with status `124`. The log was empty and no `.olean` was produced. The exact empty log is retained as `compile_timeout.log`.

Because there is no successful fresh replay, no `#print axioms` result is reported and no three-standard-axiom claim is made for this file. The source is published here only to preserve the audit target and the reproducible failure record. Older release files were not modified or deleted.

The bounded single-file command used the project's existing pinned import artifacts on `LEAN_PATH`, including the `Article169.Joint` dependency, while it did not use any prior R73 output. A strict all-dependencies-from-source replay with no old `.olean` reads therefore remains open.
