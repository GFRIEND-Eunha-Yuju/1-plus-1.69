# R71 analytic-estimate snapshot

This directory records the R70/R71 Lean modules checked on lab3 and replayed on lab1. It is a progress snapshot for the b = 349999/500000 = 0.699998 route.

The checked modules prove sharper local estimates, including the first-band rank bound, the joint three-row error partition, the fourth-moment compensation, refined triple and quartic bounds, and several actual-prime slice bounds. The recorded axiom reports use only propext, Classical.choice, and Quot.sound.

This snapshot does not claim the unconditional 1+1.699998 theorem. The remaining global gap is explicit. The current Joint.Pooled proof reaches 1.710929119554, while 1.699998 requires an additional lower-sieve margin of about 0.196760152 H_N. The Sharp54.bill and low-order spill estimates do not yet supply that margin, and the final row/ledger assembly is incomplete.

Use replay.py with the pinned Lean 4.36.0 toolchain. The script uses an already-built R66/R65 dependency closure, rebuilds this directory, and checks the recorded axiom declarations.

`RationalLedger71.lean` is an exact-rational audit of the reserve and mixed-charge transcription. It confirms that the Lean source coefficient is `2.1712685` and identifies `0.21712685` as the lower copied ledger label. The source-ledger residual is about `0.181937176940 H_N`. The audit does not supply the missing analytic lower bound and does not change the status of the main theorem.

The 53-record `declarations.txt` transcript was regenerated from the latest independent `Audit71` output. Each record is on one physical line and uses only `propext`, `Classical.choice`, and `Quot.sound`. The R66/R65 prebuilt dependency boundary remains explicit in the replay documentation.

## Release audit scope

The 53-record `declarations.txt` transcript and the 53-entry `sources.sha256` manifest cover the current R71 source set, including `RationalLedger71`, `DBridge70`, `DBridge70Extra`, and `E70`. The replay still uses the explicitly documented prebuilt R66/R65 dependency boundary.
