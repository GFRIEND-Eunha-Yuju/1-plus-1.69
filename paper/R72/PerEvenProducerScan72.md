# PerEvenEstimate producer scan, R72

Date 2026-12-27, host ZhangLabCQMU-3.

## Scope

This audit follows the 190-line row estimate used by PerEven190.lean through the pinned Lean source under release/paper. The scan checked theorem and lemma declarations whose conclusions could supply RowsAt, AngularBounds, Angle.Input, or Pricing.Upper. It also replayed the two R72 source files in an isolated directory with the pinned Lean 4.36.0 toolchain.

## What the source actually supplies

| obligation | source fact | classification |
|---|---|---|
| RowsAt skip N | Article169/FiniteSieve.lean:44-48 defines the obligation. pay_rows at line 50 consumes it. No theorem in the scanned source has a concrete RowsAt conclusion. | open producer |
| AngularBounds N e | Article169/Pricing.lean:59-61 defines the two families of inequalities. to_angle at lines 63-76 consumes it and constructs Angle.Input. No theorem in the scanned source has a concrete AngularBounds conclusion. | open producer |
| Pricing.Upper N e | Route52/J18a.lean:697-700 proves Pricing.Upper N 10.205094 for every sufficiently large even N. This is the only uniform direct upper theorem found in the scanned route. | real producer, wrong fee |
| current target upper | FiniteSieve.exclusionFee false = 1/10^5 and exclusionFee true = 4/10^6, proved in PerEvenProducerAudit72.lean. | required target |

The wrappers Pricing.to_angle, Pricing.to_upper, FiniteSieve.pay_rows, and Joint.from_rows are consumers. Their existence does not instantiate the analytic certificates.

## Ledger trace

Article169/Ledger.lean:18 contains the row list. Ledger.shape at line 213 proves rows.length = 191, together with key uniqueness and the price-change checks. The exact price totals are proved by before at line 216 and total at line 218. The cutoff, twenty-penalty, and band facts are proved at lines 219-225. Thus the user-facing phrase "190 lines" corresponds to 191 stored entries including the rough row. These are finite data checks, not the eventual uniform analytic estimates.

## Numerical incompatibility

The available theorem has fee 10.205094. The target fees are 10^-5 and 4*10^-6. PerEvenProducerAudit72.j18a_fee_not_target proves in Lean that

    not ((10.205094 : Real) <= (1 / 10^5 : Real))

so the available J18a.upper theorem cannot be passed to the target certificate by monotonicity.

## Minimum fresh replay

Directory

    /data1/home/zhuty/results/proof_remote/lab3/gb170_01a2683d_r52/work66/results/pereven_minfresh_20261227_142637

was created from the two source files and the pinned package manifest. The replay compiled PerEven190.lean from source, then compiled PerEvenProducerAudit72.lean from source after adding the scratch directory to LEAN_PATH, then ran an axiom probe. The final replay passed. The axiom probe reports only

    [propext, Classical.choice, Quot.sound]

for perEvenEstimate_of_producer, perEvenCount_of_producer, rowsAt_expanded, angularBounds_expanded, upper_expanded, and j18a_upper_available.

This is a minimum source fresh replay against the pinned prebuilt dependency closure. It is not a clean rebuild of all analytic dependencies.

## Status

The R72 audit closes the data trace and verifies the bridge code. It does not close PerEvenProducer. A complete unconditional per-even estimate still requires a genuine theorem producing RowsAt for every qualifying even N, a genuine theorem producing AngularBounds at the selected fee, and a genuine upper estimate at 1/10^5 or 4/10^6.
