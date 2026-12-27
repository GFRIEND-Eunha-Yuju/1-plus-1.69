# FreeSum/P16 audit

This file isolates the Article169.freeSum route and checks it against the
Article169.P16.price interface.

## Fresh source result

The following sources were copied unchanged into an isolated source root and
freshly compiled before the audit module:

- Article169.Basic
- Article169.P08
- Article169.P09
- Article169.P16
- Article169.P04
- Article169.Cells
- FreeSumP16Audit72

The compiler was Lean 4.36.0, commit
611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.

The Article169.Cells source was also freshly compiled. Its Prices pair was unpacked by prices_free_lower and prices_wedge_upper, so the conditional interface is checked from source. The fresh audit proves the declarations

    p16_large_price
    d_lower_of_free_and_wedge
    required_free_sum_coefficient
    d_lower_from_target_free_sum

The exact transfer is

    freeSum N 1 >= 63.760248110627 * H N
    wedgeSum bAll N 1 <= 0.01381284074 * H N
    ------------------------------------------------
    63.746435269887 * H N <= D bAll N

The numerical identity is checked in the kernel. Every exported declaration in
the audit log has only propext, Classical.choice, and Quot.sound.

## What P16 supplies

Article169.P16.large proves only

    P16.price 0.501 L < 0.01381284074

for 4600 <= L. It is an upper bound for the price expression. The P16 source
contains no theorem that lower-bounds freeSum.

The source search found freeSum in Basic, the algebraic transfer in P04, the
conditional Prices interface in Cells, and the old all-even assembly. It found
no freeSum lower-bound producer. The current tail file explicitly states that
its unweighted estimate uses no lower bound on freeSum.

## Relation to the 1+1.699998 ledger

The coefficient 63.746435269887 is the current target coefficient in the
Joint.Pooled sumAP ledger. Article169.freeSum is a different prime/free-two
weighted sum used by the older D bAll route. The fresh audit therefore gives
the exact conditional bridge and records the missing analytic input. It does
not claim an unconditional Joint.Pooled theorem or the final 1+1.699998 result.
