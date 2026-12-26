# R61 audit status

The isolated R61 worktree was checked with Lean 4.36.0
(commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9).

Audit61.conditional_chain compiled successfully. Its axiom list is
propext, Classical.choice, and Quot.sound.

The checked chain proves, under explicit inputs hUniform and hSufficient,
the conditional endpoint together with

- 0 < Sift.sumAP N (Sift.small N ordinary) (Joint.combined N)
- Joint.Pooled N 1.85744223
- the valid monotonicity direction for Joint.Pooled

The following exact bridges also compile. They include the actual-prime
transposition, incidence identities, middle-strip debit bound, active-rank
removal, and the three rational LP projection certificates.

The unconditional closure is still open. The missing producers are

1. the explicit finite threshold bridge for Prefix54.Uniform
2. the first Pool60.sufficient branch involving Sharp54.bill
3. the second branch involving the actual-prime estimate for Shift59.shiftedNet
4. the third branch bounding the active rank 3/4 cardinality by H
5. the missing incidence-to-price/count inequalities connecting the exact
   bridges to those three numerical branches

The R61 source was staged in the server-side clone publish61/paper/R61.
No claim of an unconditional 1+1.699998 theorem is made by these files.
