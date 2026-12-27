# R73A04 shiftedNet producer audit

## Result

The requested per-even producer remains OPEN.

The target statement is

    0.616201018111 * H N <= ((Band59.short N).card : Real)

The current R70/R71 analytic modules compile and yield exact residual obligations.

## Kernel-checked current bounds

R70A15 gives

    0.616201018111 * H N -
      (0.00309381702989 * H N
       + 197.814903 * totalErr N
       + R66A11.rankWeight N 3
       + R66A11.rankWeight N 4)
      < ((Band59.short N).card : Real)

R70A20 gives

    0.616201018111 * H N -
      (0.007676868693213 * H N
       + 196.8 * totalErr N
       + Finish67.charge N)
      < ((Band59.short N).card : Real)

R70A14 gives

    0.616201018111 * H N -
      (0.0079099184284344 * H N
       - 0.604050547611669 * (H N / Real.log N)
       + 196.8 * totalErr N
       + Finish67.charge N)
      < ((Band59.short N).card : Real)

The coefficient gaps are exact rational reductions in Lean.

    0.616201018111 - 0.61310720108111   = 0.00309381702989
    0.616201018111 - 0.608524149417787  = 0.007676868693213
    0.616201018111 - 0.6082910996825656 = 0.0079099184284344

The R70A14 logarithmic gain is proportional to H N / log N, so its relative coefficient tends to zero with N. It does not close the uniform large-N target by itself.

## R73 signed-window check

The current signed-window route requires

    rho =
      (1.07794152495539 - 0.73315721247) /
      (0.4725 + 100 / 1149)
      = 0.61620101811038704935818417256...

The printed target coefficient exceeds this by

    0.616201018111 - rho
    = 0.00000000000061295064181582744...

The required margin is numerically consistent with the printed decimal, but the available R70 short lower bounds do not reach it.

## Conditional bridges proved

The file contains three kernel-checked sufficient conditions.

R70A15 closes the target if

    0.00309381702989 * H N
    + 197.814903 * totalErr N
    + R66A11.rankWeight N 3
    + R66A11.rankWeight N 4 <= 0

R70A20 closes the target if

    0.007676868693213 * H N
    + 196.8 * totalErr N
    + Finish67.charge N <= 0

R70A14 closes the target if

    0.0079099184284344 * H N
    - 0.604050547611669 * (H N / Real.log N)
    + 196.8 * totalErr N
    + Finish67.charge N <= 0

These premises are explicit open analytic obligations. They are not asserted as established producers.

R71A18 was checked through its exact charge projection

    Finish67.charge N =
      R70A18.lowBalance N
      - ((R70A18.free N).card : Real)
      + R70A18.medium N / 2
      - R71A18.pairMoment N / 6

The current R71A18 interval bounds do not prove the sign needed by any of the three budgets.

## Fresh compilation

Source

    src/R73A04ProducerAudit.lean

Source SHA-256

    4d60a8bd52c5557a230167154e6a886eccd0a2343090e0f6dd5c5bbb43928ac8

Fresh target compilation

    bash dev66 R73A04ProducerAudit

Result

    PASS R73A04ProducerAudit
    guard anonymous peak 308888 KiB
    duration 108.41s

The eleven exported declarations report only

    propext
    Classical.choice
    Quot.sound

Lean 4.36.0 was used with commit

    611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9

The fresh target replay used the current imported R70/R71 object files and a temporary results/linear dependency overlay because the worktree source snapshot does not contain the imported GoldbachBelowTwo source subtree. The original src/GoldbachBelowTwo/Farm source was restored after the replay. This overlay is recorded so the result is reproducible and is not presented as a full source rebuild.

## Files

    src/R73A04ProducerAudit.lean
    src/R73A04ProducerAudit.olean
    logs/R73A04ProducerAudit.log

