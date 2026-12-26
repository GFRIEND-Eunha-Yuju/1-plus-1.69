# R61 audited conditional extensions

This directory contains the R61 source modules compiled in the isolated
Lean 4.36.0 worktree at work61. Audit61.conditional_chain compiles and
uses only propext, Classical.choice, and Quot.sound.

The chain is conditional. It still takes Prefix54.Uniform and
Pool60.sufficient as explicit inputs. The files do not claim an
unconditional 1+1.699998 theorem. Q21 verifies the checked positive pooled
mass and Joint.Pooled N 1.85744223 under Uniform. Q22 proves the valid
monotonicity direction for the pooled parameter. The remaining numerical
producers are recorded in the reports.
