# Prefix54 explicit-threshold audit

## Result

The current source does **not** prove that the cutoff supplied by
Article169.Prefix54.eventual is at most E 7 14000.

The exact statement needed by the printed theorem is

~~~
∀ N : ℕ, Article169.threshold ≤ N →
  Article169.Prefix54.Uniform N
~~~

and Article169.threshold is definitionally E 7 14000.

## What the current theorem proves

Prefix54.eventual has type

~~~
∀ᶠ N : ℕ in atTop, Article169.Prefix54.Uniform N
~~~

Its proof obtains

~~~
⟨B, hB, K, hBV⟩ :=
  LeanLab.PNTPort.BVMax.bombieriVinogradovMax 136 ...
~~~

and then combines the three eventual facts

~~~
Wider51.level B
Distribution51.absorb K
eventually_ge_atTop 2
~~~

Neither B nor K is numerically bounded by this interface. The two
analytic facts also return only atTop statements. Therefore the source
provides a cutoff existential, with no proof that the selected cutoff is
below the printed tower.

The lower-level theorem has the same issue. Its relevant type is

~~~
∀ A > 0, ∃ B > 0, ∃ K,
  ∀ x ≥ 2, 2 ≤ log x →
    log x ^ (A + 4) ≤ sqrt x → ...
~~~

The condition log x ^ (A + 4) ≤ sqrt x is not discharged at
E 7 14000 in the current source for the existentially selected
parameters.

## Kernel-checked audit

Prefix54ExplicitAudit72.lean proves

- an eventual statement yields some cutoff
- the printed-threshold claim is equivalent to
  cutoffFor Prefix54.Uniform Article169.threshold
- eventuality alone does not imply validity from a fixed threshold
- cutoff witnesses are upward closed, so the current interface gives no
  canonical upper bound on a witness
- the missing producer has type
  ∀ N, Even N → threshold ≤ N → Prefix54.Uniform N

Prefix54ExplicitAudit72Axioms.lean reports only

~~~
propext
Classical.choice
Quot.sound
~~~

for the exported audit theorems.

This audit does not claim that Uniform N fails at the printed threshold.
It records that the existing Prefix54.eventual proof is insufficient to
establish the explicit cutoff. A valid closure requires an explicit
Bombieri–Vinogradov producer with numerical B, K, and threshold bounds,
or a separate theorem directly proving Prefix54.Uniform N for every
N ≥ E 7 14000.
