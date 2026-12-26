# Partial support for third moments

With the two ideal roots and all 152 ideal first and second moments of G20,
**even zero upper bounds on the supported portions of all 41 crossing triples
do not suffice for 94.346 H** when the 34 complete rows have the G20 caps.
This is a finite moment obstruction. The witnesses assign exponents within
bands and do not describe prime counts. They need not satisfy finer
subinterval moment constraints or additional arithmetic identities.

## Verification

From the project root run

~~~~
python3 -I -B paper/model58/verify.py paper/rows.tsv
~~~~

Use Python 3.9 or newer. Standalone use is `python3 -I -B verify.py` in this
directory. The verifier checks the digest of the [published table](../rows.tsv).
The verifier retains G20's rational enclosures, word scoring, integer
elimination and base moments. The new supports and slack columns are stored
in the JSON files. No optimizer or numerical package is needed.

## Simultaneous obstruction

Write \(\theta=0.499899\) and \(z=a_0\). Of the 86 negative triple keys, 34
satisfy \(U_t\le\theta-z\), 41 satisfy \(L_t\le\theta-z<U_t\), and 11 have
\(L_t>\theta-z\). The letters of a key contribute their lower and upper
edges to \(L_t,U_t\), respectively. A positional triple is supported when
its exponent sum is at most \(\theta-z\).

For each support word the verifier constructs a **single** increasing
tuple of distinct rational exponents inside the prescribed bands. It
interpolates all positions with the same fraction of their band width,
then adds a tiny centered arithmetic progression. The sum is one or
leaves space for a high factor above \(a_{16}\) to make one. These are
limiting exponents. Every crossing occurrence is checked simultaneously,
including repeated labels. All have sum strictly above \(1/2-z\), so even
increasing the level to one half leaves their supported counts zero.
This is stronger than allocating unrelated uncovered masses to separate rows.

All counterexamples use the restricted word domain. Scores below are
feasible values, hence upper bounds on the best lower guarantee.
All prices multiply the normalized ideal moment of the corresponding key.

| Witness | 34 complete rows | Other 52 full moments | Score / H |
|---|---|---|---|
| `zero` | G20 caps | unconstrained | [94.2774230604, 94.2774230605] |
| `tail150` | Jensen caps | 1.50 times Jensen caps | [94.2710585616, 94.2710585617] |
| `tail175` | Jensen caps | 1.75 times Jensen caps | [93.8734965127, 93.8734965128] |
| `tail200` | Jensen caps | 2.00 times Jensen caps | [93.6890693802, 93.6890693803] |

G20 uses \(0.3099/(0.5-L_t)\). The Jensen cap replaces \(L_t\) by the
sum of the harmonic means \(2a_i a_{i+1}/(a_i+a_{i+1})\). Both are
deliberately tighter than the band average of the comparison kernel
\(g(x)=(4/K)/(\theta-x)\) under independent normalized \(du/u\) in the
three bands. Indeed \(0.3099<4/K\), the log-uniform mean is at least the
harmonic mean (pair symmetric log coordinates and use AM–GM), and \(g\)
is increasing and convex. For supported triples this is the usual
\(2e^\gamma/s\) factor at \(s=(\theta-x)/z\). For uncovered sums the
same formula is a hypothetical continuation requiring separate control.
In particular the extra 1.50 test imposes additional whole-row bounds
even on the 11 entirely unsupported keys. It does not assert that any
such bound is available.

## What changes if the tails are controlled

The following separate models use the full budget domain. They impose
whole-row upper bounds on the 34 safe triples and selected crossing rows,
with no constraint on the remaining triples. For each selected row the
coefficient is the average of \(0.3101/(\theta-x)\) at the eight endpoint
corners. This rational number bounds the integrated comparison kernel
from above. Indeed \(4/K<0.3101\), and applying the convex secant in each
coordinate bounds the average by corner interpolation at the coordinate
means. Each log-uniform mean is at most its arithmetic midpoint by
convexity of the exponential. The interpolant increases in each coordinate.

| Witness | Additional whole rows | Certified minimum score / H |
|---|---:|---:|
| `complete21` | 21 | [94.4034562449, 94.4034562450] |
| `complete22` | 22 | [94.4567047078, 94.4567047079] |
| `complete41` | 41 | [95.2421828881, 95.2421828882] |

The 21 keys below are one sufficient choice. No minimality claim is made.

~~~~
[0,2,6] [0,0,10] [0,1,10] [1,2,6] [0,1,7] [1,2,5] [0,2,7]
[0,3,5] [0,2,10] [0,4,5] [0,0,11] [0,3,6] [1,1,6] [0,0,12]
[0,4,6] [0,1,11] [1,2,7] [2,2,5] [1,3,5] [1,1,7] [2,2,4]
~~~~

The `extra` arrays give the exact selection and ordering for every comparison.
These tests require bounds on both sides of the cutoff for each chosen
row. They give no conclusion for the actual signed sum from partial
coverage alone. Throughout, the lower-order moments remain ideal.

## Certificate format

The `words` list gives the basis columns, followed by unit columns for
the zero-based indices in `slacks` among the added rows. For the square
matrix \(A\), integer elimination checks \(RA=dI\), \(d>0\). The exact
solution \(Rb/d\), with the normalized moments and caps in \(b\), has
strictly positive coordinates by outward rational bounds. Thus every
unused cap is accounted for by nonnegative slack. Feasibility suffices for
the obstruction. For the three whole-row comparisons, the verifier also
checks the nonpositive cap prices and the integer dual inequality against
all 44,542 words. The objective of the dual equals that of the basis.

## Base model
Write `a[0],...,a[16]` for the first 17 rational edges in `Tables.edges`,
as transcribed in `verify.py`. Let \(z=a_0=100/1149\), \(a_1=21/200\),
\(m_i=\log(a_{i+1}/a_i)\) and \(K=2e^{-\gamma}/z\), where \(\gamma\) is
Euler's constant. For a nondecreasing word \(w\) on the labels 0 through 15,
let \(h_i\) count its occurrences of label \(i\). Equal labels correspond
to distinct positions. The empty word is allowed.

* The budget domain uses \(\sum_{i\in w}\lfloor1149a_i\rfloor<1149\),
  counting positions with multiplicity as in `X08.pr`.
* The restricted domain additionally requires \(L<1\) and either
  \(L+a_{16}<1\) or \(U>1\), with \(L=\sum_{i\in w}a_i\) and
  \(U=\sum_{i\in w}a_{i+1}\). This is a specified subset of the first domain.
  Its words have room for a high factor or span exponent 1 using their
  low bands. This test does not characterize all arithmetic restrictions.

For a probability distribution \(p\) on the chosen domain, fix the 154
coordinates of the moment vector \(b\) by

\[
 \mathbb E_p 1=1,\qquad
 \mathbb E_p h_i=m_i,\qquad
 \mathbb E_p\!\left[\frac{h_i(h_j-\mathbf1_{i=j})}{1+\mathbf1_{i=j}}\right]
   =\frac{m_i m_j}{1+\mathbf1_{i=j}}\quad(i\le j),\qquad
 \mathbb P_p(h_0=0)=z/a_1 .
\]

Masses in units of H are \(Kp_w\), so that the ordinary total is \(K\)
and the shifted total is \(Kz/a_1\). These equalities define the ideal model.
The pair constraints count unordered pairs, including the 16 diagonals.

The objective is \(K\mathbb E_p[c(w)]/10^7\). The integer \(c(w)\) follows
`Tables.units` on low words, equivalently `Pattern.score_eq`. Use the raw
`amp` times `sign` for each key, reversing the sign of `[2001]` exactly once.
Include the empty key once, `[2001]` once if label 0 occurs, every positional
subword of lengths 1 through 4, and every positional pair after the
`Tables.coarse` map. Missing keys contribute zero. In particular the verifier
does not use the price or combined amplitude columns.

For a triple with multiplicities \(r_i\), the feature is
\(\prod_i {h_i\choose r_i}\), with ideal value
\(\prod_i(m_i^{r_i}/r_i!)\). The positive quadruple stays in the objective
without any additional moment constraint.

## Rational enclosures

All grid rounding is outward. For \(1\le t\le2\), put \(x=(t-1)/(t+1)\).
The verifier uses \(2\sum_{j=1,3,\ldots,79}x^j/j\) for \(\log t\), with
remainder in \([0,2x^{81}/(81(1-x^2))]\). Products for pair moments have
nonnegative factors. Linear forms use the appropriate endpoint for each sign.

For the density calculation set
\(D_n=\sum_{k=1}^n1/k-\log n-1/(2n)+1/(12n^2)\). Its limit is \(\gamma\).
For \(u=1/(2n+1)\), expanding the same logarithm gives

\[
 D_n-D_{n+1}
 =\sum_{j\ge2}\left(\frac2{2j+1}-2+\frac{4j}{3}\right)u^{2j+1}.
\]

The coefficients lie between 0 and \(4j/3\). Since \(u\le1/3\), the sum
is at most \((4/3)u^5(2-u^2)/(1-u^2)^2\le4u^5\le1/(8n^5)\).
Summing and comparing with the integral of \(t^{-5}\) yields
\(0\le D_n-\gamma\le(n^{-5}+n^{-4}/4)/8<n^{-4}\).
The verifier takes \(n=4096\), bounds each harmonic summand by grid
rounding, and uses \(\log n=12\log 2\). On the resulting interval inside
\((0,1)\), monotonicity and the alternating exponential series of degrees
31 and 32 enclose \(e^{-\gamma}\).

