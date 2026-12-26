# Two-moment obstruction for the signed low-word model

Both finite linear programs below have minimum score **strictly below 80** in
units of H. Thus those moment data alone cannot imply a lower bound of 94.35 H
for this score, even with the ordinary and shifted totals fixed at their
ideal values. The witnesses are abstract nonnegative measures on words.
Real prime counts may satisfy further constraints. No assertion about
Goldbach, realizability by primes, or an upper bound for the actual signed
sum follows from this certificate.

## Verification

Use Python 3.9 or newer with the standard library. From this directory run

~~~~
python3 -B verify.py
~~~~

To check against the original release table from the project root, run

~~~~
python3 -B paper/model56/verify.py paper/rows.tsv
~~~~

The verifier reads [the original row table](../rows.tsv) by default and
checks the SHA-256 digest of whichever table it reads. The two JSON files
store the precomputed ordered support lists. No optimizer, external package,
floating-point arithmetic, or network connection is needed for verification.

| Model | Allowed words | Positive masses | Enclosure of minimum score / H |
|---|---:|---:|---:|
| `budget.json` | 44,542 | 154 | [79.9464244122, 79.9464244123] |
| `restricted.json` | 24,013 | 154 | [79.9508581771, 79.9508581772] |

## Model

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

## Exact witnesses and optimality

Each JSON list specifies the columns of a square integer matrix \(A\) in
the order of the moment identities above. Columns contain moment features
before taking expectations. Integer elimination constructs \(R,d\) and
checks \(RA=dI\) with \(d>0\). The witness assigns **exactly** \(Rb/d\) to
the listed words in order and zero elsewhere. Since \(A\) is square, all
moment identities hold identically. Rational intervals prove that every
listed mass is positive. Rounded probabilities are never substituted into
the moment equations.

Let \(c_B\) be the column of integer scores on the listed support. The
verifier sets \(y^T=c_B^TR\). For every allowed word it checks the integer
inequality \(y^T A_w\le d\,c(w)\), where \(A_w\) is its feature column.
Taking expectations proves the matching lower bound. Hence the optimum
is exactly \(K y^Tb/(d\,10^7)\), enclosed as in the table. Feasibility
alone gives the obstruction. Any system of intervals on these moments
containing the ideal vector also admits the corresponding witness on the
same domain. Extra joint information can change the conclusion.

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

