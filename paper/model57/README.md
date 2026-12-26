# Third-order certificates for the signed low-word model

The 34 negative triple rows fully supported by the ordinary cutoff suffice
**in the ideal model**. The answer changes when those same rows receive
linear-sieve upper prices. The other 154 coordinates remain fixed throughout.
No measured prime counts are used. These certificates imply no lower or upper
bound on the actual prime distribution and make no Goldbach claim.

## Reproduction

From the project root run

~~~~
python3 -I -B paper/model57/verify.py paper/rows.tsv

~~~~

For standalone verification run `python3 -I -B verify.py` from this directory.
Python 3.9 or newer suffices. The verifier checks the SHA-256 of the release table [rows.tsv](../rows.tsv). The JSON files give independent support
columns. The verifier uses standard-library integer and rational arithmetic
to reconstruct exact primal and dual solutions. No LP solver is required.

## Certified optima

The entries enclose minima of score / H. Every support has strictly positive
masses and full rank, with one additional slack column in each caps model.
The base constraints are the two roots, 16 singles and 136 unordered pairs
from E20. The table gives only the additions to these constraints.

| File prefix or suffix | Additional information | Budget domain | Restricted domain |
|---|---|---|---|
| `safe` | 34 ideal triples | [96.3972263983, 96.3972263984] | [96.4748063312, 96.4748063313] |
| `caps` | 34 one-sided rational caps | [93.7396166114, 93.7396166115] | [93.8272890303, 93.8272890304] |
| `cross` | 75 ideal triples | [100.2912501856, 100.2912501857] | [100.2923233569, 100.2923233570] |
| `all` | 86 ideal triples | [100.6522969660, 100.6522969661] | [100.6522969660, 100.6522969661] |
| `all_*_eq` | 86 triples plus the ideal quadruple | [100.6578414376, 100.6578414377] | [100.6578414376, 100.6578414377] |

The budget and restricted domains have 44,542 and 24,013 words, respectively.
For the triple-only ideal problems all triple dual coefficients are
nonpositive. Thus replacing those equalities by upper bounds at the same
ideal values preserves the minima. The safe dual also guarantees more than
94.34932105 in the budget domain and 94.40337363 in the restricted domain
when **each** of the 34 upper bounds is enlarged to 1.579 times its ideal
value. These last two numbers are lower bounds from the original dual.

## Support and caps

For a key \(t\), put \(L_t=\sum_{i\in t}a_i\) and \(U_t=\sum_{i\in t}a_{i+1}\).
The negative triple rows split as follows at \(b=0.4999-a_0\) from `T16.budget`.

* `safe` has \(U_t\le b\), giving 34 rows.
* Another 41 rows satisfy \(L_t\le b<U_t\). The `cross` sensitivity test
  assigns the **entire** moments of these rows plus the first 34. Such full
  moments do not follow from partial support below the cutoff.
* The last 11 have \(b<L_t\). All 86 have \(U_t<0.499899\) before reserving
  the ordinary sifting exponent. The split is unchanged at \(0.499899-a_0\).

The `caps` test replaces only the 34 safe equalities by upper bounds
\(q_t\) times their ideal values, where \(q_t=0.3099/(0.5-L_t)\).
These deliberately tight caps are below the usual linear-sieve upper
factors. Indeed, for a sum of exponents \(x\in[L_t,U_t]\) the parameter
\(s=(\theta-x)/a_0\) lies between 1 and 3 at either indicated level.
The conventional upper factor on this interval is
\(2e^\gamma/s=(4/K)/(\theta-x)\). The verifier checks \(0.3099 K<4\),
so this factor is at least \(q_t\) throughout the band. The witness
therefore also fits componentwise upper prices obtained by averaging
that factor against the ideal product density. The optimum for those
larger caps can be lower. Both caps witnesses even meet the ideal triple
values as lower bounds. Additional relations among moments could exclude
these abstract measures.

## Base model and added coordinates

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

For a triple or quadruple \(t\), write \(r_i\) for the multiplicity of label
\(i\) in the key. Its column feature is \(\prod_i {h_i\choose r_i}\) and
its normalized ideal moment is \(\prod_i (m_i^{r_i}/r_i!)\), with each
factorial included inside the product. Only the negative triples actually
present in the ledger are added. The one positive quadruple `[0,0,0,1]`
has coefficient 3.015. Its feature can vanish throughout an optimal support
even with all 86 ideal triples fixed. Its ideal value is imposed only for
the separate `_eq` test.

## Exact witnesses

A JSON file lists words in column order for the selected features.
The caps models have 187 words and a unit column in the `[0,0,0]` row
with zero objective coefficient. That slack absorbs exactly the unused
capacity. All other inequalities are tight on the given witness.
For the resulting square integer matrix \(A\), the verifier constructs
\(R,d\) and checks \(RA=dI\), \(d>0\). With the specified right-hand
side \(b\) the exact solution is \(Rb/d\), positive by rational intervals.
The first row of \(A\) gives total probability one on the words.

If \(c_B\) lists the integer costs on the basis, the dual numerator is
\(y^T=c_B^T R\). On every allowed word the verifier checks
\(y^T A_w\le d\,c(w)\) using positional subwords independently of the
binomial column formula. Upper constraints have nonpositive prices, with
zero price for the slack row. This proves the matching lower bound by
taking expectations. The common optimum is \(K y^T b/(d\,10^7)\).

The accompanying Lean file [G20.lean](../Route57/G20.lean) checks the row split and proves
`Article169.BG20.signed_fourth` and `Article169.BG20.signed_gap` for the
actual signed sum. The gap above its third-order truncation is exactly
3.015 times the observed quadruple count and at most 21.105 times the
observed zero-triple count. The ideal LP calculations are verified by
Python separately.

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

