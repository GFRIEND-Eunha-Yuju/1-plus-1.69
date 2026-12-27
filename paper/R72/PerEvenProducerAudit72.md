# Per-even producer audit R72

## Verified source

PerEvenProducerAudit72.lean was compiled with Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, on the lab3 data disk. The source compilation returned rc=0. The axiom probe records only propext, Classical.choice, and Quot.sound for every exported theorem.

## 190-row data

The new Row190LedgerFacts object is constructed directly from the source theorems Tables.shape, Tables.before, Tables.total, Tables.cutoff, Tables.twenty, and Tables.bands. It verifies 191 list entries including the rough row, unique keys, eight changed prices, the before total, the price total, the cutoff arithmetic, twenty penalties, and the 25 ordered band endpoints.

These facts are finite table checks. They do not quantify over N and do not provide analytic estimates for an arbitrary even N.

## Exact producer obligations

PerEvenCertificates N packages one shared skip value with three fields

- FiniteSieve.RowsAt skip N
- Pricing.AngularBounds N (FiniteSieve.angularFee skip)
- Pricing.Upper N (FiniteSieve.exclusionFee skip)

perEvenEstimate_of_producer converts a genuine producer of these certificates for every sufficiently large even N into PerEvenEstimate. perEvenCount_of_producer then gives the explicit D lower bound pointwise.

The source-level expansions are proved by rfl in rowsAt_expanded, angularBounds_expanded, and upper_expanded. RowsAt contains two rough lower witnesses and one lower witness for every active row. AngularBounds contains twelve reduced-rank bounds and twenty charge-sum bounds. Upper contains the count inequality with the adjusted logarithmic coefficient.

## Producer search result

No source theorem in the current Article169 library has a conclusion of the form RowsAt skip N. The row source has the finite ledger and generic lower-bound combinators, while the row lower witnesses remain analytic inputs.

No source theorem in the current Article169 library has a conclusion of Pricing.AngularBounds N e. Pricing.to_angle consumes this proposition. Angle.angular consumes an Angle.Input, and no concrete theorem in the current release produces the required Angle.Input with the target fee.

The available J18a upper theorem produces Pricing.Upper N 10.205094. The target fee is 10^-5 for skip=false and 4*10^-6 for skip=true. j18a_fee_not_target is a kernel-checked numerical separation, so that upper theorem cannot be silently reused at the target fee.

Other upper wrappers such as upper_of_sifted, upper_of_cost, and upper_of_price still require their respective analytic estimate as an input. They do not supply the target Upper producer by themselves.

## Conclusion

The conditional interface has been replaced by a producer-shaped per-even theorem interface, and all finite table data has been connected to it. A closed PerEvenProducer term is still absent. This R72 artifact therefore records a verified producer boundary and does not claim an unconditional 1+1.699998 theorem.
