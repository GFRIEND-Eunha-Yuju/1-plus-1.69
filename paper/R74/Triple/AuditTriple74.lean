import R74TriplePooled

/-! Check the exact interfaces at the public import boundary. -/
open Article169 Filter

example {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    Base58.triples N ≤ 0.020758875399581371646 * H N + 3 * Charge55.totalErr N :=
  R74TriplePooled.explicit_tight hn he

example {N : ℕ} (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    63.5644981849826823 * H N < Budget64.S N :=
  R74TriplePooled.uniform_lower hn he hb

example : ∀ᶠ N : ℕ in atTop, Even N →
    Joint.Pooled N 1.71010561582766288 ∧ Budget64.rowFee N ≤ 1.71010561582766288 :=
  R74TriplePooled.eventual

#print axioms Article169.R74Triple36.main36
#print axioms Article169.R74Triple36.triples_mass
#print axioms Article169.R74Triple36.explicit_sharper
#print axioms Article169.R74Triple36.sieve36
#print axioms Article169.R74TailSieve.mixed
#print axioms Article169.R74TailSieve.net
#print axioms Article169.R74TailSieve.sieve
#print axioms Article169.R74TailSieve.sieve_explicit
#print axioms Article169.R74TriplePooled.scale
#print axioms Article169.R74TriplePooled.explicit_tight
#print axioms Article169.R74TriplePooled.direct
#print axioms Article169.R74TriplePooled.all_mass
#print axioms Article169.R74TriplePooled.shared_mass
#print axioms Article169.R74TriplePooled.lower
#print axioms Article169.R74TriplePooled.uniform_lower
#print axioms Article169.R74TriplePooled.pooled
#print axioms Article169.R74TriplePooled.row_fee
#print axioms Article169.R74TriplePooled.eventual
#print axioms Article169.R74TriplePooled.comparison
