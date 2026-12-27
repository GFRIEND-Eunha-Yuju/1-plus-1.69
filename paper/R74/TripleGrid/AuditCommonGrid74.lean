import Triples74Common
open Article169 Filter

example {N : ℕ} (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    63.568283767936023469063109627565 * H N < Budget64.S N :=
  Triples74Common.sharp_sum_lower hn he hb

example : ∀ᶠ N : ℕ in atTop, Even N →
    Joint.Pooled N 1.70989530566358836925 ∧ Budget64.rowFee N ≤ 1.70989530566358836925 :=
  Triples74Common.eventual

#check Triples74Common.eventual
#print axioms Triples74Common.sharp_sum_lower
#print axioms Triples74Common.eventual
#print axioms Triples74Common.comparison

#print axioms Triples74Common.combined
#print axioms Triples74Common.signed
#print axioms Triples74Common.pooled
