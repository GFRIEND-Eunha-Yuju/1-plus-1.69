import R70A06
import Triples74
import Triples74Pool

/-! Independent check of the imported types at the sieve boundary. -/
open Article169 Article169.Sift Filter

example {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    Base58.triples N ≤ 0.020758821427014538269406886381453619352474368 * H N + 3 * Charge55.totalErr N :=
  Triples74.explicit_tight hn he

example {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    63.5500796781112950380185296687828397583809240196332544 * H N + 232.26573920932482 * (H N / Real.log N) +
      5.3207547 * Third58.refund N - 447.6854255201258 * Charge55.totalErr N <
        sumAP N (small N ordinary) (Joint.combined N) := by
  linarith only [R70A06.sieve hn he, Triples74.explicit_tight hn he]

example : ∀ᶠ N : ℕ in atTop, Even N → Base58.triples N ≤ 0.020758821427014538270 * H N :=
  Triples74.eventual

example : ∀ᶠ N : ℕ in atTop, Even N →
    Joint.Pooled N 1.71010558032480533 ∧ Budget64.rowFee N ≤ 1.71010558032480533 :=
  Triples74Pool.eventual

theorem Article169.Triples74.gap :
    (0.1819364458464958 : ℝ) < R - 18 * 1.699998 - 63.5644988240341183 := by
  norm_num [R]

#check Triples74.explicit_tight
#check Triples74.uniform
#check Triples74.direct
#check Triples74Pool.eventual
#print axioms TripleGrid74.main000
#print axioms Triples74.scale
#print axioms Triples74.explicit_tight
#print axioms Triples74.direct
#print axioms Triples74.uniform
#print axioms Triples74.eventual
#print axioms Triples74Pool.uniform_lower
#print axioms Triples74Pool.eventual
#print axioms Triples74.gap
