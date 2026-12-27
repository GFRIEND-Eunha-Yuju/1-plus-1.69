import R70A06
import TripleScale74
import R66A09
import R74TriplePooled

namespace Article169.TripleHistory74
#check BM17.explicit000
#check BM17.bound000
#check Third58.third
#check BN17.explicit000
#check BN17.bound000
#check BP17.explicit000
#check BP17.bound000
#check R66A09.explicit000
#check R66A09.bound000
#check R66A10.explicit000
#check R66A10.bound000
#check R71A10.explicit_sharp
#check R74Triple36.explicit_sharper
#check R74TriplePooled.explicit_tight
#check R70A06.sieve
#print axioms R74TriplePooled.explicit_tight
#print axioms R70A06.sieve

theorem order :
    (0.020758875399581371646 : ℝ) < 0.020758875561722245103 ∧
    (0.020758875561722245103 : ℝ) < 0.0207588755618 ∧
    (0.0207588755618 : ℝ) < 0.020758875562 ∧
    (0.020758875562 : ℝ) < 0.020759336862993 ∧
    (0.020759336862993 : ℝ) < 0.020769748806 ∧
    (0.020769748806 : ℝ) < 0.02083677409 ∧
    (0.02083677409 : ℝ) < 0.021064856 := by norm_num
#print axioms order

/-- Isolate the normalization gain while keeping the original 36 cells. -/
theorem rescaled36 {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    Base58.triples N ≤ 0.0207588753995606148455355604451492769648020489088 * H N + 3 * Charge55.totalErr N := by
  linarith only [R74Triple36.triples_mass hn he, Triples74.scale hn he]

theorem direct36 {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    63.55007879086043134144577198575987055254442822597329954304 * H N + 232.26573920932482 * (H N / Real.log N) +
      5.3207547 * Third58.refund N - 447.6854255201258 * Charge55.totalErr N <
        Sift.sumAP N (Sift.small N Sift.ordinary) (Joint.combined N) := by
  linarith only [R70A06.sieve hn he, rescaled36 hn he]

theorem strict36 : (0.0207588753995606148455355604451492769648020489088 : ℝ) < 0.020758875399581371646 := by
  norm_num

#print axioms rescaled36
#print axioms direct36
#print axioms strict36
end Article169.TripleHistory74
