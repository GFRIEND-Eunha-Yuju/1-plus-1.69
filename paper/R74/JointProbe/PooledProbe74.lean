import MarkedRank74
import R74MarkedGrid
import Triples74Refund
import Strong66
import R73PooledSharperAudit
import Pool64
import Explicit64
import Rows64
import R64A01
import Pool66
import Peak66
import R66A01
import R66A03
import R66A08
import R66A09
import R66A10
import Budget64

/- Independent inspection of the Art.169 pooled row functional.
   Keep this file outside the library root. No analytic inputs are added. -/
set_option autoImplicit false
set_option pp.fullNames true

open Article169
#check @Joint.full_lower
#print Joint.Pooled
#print Article169.R
#check @Bonferroni.lower_le
#check @Joint.pooled_iff
#check @Joint.from_rows
#check @Rows64.pooled
#check @Explicit64.pooled
#check @Pool64.pooled
#check @R64A01.pooled
#check @Pool66.pooled
#check @R66A01.pooled
#check @R66A03.pooled
#check @R66A08.pooled
#check @R66A09.pooled
#check @R66A10.pooled
#check @Peak66.pooled
#check @Strong66.pooled
#check @Strong66.lower
#check @Strong66.eventual
#check @R70A06.sieve
#check @R71A10.explicit_sharp
#check @Band55.small_error
#check @Prefix54.eventual
#check @R73PooledSharperAudit.sharp_sum_lower
#check @R73PooledSharperAudit.pooled_sharper
#print Budget64.rowFee
#check @Budget64.exact_rows
#check @Joint.from_groups
#print axioms Joint.full_lower
#print axioms Strong66.pooled
#print axioms R73PooledSharperAudit.pooled_sharper
#print axioms Prefix54.eventual
#print axioms Budget64.exact_rows

#check @R74TriplePooled.pooled
#check @Triples74Refund.pooled
#check @R74MarkedGrid.pooled
#check @R74MarkedGrid.eventual
#check @R74Quartic.bound
#print Budget64.S
#print Joint.Groups
#print Pricing.Upper
#print Sharp54.bill
#print Article169.b170
#print Statement312

noncomputable section
namespace Article169.PooledProbe74
open Sift
variable {N : ℕ}

/-- Full inclusion-exclusion realizes the maximum, for every N and every weight. -/
theorem full_max (N : ℕ) (c : ℝ) (w : ℕ → ℝ) (k : ℕ) :
    Bonferroni.lower N c k w ≤ Bonferroni.lower N c (small N c).card w := by
  rw [Joint.full_lower]
  exact Bonferroni.lower_le N c k w

theorem pooled_iff (N : ℕ) (er : ℝ) :
    Joint.Pooled N er ↔ (R - 18 * er) * H N ≤ Budget64.S N := by
  unfold Budget64.S
  rw [← Joint.full_lower]
  constructor
  · rintro ⟨k, hk⟩
    exact hk.trans (full_max _ _ _ k)
  · exact fun h => ⟨(small N ordinary).card, h⟩

theorem mono {x y : ℝ} (hH : 0 ≤ H N) (hxy : x ≤ y) (hx : Joint.Pooled N x) :
    Joint.Pooled N y :=
  (pooled_iff N y).mpr ((mul_le_mul_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hxy (by norm_num : (0:ℝ) ≤ 18)) R)
    hH).trans ((pooled_iff N x).mp hx))

/-- Above threshold the exact feasible set is a closed upper ray. -/
theorem feasible (hn : threshold ≤ N) :
    {er : ℝ | Joint.Pooled N er} = Set.Ici (Budget64.rowFee N) :=
  Set.ext fun er => Budget64.exact_rows hn er

/-- No universal reverse transport, even on the actual family, for fixed large N. -/
theorem reverse_fails (hn : threshold ≤ N) :
    ∃ x y : ℝ, x < y ∧ Joint.Pooled N y ∧ ¬ Joint.Pooled N x := by
  refine ⟨Budget64.rowFee N - 1, Budget64.rowFee N, sub_lt_self _ one_pos,
    (Budget64.exact_rows hn _).mpr le_rfl, ?_⟩
  rw [Budget64.exact_rows hn]
  exact not_le.mpr (sub_lt_self _ one_pos)

end Article169.PooledProbe74

#check @Article169.PooledProbe74.full_max
#print axioms Article169.PooledProbe74.full_max
#check @Article169.PooledProbe74.pooled_iff
#print axioms Article169.PooledProbe74.pooled_iff
#check @Article169.PooledProbe74.mono
#print axioms Article169.PooledProbe74.mono
#check @Article169.PooledProbe74.feasible
#print axioms Article169.PooledProbe74.feasible
#check @Article169.PooledProbe74.reverse_fails
#print axioms Article169.PooledProbe74.reverse_fails
#check @Article169.R74Quartic.bound
#print axioms Article169.R74Quartic.bound
#check @Article169.MarkedRank74.saved_nonneg
#print axioms Article169.MarkedRank74.saved_nonneg
#check @Article169.MarkedRank74.ranks
#print axioms Article169.MarkedRank74.ranks
#check @Article169.MarkedRank74.short
#print axioms Article169.MarkedRank74.short
#check @Article169.MarkedRank74.lower
#print axioms Article169.MarkedRank74.lower
#check @Article169.MarkedRank74.eventual
#print axioms Article169.MarkedRank74.eventual
#check @Article169.MarkedRank74.count_of_debit
#print axioms Article169.MarkedRank74.count_of_debit
#check @Article169.QuarticEnvelope74.bound
#check @Article169.RankBalance74.actual
#print Article169.RankBalance74.cost
#print Article169.RankBalance74.ranks
#print Article169.MarkedRank74.saved
#check @Article169.MarkedRank74.same_cost
#check @Article169.MarkedRank74.gain
#check @Article169.MarkedRank74.count_of_cost
#print axioms Article169.MarkedRank74.same_cost
#print axioms Article169.MarkedRank74.gain
#print axioms Article169.MarkedRank74.count_of_cost
