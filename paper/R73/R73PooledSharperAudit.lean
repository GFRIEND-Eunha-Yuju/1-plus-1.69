import R70A06
import R71A10

/-!
# R73 sharper Joint.Pooled audit

This module checks the strongest currently visible R64/R66/R70 lower-sum
combination. R70A06 keeps the positive logarithmic correction and R71A10
supplies the sharpest current uniform upper bound for the triple term.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.R73PooledSharperAudit
open Finset Filter Real Sift Charge55
variable {N : Nat}

/-- Keep both gains and the exact error price before invoking the prefix bound. -/
theorem sharp_sum_lower_with_gains (hn : threshold <= N) (he : Even N) :
    63.55007878819338957544 * H N + 232.26573920932482 * (H N / Real.log N) +
      5.3207547 * Third58.refund N - 447.6854255201258 * totalErr N <
        sumAP N (small N ordinary) (Joint.combined N) := by
  linarith only [R70A06.sieve hn he, R71A10.explicit_sharp hn he]

theorem sharp_sum_lower
    (hn : threshold <= N) (he : Even N) (hb : Prefix54.Uniform N) :
    63.55007878819 * H N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  have hs := sharp_sum_lower_with_gains hn he
  have herr := Band55.small_error hn hb
  have hp : 0 < H N := P13.hpos (above hn)
  have hl : 0 < Real.log N := by linarith only [K15.huge hn]
  have hrefund : 0 <= Third58.refund N :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hratio : 0 <= H N / Real.log N :=
    div_nonneg hp.le hl.le
  linarith only [hs, herr, hp, hrefund, hratio]

theorem pooled_sharper
    (hn : threshold <= N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.710906694 := by
  refine Exists.intro (small N ordinary).card ?_
  rw [Joint.full_lower]
  unfold R
  have hs := sharp_sum_lower hn he hb
  have hp : 0 < H N := P13.hpos (above hn)
  linarith

theorem coefficient_improvement :
    (1.710906694 : Real) < 1.710929119554 := by
  norm_num

theorem source_coefficient_improvement :
    (63.549675117915 : Real) < 63.55007878819 := by
  norm_num

theorem exact_unrounded_coefficient :
    (63.89133247382543 : Real) -
      16.4389292 * 0.0207588755618 =
      63.55007878819338957544 := by
  norm_num

/-- The pending and bill routes remain separate consumers. This theorem
records the sharper Pooled result through the typed sumAP route. -/
theorem pooled_sharper_type
    (hn : threshold <= N) (he : Even N) (hb : Prefix54.Uniform N) :
    Exists fun k : Nat =>
      (R - 18 * (1.710906694 : Real)) * H N <=
        Bonferroni.lower N ordinary k (Joint.combined N) := by
  exact pooled_sharper hn he hb

#print axioms sharp_sum_lower_with_gains
#print axioms sharp_sum_lower
#print axioms pooled_sharper
#print axioms coefficient_improvement
#print axioms source_coefficient_improvement
#print axioms exact_unrounded_coefficient
#print axioms pooled_sharper_type
end Article169.R73PooledSharperAudit
