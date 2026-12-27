import Rank75
import Pool75
import Next75A01
import Next75A18
import Next75A10
import Side75A09
import Next75A20

/-! Bounds on actual counts. All three estimates below are unconditional
at the printed threshold and retain their explicit discrepancies.
The eventual corollaries remove discrepancies, but retain the indicated sums. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.Count75
open Finset Filter Sift Charge55
variable {N : ℕ}

def cost (N : ℕ) : ℝ := Reduction74.cost N - Rank75.credit N

def tailCost (N : ℕ) : ℝ :=
  R66A12.bill N (R70A04.price N) + Next75A18.tailFrom N 0.15175 - Rank75.credit N

open Side75A09 (band cutoff row primeCut)

def chart (N : ℕ) : ℝ :=
  ∑ r ∈ band N (cutoff N), ((row N (cutoff N) (primeCut N) r).card:ℝ)

def low (N : ℕ) : ℝ :=
  Next75A10.low N + 18 * chart N - J07a.credit N - V17.saving N - Next75A10.credits N

def gain (N : ℕ) : ℝ :=
  5.3207547 * Third58.refund N + 5.4916464 * Next75A17.pairErr N +
    12.4425897 * max 0 (Base58.triples N - Next75A17.cap N)

theorem gain_nonneg (N : ℕ) : 0 ≤ gain N := by
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hp : 0 ≤ Next75A17.pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold gain
  positivity

theorem outer (hn : threshold ≤ N) (he : Even N) :
    cost N ≤ tailCost N + 0.042145973687 * H N + (104/283 + 505/1132) * totalErr N := by
  have h : Panel74.tail N ≤ 0.01115204 * H N + (104/283) * totalErr N +
      Next75A18.tailFrom N 0.1345 := Next75A01.tail_upper hn he
  unfold cost tailCost Reduction74.cost
  linarith only [h,Next75A18.tail_upper hn he]

theorem tail_count (hn : threshold ≤ N) (he : Even N) :
    0.5862969641873807 * H N + 0.628453822193705 * (H N / Real.log N) -
      (32426499581/1195675000 + 9 + 104/283 + 505/1132) * totalErr N - tailCost N <
      (D b170 N:ℝ) := by
  have h := outer hn he
  unfold cost at h
  linarith only [Rank75.floor_count hn he,h]

theorem low_count (hn : threshold ≤ N) (he : Even N) :
    41.21265658718690195540 * H N + Pool75.correction N -
      (142.535878900000351520237 + 903.698112) * totalErr N - low N <
      18 * (D b170 N:ℝ) := by
  unfold low chart
  linarith only [Pool75.explicit_count hn he, Next75A10.bill hn he, Side75A09.chart_paid hn,
    P13.hpos (above hn)]

/-- Eliminate the actual third moment before bounding either signed sum.
The pair and triple errors share the distribution estimate. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    3 * (65.788531854259731422 * (H N + 0.999999999999 * (H N / Real.log N)) +
      gain N - 31.982212400001351520237 * totalErr N - Sharp54.bill N) +
    35.7946184 * (0.6059433661382107 * H N + 0.605954250457760 * (H N / Real.log N) -
      (32426499581/1195675000) * totalErr N - cost N) <
    89.7946184 * (D b170 N:ℝ) := by
  have h := Next75A17.tradeoff hn he
  have hs : ((Band59.short N).card:ℝ) ≤ D b170 N :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold Budget64.S Next75A17.cap at h
  unfold gain Next75A17.cap Sharp54.bill cost
  linarith only [h,R70A12.marked_le N,R71A08.base_tight hn he,Sharp54.account hn,
    Rank75.before hn he,hs,hp,hq]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.6284429378743806 * H N - cost N < (D b170 N:ℝ) ∧
    0.5862969641873806 * H N - tailCost N < (D b170 N:ℝ) ∧
    0.6258324242046000 * H N - Rank70.debit N < (D b170 N:ℝ) ∧
    65.04547779206312064895 * H N - Sharp54.bill N < 18 * (D b170 N:ℝ) ∧
    41.21265658718690195539 * H N - low N < 18 * (D b170 N:ℝ) ∧
    3 * (65.788531854259731421 * H N - Sharp54.bill N) +
      35.7946184 * (0.6059433661382107 * H N - cost N) < 89.7946184 * (D b170 N:ℝ) := by
  filter_upwards [Ux17.bv_l1,eventually_ge_atTop threshold] with N hb hn he
  change totalErr N ≤ H N / 10^149 at hb
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold cost
    linarith only [Rank75.floor_count hn he,hp,hq,hb]
  · linarith only [tail_count hn he,hp,hq,hb]
  · linarith only [Rank75.rank_bound hn he,hp,hq,hb]
  · linarith only [Pool75.explicit_count hn he,Pool75.nonneg hn he,hp,hb]
  · linarith only [low_count hn he,Pool75.nonneg hn he,hp,hb]
  · linarith only [joint hn he,gain_nonneg N,hp,hq,hb]

#print axioms joint
#print axioms eventual
end Article169.Count75
