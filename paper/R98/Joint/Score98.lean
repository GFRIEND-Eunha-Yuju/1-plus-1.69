import A98N20

/-! The one-anchor residual is disjoint from the two-anchor payment. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.Score98
open Finset Real Sift Charge55 Anchor57 GoldbachBelowTwo.Sieve
open A90N18 (Y marksAt wing)
open A92N06.Extra (more pairAt)
open A92N08 (liftUnits)
open Clip90 (saved)
open Tail90 (tailT)
open B90N08 (cross crossAt units)
open Union92 (extraAt liftAt liftSum crowded hit)
open BQ16 (countAt)
open private Article169.BQ04.low_floor from Route60.Q04
variable {N p : ℕ}

open private Article169.A96N06.broad Article169.A96N06.occupancy
  Article169.A96N06.split_band Article169.A96N06.counts from A96N06
local notation "broad" => Article169.A96N06.broad


open Full96 (enlarged)
open Mix97 (pay paid)
open A97N20 (refund11)
open A92N18 (scored)
open Reverse92 (score)
open Best93 (anchorCredit reserve credit)
open B90N16 (spare)
open B90N07 (cleanTwo)
open A95N16 (earned)
open A95N17 (higher unusedPrice)
open A94N09 (scale scale_ge)

open B95N09 (extra recovered)


def raised (N : ℕ) := (Mix97.paid N + A98N20.gain N - cross N / 6) / 6
def increment (N : ℕ) := BQ16.cross N 0 12 / 6 + raised N +
  (0.000001419254165516881536 * scale N + refund11 N) / 6

theorem lower (hn : threshold ≤ N) (he : Even N) :
    2 * (0.76657999646470980 * H N + reserve N - liftSum N / 36 + earned N + extra N + increment N) +
      2 * H N / 10^107 < score N := by
  unfold increment raised score Best93.reserve Best92.reserve extra recovered A95N17.extra A95N20.gain
  have h := A97N20.anchor hn he
  unfold scored at h
  have hp := P13.hpos (above hn)
  have hl := log_natCast_nonneg N
  have hh : 0 ≤ higher N := by unfold higher; positivity
  linarith only [h,A98N20.combined hn,A96N20.switch_total hn he,
    hp,div_nonneg hp.le hl,hh]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76657999646470980 * H N + credit N - liftSum N / 36 + earned N + extra N + increment N < (D12 N:ℝ) := by
  have hs := lower hn he
  unfold score at hs
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [Nat.cast_add] at h
  change ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ) = _ at h
  unfold Best93.credit
  linarith only [h,hs,A92N11.chen_cut hn Y,Clip90.split N Y]

open Score97 (credit_floor)
open A92N08 (bill)

def savedCredit (N : ℕ) := Full96.savedCredit N + (bill N - crowded N) / 6 +
  raised N + refund11 N / 6 - 0.0000261136113706986055555 * H N

theorem saved_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ savedCredit N := by
  rw [savedCredit,raised,Full96.savedCredit,A96N15.remainder_eq]
  have hp := P13.hpos (above hn)
  have h11 : 0 ≤ refund11 N := A97N20.outside_nn _ _ _
  linarith only [A97N15.loss hn he,A98N20.joint hn he,A95N17.extra_nn hn he,
    A95N20.gain_nn hn he,div_nonneg hp.le (log_natCast_nonneg N),A78N17.plus_nonneg N,hp,h11]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76685815418746981460272 * H N + savedCredit N < (D12 N:ℝ) := by
  have h := signed hn he
  unfold increment at h
  unfold savedCredit Full96.savedCredit A96N15.remainder
  linarith only [h,credit_floor hn he,A97N16.earned_floor hn he,
    A97N06.cross_lower hn he,scale_ge hn,P13.hpos (above hn)]

theorem d12 (hn : threshold ≤ N) (he : Even N) :
    0.76685815418746981460272 * H N < (D12 N:ℝ) :=
  lt_of_le_of_lt (le_add_of_nonneg_right (saved_nn hn he)) (chen hn he)

#print axioms saved_nn
#print axioms chen
#print axioms d12
end Article169.Score98
