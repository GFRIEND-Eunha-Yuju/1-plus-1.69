import A95N06
import A95N09
import A95N15
import A95N17

/-! Joint estimate before the split into allowed and excluded semiprimes.
Use each cell exactly once, including the improved 0,11 cell. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.Best95
open Finset Real Sift Charge55
open A94N09 (bonus)
open A95N17 (joint_cut unusedPrice higher extra extra_nn)
open A90N18 (Y)
open private Article169.Next75A17.fee from Next75A17
variable {N : ℕ}
open A92N18 (scored)
open Reverse92 (score)
open Best93 (anchorCredit reserve credit)
open B90N05 (paid)
open B90N07 (cleanTwo)
open B90N16 (spare)

theorem pairs_joint (hn : threshold ≤ N) (he : Even N) :
    0.1335124925132254668117 * BE11.base N + 4 * A78N17.plus00 N + 2 * A93N09.excess N -
      3 * A80N17.wideErr N + 6 * bonus N <
      A90N08.pairs N + BQ16.cross N 0 11 := by
  have h00 : 0.01651472386280223624 * BE11.base N +
      2 * A78N17.plus00 N + A93N09.excess N - Article169.Next75A17.fee N 0 = BQ16.diag N 0 := by
    unfold A93N09.excess A93N09.benchmark BE11.base
    ring
  unfold A90N08.pairs bonus
  linarith only [A95N09.ten hn he,A95N06.Edge.mix011 hn he,A92N06.cell_le (N:=N) 11 (by decide),
    h00,A93N09.fee_le N]

theorem anchor (hn : threshold ≤ N) (he : Even N) :
    6.52648880220538651363 * H N + 6.52648880221028651463 * (H N / log N + higher N) +
      4/3 * A78N17.plus00 N + anchorCredit N + 2 * unusedPrice N + 2 * bonus N <
      scored N + BQ16.cross N 0 11 / 3 := by
  have hp := P13.hpos (above hn)
  have hl := log_natCast_nonneg N
  have hh (j : ℕ) : 0 ≤ H N / log N ^ j := by positivity
  unfold scored Best93.anchorCredit unusedPrice higher
  linarith only [joint_cut hn he,pairs_joint hn he,B90N06.corrected hn he,
    A93N16.base_six hn he,hp,div_nonneg hp.le hl,hh 2,hh 3,hh 4,hh 5]

theorem lower (hn : threshold ≤ N) (he : Even N) :
    2 * (0.76657999646470981030 * H N + 0.00000769681656559417 * (H N / log N) + reserve N + Best94.gain N + extra N + bonus N) +
      2 * H N / 10^107 < score N := by
  unfold score Best93.reserve Best92.reserve Best94.gain extra
  have h := anchor hn he
  unfold scored at h
  have hp := P13.hpos (above hn)
  have hl := log_natCast_nonneg N
  have hh : 0 ≤ higher N := by unfold higher; positivity
  linarith only [h,Union92.combined hn,A95N15.loss hn he,B90N08.cross_lower hn he,
    A94N20.switch_total hn he,hp,div_nonneg hp.le hl,hh]

theorem clean (hn : threshold ≤ N) (he : Even N) :
    0.76657999646470981030 * H N + 0.00000769681656559417 * (H N / log N) + reserve N + Best94.gain N + extra N + bonus N + paid N Y / 2 <
      ((cleanTwo N).card:ℝ) := by
  have hs := lower hn he
  unfold score at hs
  linarith only [hs,A92N11.chen_cut hn Y,Clip90.split N Y]

theorem signed_extra (hn : threshold ≤ N) (he : Even N) :
    0.76657999646470981030 * H N + 0.00000769681656559417 * (H N / log N) + credit N + Best94.gain N + extra N + bonus N < (D12 N:ℝ) := by
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [Nat.cast_add] at h
  change ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ) = _ at h
  unfold Best93.credit
  linarith only [h,clean hn he]


theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76658133003637647696 * H N < (D12 N:ℝ) := by
  have h := signed_extra hn he
  unfold bonus at h
  linarith only [h,extra_nn hn he,Best94.gain_nn hn he,A94N09.credit_floor hn,
    (A95N09.diagonal_gain hn he).1,A94N09.scale_ge hn,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms pairs_joint
#print axioms signed_extra
#print axioms chen
end Article169.Best95
