import A94N06
import A94N08
import A94N09
import A94N15
import A94N17
import A94N20

/-! Use one price for each region. Combine the new pair grid, the
prime bands, the short four-factor contribution and the switched cells.
Only after adding these estimates do we spend the known diagonal gain. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.Best94
open Real Finset Sift Charge55
open A90N18 (Y Y_lt joint_product)
open A92N18 (scored)
open Reverse92 (score)
open B90N05 (paid)
open B90N07 (cleanTwo)
open B90N16 (spare)
open Best93 (anchorCredit reserve credit)
variable {N : ℕ}

theorem anchor (hn : threshold ≤ N) (he : Even N) :
    6.52647340831898598807 * H N + 6.52647340832438998907 * (H N / log N) +
      4/3 * A78N17.plus00 N + anchorCredit N < scored N + BQ16.cross N 0 11 / 3 := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hp := P13.hpos (above hn)
  unfold scored Best93.anchorCredit
  linarith only [joint_product hn he Y_lt.le,mul_le_mul_of_nonneg_right (A94N17.grid hn) hb,
    A94N17.first hn he,A94N06.pairs_joint hn he,B90N06.corrected hn he,
    A93N16.base_two hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

def gain (N : ℕ) := 0.000010139207 * (H N / log N) + A94N20.extra N
theorem gain_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ gain N :=
  add_nonneg (mul_nonneg (by norm_num)
    (div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N))) (A94N20.extra_nn hn he)

theorem lower (hn : threshold ≤ N) (he : Even N) :
    2 * (0.76656314048237271509 * H N + reserve N + gain N) + 2 * H N / 10^107 < score N := by
  unfold score Best93.reserve Best92.reserve gain
  have h := anchor hn he
  unfold scored at h
  have hp := P13.hpos (above hn)
  linarith only [h,Union92.combined hn,A94N15.short_bound hn he,B90N08.cross_lower hn he,
    A94N20.switch_total hn he,Quartic93.fourth hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem clean (hn : threshold ≤ N) (he : Even N) :
    0.76656314048237271509 * H N + reserve N + gain N + paid N Y / 2 < ((cleanTwo N).card:ℝ) := by
  have hs := lower hn he
  unfold score at hs
  linarith only [hs,A92N11.chen_cut hn Y,Clip90.split N Y]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76656314048237271509 * H N + credit N + gain N < (D12 N:ℝ) := by
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [Nat.cast_add] at h
  change ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ) = _ at h
  unfold Best93.credit
  linarith only [h,clean hn he]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76656321887403938175 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,gain_nn hn he,A94N09.credit_floor hn,
    (A94N09.diagonal_gain hn he).1,A94N09.scale_ge hn,P13.hpos (above hn)]

def increase (N : ℕ) := 0.00001043449685248812 * H N + gain N
def limit (N : ℕ) := Overlap93.limit N + A94N08.increment N + 2 * increase N
def waveLimit (N : ℕ) := Close93.fourth N + A94N08.bonus N + 8 * increase N

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (limit N - A90N09.Joint.mass N * (B90N09.box N).card) / 2 < (D b170 N:ℝ) := by
  unfold limit increase Overlap93.limit
  linarith only [A94N08.bound hn he,signed hn he,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,P13.hpos (above hn)]

theorem wave (hn : threshold ≤ N) (he : Even N) :
    waveLimit N < A90N09.Coupled.pairWave N 4 + 8 * Close86.gap N := by
  have hr := Frontier92.evaluate hn
  unfold Frontier92.obstruction at hr
  unfold waveLimit increase Close93.fourth Close86.gap
  linarith only [hr,signed hn he,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,A93N08.mass_bound hn he,A94N08.bonus_le hn he,P13.hpos (above hn)]

#print axioms signed
#print axioms chen
#print axioms margin
#print axioms wave
end Article169.Best94
