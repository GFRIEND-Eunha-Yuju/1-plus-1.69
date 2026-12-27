import CountEnvelope74
import Triples74Refund
import Pool64
import Strong66

/-!
# Replay and the 144-cell improvement

The printed pooled parameters of the earlier modules are checked at their
original types. The new lower estimate uses the mixed moment with the two
refunds combined and the 144-cell bound before changing the density scale.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.GridEnvelope74
open Finset Filter Sift Charge55
variable {N : ℕ}

theorem prior (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.7893256407541 ∧ Joint.Pooled N 1.788849708069 ∧
    Joint.Pooled N 1.710929119554 ∧
    (3439258:ℝ)/10^12 * H N +
      (48.26421745181925 * H N + 0.044993710394892 * (H N / Real.log N) +
        0.13961884792452 * totalErr N - Coupled69.cost N) / 27.2389292 <
      (D b170 N:ℝ) :=
  ⟨R64A01.pooled hn he hb, Pool64.pooled hn he hb, Strong66.pooled hn he hb,
    R70A06.balance hn he⟩

theorem raw (hn : threshold ≤ N) (he : Even N) :
    63.5765475436374609321480013881224660584 * H N +
      56.5125760693498192386540796201922412642657576439416 * (H N / Real.log N) +
      3.169811299999 * R70A12.markedErr N - 404.54593981000418 * totalErr N ≤
      sumAP N (small N ordinary) (Joint.combined N) := by
  linarith only [Triples74Refund.combined hn he, QuarticEnvelope74.bound hn he,
    R71A08.base_tight hn he]

/-- Account for the prefix error before rounding the coefficient. -/
def floorCoeff : ℝ :=
  63.5765475436374609321480013881224660584 - 404.54593981000418 / 10^139

def error : ℝ := (R - floorCoeff) / 18

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    floorCoeff * H N < Budget64.S N := by
  have hp := P13.hpos (above hn)
  have hl : 0 < Real.log N := by linarith only [K15.huge hn]
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold Budget64.S floorCoeff
  linarith only [raw hn he, hm, div_pos hp hl, Band55.small_error hn hb]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N error := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower, show R - 18 * error = floorCoeff by unfold error; ring]
  exact (lower hn he hb).le

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    Joint.Pooled N error ∧ Budget64.rowFee N ≤ error := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨pooled hn he hb, (Budget64.exact_rows hn _).mp (pooled hn he hb)⟩

/-- Compare lower certificates only. This places no upper bound on S. -/
theorem comparison :
    (1.709436207013508510186208891136053472 : ℝ) < error ∧
    error < 1.709436207013508510186208891136053473 ∧
    0.16988772624315318335 < R - 18 * 1.699998 - floorCoeff ∧
    R - 18 * 1.699998 - floorCoeff < 0.16988772624315318336 := by
  norm_num [error, R, floorCoeff]

/-- The count may instead use the actual bill for this even integer. -/
theorem count_of_bill (hn : threshold ≤ N) (he : Even N)
    (h : Sharp54.bill N + 404.54593981000418 * totalErr N ≤
      63.5764856369934609321480013881224660583 * H N +
      56.51257606934981923752 * (H N / Real.log N) +
      3.169811299999 * R70A12.markedErr N) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  have hp := P13.hpos (above hn)
  unfold Sharp54.bill at h
  linarith only [h, raw hn he, Sharp54.account hn, hp, div_nonneg hp.le (Real.log_natCast_nonneg N)]

/-- A scalar witness for the new two-bound test. Normalize H to one, set
both errors to zero, and use T = 0.02 and fourth = refund = 0.001.
This is an implication test for the displayed estimates, with no claim
that some even integer realizes the witness. -/
theorem scalar_gap :
    ∃ t q u l s : ℝ,
      0 < l ∧ l ≤ 1 / 10^240 ∧
      0.00749985724539 ≤ t ∧ t ≤ 0.020758821427014538269406886381453619352474368 ∧
      0 ≤ q ∧ q ≤ 0.0018127252336441469372391 ∧ 4/11 * q ≤ u ∧ u ≤ q ∧
      63.89252692822839952845621088047417 +
        56.76515334222932191561942973963636092711952583 * l +
        5.3207547 * u - 16.4389292 * t ≤ s ∧
      63.84305672610129317504953084387060 +
        56.75836685758021159553266769167281838715612940 * l -
        11.840306 * t - 11.4294179 * q ≤ s ∧
      63.5765475436374609321480013881224660584 +
        56.5125760693498192386540796201922412642657576439416 * l ≤ s ∧
      s < R - 18 * 1.699998 := by
  refine ⟨0.02, 0.001, 0.001, 1 / 10^240, 63.61, ?_⟩
  norm_num [R]

#print axioms scalar_gap
#print axioms prior
#print axioms raw
#print axioms lower
#print axioms pooled
#print axioms eventual
#print axioms comparison
#print axioms count_of_bill
end Article169.GridEnvelope74
