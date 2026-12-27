import MomentPool74
import Tail70
import R70A05
import R70A07
import R70A12
import R70A16
import R71A08
import R71A09
import R71A11
import Strong66

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.MomentTail74
open Finset Filter Sift Charge55 MomentPool74
variable {N : ℕ}

theorem reserve (hn : threshold ≤ N) (he : Even N) :
    0.23729575236726044141 * H N - 7 * totalErr N ≤ Tail70.reserve N := by
  unfold Tail70.reserve
  linarith only [R70A07.explicit_lower hn he, R70A06.explicit_lower hn he,
    R70A05.explicit_lower hn he, Band55.total_nonneg N]

-- Use all seven mixed charges with the coefficients of Tail70.moments.
theorem net (hn : threshold ≤ N) (he : Even N) :
    8.08617230890588 * H N - 6.5195513 * Base58.triples N -
      16.7501726 * Quartic70.fourth N - 400 * totalErr N ≤
      BP16.refund N - Base58.weighted N := by
  have hp := P13.hpos (above hn)
  have hl : 0 < Real.log N := by linarith only [K15.huge hn]
  rw [R64A01.price hn]
  linarith only [Tail70.moments hn, reserve hn he, R71A08.anchor_full_tight hn he,
    R66A08.pair01 hn he, R66A08.pair02 hn he, Rect64.pair11 hn he,
    Rect64.pair12 hn he, Rect64.pair22 hn he, R71A11.explicit_all_refined hn he,
    R71A09.side_explicit hn he, R70A16.tri01 hn he, R70A16.tri10 hn he,
    R70A16.cube1 hn he, R70A16.tri12 hn he, R70A16.tri20 hn he,
    R70A16.tri21 hn he, hp, div_pos hp hl, Band55.total_nonneg N]

theorem raw (hn : threshold ≤ N) (he : Even N) :
    63.84305664619988 * H N + 232.190749692 * (H N / Real.log N) +
      5.3207547 * Third58.refund N - 11.840306 * Base58.triples N -
      16.7501726 * Quartic70.fourth N - 419 * totalErr N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  rw [← BP16.ledger hn]
  linarith only [R70A12.root_singles hn he, net hn he, hm, Band55.total_nonneg N]

-- The net coefficient on the fourth moment is negative after applying 4/11.
theorem refund_part (hn : threshold ≤ N) :
    4 / 11 * Quartic70.fourth N ≤ Third58.refund N := by
  rw [← fourth_eq]
  exact (le_max_left _ _).trans (R64A01.refund_floor hn)

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    63.56828303739644 * H N + 232.190749692 * (H N / Real.log N) <
      sumAP N (small N ordinary) (Joint.combined N) := by
  linarith only [raw hn he, refund_part hn, R71A14.bound_refined hn he,
    R71A10.explicit_sharp hn he, Band55.small_error hn hb, P13.hpos (above hn)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.709895346249121 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  have hp := P13.hpos (above hn)
  have hl : 0 < Real.log N := by linarith only [K15.huge hn]
  linarith only [lower hn he hb, hp, div_pos hp hl]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N → Joint.Pooled N 1.709895346249121 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact pooled hn he hb

-- Peak66.pending already subtracts the full refund. Keep that term in raw.
theorem paid_of_pending (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Peak66.pending N ≤ 63.56443618 * H N) : Ledger65.Paid N := by
  have hi := Ledger65.invariant N false
  unfold Budget64.S at hi
  unfold Ledger65.Paid
  unfold Peak66.pending at h
  have hp := P13.hpos (above hn)
  linarith only [h, hi, raw hn he, R71A10.explicit_sharp hn he, R71A14.bound_refined hn he,
    Band55.small_error hn hb, mul_lt_mul_of_pos_right margin.2 hp, hp]

theorem count_of_pending (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Peak66.pending N ≤ 63.56443618 * H N) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) :=
  Ledger65.count hn (paid_of_pending hn he hb h)

end Article169.MomentTail74
