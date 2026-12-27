import R74RefundPooled
import Triples74

/-! A 144-cell triple price with the marked fourth-moment credit.
Only the cost of the first-band triple is replaced. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.R74MarkedGrid
open Finset Filter Real Sift Charge55 Duo55
variable {N : ℕ}

theorem shared (hn : threshold ≤ N) (he : Even N) :
    9.7607042328785646352574626 * H N + 2.69673276694921499878 * (H N / log N) +
      4.17101454142033574385608 * (T09.X N * Q11.density (small N ordinary)) +
      3.169811299999 * R70A12.markedErr N - 404.54593981000418 * totalErr N ≤
        sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← BP16.ledger hn]
  linarith only [R74RefundPooled.net hn he, R70A12.root_complement hn he,
    R70A12.singles_marked hn he, Triples74.triples_mass hn he,
    R74TriplePooled.all_mass hn he]

theorem raw (hn : threshold ≤ N) (he : Even N) :
    63.576547535332984717296842665749736 * H N +
      56.512576069349819237516925645667696619934250264 * (H N / log N) +
      3.169811299999 * R70A12.markedErr N - 404.54593981000418 * totalErr N ≤
        sumAP N (small N ordinary) (Joint.combined N) := by
  linarith only [shared hn he, R71A08.base_tight hn he]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    63.57654753533298471729 * H N + 56.51257606934981923 * (H N / log N) <
      sumAP N (small N ordinary) (Joint.combined N) := by
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [raw hn he, hm, Band55.small_error hn hb, hp,
    div_nonneg hp.le (log_natCast_nonneg N)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.7094362074748683 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  have hp := P13.hpos (above hn)
  linarith only [lower hn he hb, hp, div_nonneg hp.le (log_natCast_nonneg N)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    Joint.Pooled N 1.7094362074748683 ∧ Budget64.rowFee N ≤ 1.7094362074748683 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  have h := pooled hn he hb
  exact ⟨h, (Budget64.exact_rows hn _).mp h⟩

theorem gap :
    (1.70943624297772586 : ℝ) - 1.7094362074748683 = 0.00000003550285756 ∧
    0.1698877345476293982 < R - 18 * 1.699998 - 63.57654753533298471729 ∧
    R - 18 * 1.699998 - 63.57654753533298471729 < 0.1698877345476293983 := by
  norm_num [R]

theorem count_of_bill (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Sharp54.bill N ≤ 63.57648562867098471728 * H N + 56.51257606934981923 * (H N / log N)) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  apply Ledger65.count hn
  have hi := Ledger65.invariant N false
  unfold Budget64.S at hi
  unfold Ledger65.Paid
  have hp := P13.hpos (above hn)
  linarith only [h, hi, lower hn he hb, mul_lt_mul_of_pos_right margin.2 hp, hp]

end Article169.R74MarkedGrid
