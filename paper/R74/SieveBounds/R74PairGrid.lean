import Pair74
import Tail74
import Triples74
import R70A12
import R70A16
import R71A08
import R71A09
import R71A11

/-!
# A signed lower bound from four reserved pairs and the 144-cell triple bound

This calculation uses the four pair estimates directly. It is independent
of the previously assembled estimates in Pool74 and Count74. The concluding
parameter of Joint.Pooled describes row error. The exponent remains b170.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
open scoped Classical
namespace Article169.R74PairGrid
open Finset Filter Real Sift Charge55 Duo55
variable {N : ℕ}

theorem reserve (hn : threshold ≤ N) (he : Even N) :
    2.112527563371992076 * H N - 48.0335616 * totalErr N ≤ Tail74.reserve N := by
  have h4 := Pair74.lower hn he (by decide : 3 ≤ 4) (by decide)
  have h5 := Pair74.lower hn he (by decide : 3 ≤ 5) (by decide)
  have h6 := Pair74.lower hn he (by decide : 3 ≤ 6) (by decide)
  have h7 := Pair74.lower hn he (by decide : 3 ≤ 7) (by decide)
  norm_num [Pair74.rate, List.getD] at h4 h5 h6 h7
  unfold Tail74.reserve
  linarith only [h4, h5, h6, h7]

private theorem all_mass (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) ≤
      0.025164090197377 * (T09.X N * Q11.density (small N ordinary)) +
      3 * totalErr N := by
  rw [BG17.moments_eq hn]
  exact (BM17.sieve hn he (Subset.refl _)).trans
    (add_le_add (R71A11.main_all_refined hn he) le_rfl)

/-- The difference between the 144-cell cap and the actual first-band triples. -/
def unused (N : ℕ) : ℝ :=
  0.00160891918284432 * (T09.X N * Q11.density (small N ordinary)) +
    3 * totalErr N - Base58.triples N

theorem unused_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ unused N :=
  sub_nonneg.mpr (Triples74.triples_mass hn he)

def bonus (N : ℕ) : ℝ :=
  55.9693683265151958491167262140640071610207185495416 * (H N / log N) +
    5.3207547 * Third58.refund N + 3.169811299999 * R70A12.markedErr N +
    35.7946184 * unused N

theorem bonus_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ bonus N := by
  have hF : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold bonus
  linarith only [hF, hm, unused_nonneg hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- Use the same mass in the anchor, root, singles and both triple bounds. -/
theorem shared (hn : threshold ≤ N) (he : Even N) :
    9.076109170421324793946633 * H N +
      4.337924202956641294216645352 * (T09.X N * Q11.density (small N ordinary)) +
      5.3207547 * Third58.refund N + 3.169811299999 * R70A12.markedErr N +
      35.7946184 * unused N - 469.11068400000018 * totalErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) -
      3 * totalErr N ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    R70A08.price00 hn he
  unfold unused Budget64.S
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [Tail74.moments hn, reserve hn he, h00,
    R66A08.pair01 hn he, R66A08.pair02 hn he,
    Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he,
    R71A09.side_explicit hn he, R70A16.tri01 hn he, R70A16.tri10 hn he,
    R70A16.cube1 hn he, R70A16.tri12 hn he, R70A16.tri20 hn he, R70A16.tri21 hn he,
    R70A12.root_complement hn he, R70A12.singles_marked hn he, all_mass hn he]

theorem finite (hn : threshold ≤ N) (he : Even N) :
    65.0454774969924900113899303792814504584 * H N + bonus N -
      469.11068400000018 * totalErr N ≤ Budget64.S N := by
  unfold bonus
  linarith only [shared hn he, R71A08.base_tight hn he]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    65.04547749699249001138 * H N < Budget64.S N := by
  linarith only [finite hn he, bonus_nonneg hn he, Band55.small_error hn hb,
    P13.hpos (above hn)]

/-- Explicit use of the requested R70A06.sieve line. The weighted average
is valid because both estimates bound the very same sum. -/
theorem blend (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    63.74747219020361277449 * H N < Budget64.S N := by
  have hF : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hu : 0 ≤ H N / log N := div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)
  have ha : 63.55007967811129503801 * H N < Budget64.S N := by
    unfold Budget64.S
    linarith only [R70A06.sieve hn he, Triples74.explicit_tight hn he, hF, hu,
      Band55.small_error hn hb, P13.hpos (above hn)]
  have hw := add_lt_add
    (mul_lt_mul_of_pos_left ha (by norm_num : (0:ℝ) < 0.868))
    (mul_lt_mul_of_pos_left (lower hn he hb) (by norm_num : (0:ℝ) < 0.132))
  linarith only [hw, P13.hpos (above hn)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.627828987382673562 ∧ Joint.Pooled N 1.699998 := by
  have hl := lower hn he hb
  have ha := blend hn he hb
  unfold Budget64.S at hl ha
  constructor
  · refine ⟨(small N ordinary).card, ?_⟩
    rw [Joint.full_lower]
    unfold R
    linarith only [hl, P13.hpos (above hn)]
  · refine ⟨(small N ordinary).card, ?_⟩
    rw [Joint.full_lower]
    unfold R
    linarith only [ha, P13.hpos (above hn)]

/-- No assumed distribution estimate and no effective threshold for Uniform. -/
theorem eventual :
    ∀ᶠ N : ℕ in atTop, Even N →
      65.04547749699249001138 * H N < Budget64.S N ∧
      Joint.Pooled N 1.627828987382673562 ∧ Joint.Pooled N 1.699998 ∧
      Budget64.rowFee N ≤ 1.627828987382673562 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  obtain ⟨hp, ht⟩ := pooled hn he hb
  exact ⟨lower hn he hb, hp, ht, (Budget64.exact_rows hn _).mp hp⟩

theorem target :
    ∀ᶠ N : ℕ in atTop, Even N → Joint.Pooled N 1.699998 :=
  eventual.mono fun _ h he ↦ (h he).2.2.1

/-- The actual angular and exclusion costs are retained. -/
theorem count_with_bill (hn : threshold ≤ N) (he : Even N) :
    65.04547749699249001138 * H N + bonus N - 469.11068400000018 * totalErr N -
      Sharp54.bill N < 18 * (D b170 N : ℝ) := by
  have h := finite hn he
  unfold Budget64.S at h
  unfold Sharp54.bill
  linarith only [h, Sharp54.account hn, P13.hpos (above hn)]

theorem count_of_bill (hn : threshold ≤ N) (he : Even N)
    (hb : Sharp54.bill N + 469.11068400000018 * totalErr N ≤
      65.04541559034849001138 * H N + bonus N) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  linarith only [count_with_bill hn he, hb]

end Article169.R74PairGrid

