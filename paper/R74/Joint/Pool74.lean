import Pair74
import Tail74
import R71A08
import R71A09
import R71A10
import R71A11
import R70A16
import R70A12

/-! Simultaneous signed sieve. Preserve the unused triple allowance for
the joint count and rank estimates. No prime distribution hypothesis in
the eventual statements. The argument of Pooled is a row allowance. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
open scoped Classical
namespace Article169.Pool74
open Finset Filter Sift Charge55
variable {N : ℕ}

theorem reserve_lower (hn : threshold ≤ N) (he : Even N) :
    2.112527563371992076 * H N - 48.0335616 * totalErr N ≤ Tail74.reserve N := by
  have h4 := Pair74.lower hn he (by decide : 3 ≤ 4) (by decide)
  have h5 := Pair74.lower hn he (by decide : 3 ≤ 5) (by decide)
  have h6 := Pair74.lower hn he (by decide : 3 ≤ 6) (by decide)
  have h7 := Pair74.lower hn he (by decide : 3 ≤ 7) (by decide)
  norm_num [Pair74.rate, List.getD] at h4 h5 h6 h7
  unfold Tail74.reserve
  linarith only [h4,h5,h6,h7]

def slack (N : ℕ) : ℝ := 0.0207588755618 * H N + 3 * totalErr N - Base58.triples N

theorem slack_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ slack N :=
  sub_nonneg.mpr (R71A10.explicit_sharp hn he)

theorem net (hn : threshold ≤ N) (he : Even N) :
    9.3990440053920640328289776 * H N +
      2.4845764582576093904840845060330576554 * (H N / Real.log N) +
      30.4738637 * slack N - 435.1484199 * totalErr N ≤
    BP16.refund N - Base58.weighted N := by
  rw [R64A01.price hn]
  unfold slack
  linarith only [Tail74.moments hn, reserve_lower hn he,
    R71A08.anchor_full_tight hn he, R66A08.pair01 hn he, R66A08.pair02 hn he,
    Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he,
    R71A11.explicit_all_refined hn he, R71A09.side_explicit hn he,
    R70A16.tri01 hn he, R70A16.tri10 hn he,
    R70A16.cube1 hn he, R70A16.tri12 hn he, R70A16.tri20 hn he,
    R70A16.tri21 hn he]

theorem raw (hn : threshold ≤ N) (he : Even N) :
    65.0454754579739015423689776 * H N +
      234.6753261502576093904840845060330576554 * (H N / Real.log N) +
      5.3207547 * Third58.refund N + 3.169811299999 * R70A12.markedErr N +
      35.7946184 * slack N - 469.11068400000018 * totalErr N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← BP16.ledger hn]
  have h := net hn he
  unfold slack at h ⊢
  linarith only [h, R70A12.root_singles hn he]

theorem full (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    65.04547545797390 * H N +
      234.6753261502576093904840845060330576554 * (H N / Real.log N) +
      5.3207547 * Third58.refund N + 3.169811299999 * R70A12.markedErr N +
      35.7946184 * slack N < sumAP N (small N ordinary) (Joint.combined N) := by
  linarith only [raw hn he, Band55.small_error hn hb, P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    65.04547545797390 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hr : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hq : 0 ≤ H N / Real.log N :=
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [full hn he hb, hm, hr, hq, slack_nonneg hn he]

theorem pooled_of_le (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    {f : ℝ} (hf : 1.627829100662 ≤ f) : Joint.Pooled N f := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  have hp := P13.hpos (above hn)
  linarith only [lower hn he hb, hp, mul_le_mul_of_nonneg_right hf hp.le]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    65.04547545797390 * H N < sumAP N (small N ordinary) (Joint.combined N) ∧
    Joint.Pooled N 1.627829100662 ∧ Joint.Pooled N 1.699998 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨lower hn he hb, pooled_of_le hn he hb le_rfl, pooled_of_le hn he hb (by norm_num)⟩

theorem pooled : ∀ᶠ N : ℕ in atTop, Even N → Joint.Pooled N 1.699998 :=
  eventual.mono fun _ h he ↦ (h he).2.2

end Article169.Pool74
