import Route59.P06
import Route59.P08
import Route59.P12
import Route59.P16
import Route59.P17
import Route59.Window59
import Route59.Merged59

/-! Combine the actual second and third moments in the full signed sieve.
Both count reductions retain the missing analytic estimates as hypotheses. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4800000
open scoped Classical
namespace Article169.Pool59
open Finset Filter Sift Tables Book52
variable {N : ℕ}

theorem rebate (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    6.699855912831 * H N < BP16.refund N := by
  linarith only [BP16.moments hn,BG08.explicit_lower hn he,BP08.explicit_lower hn he,
    BP17.explicit000 hn he,BP17.explicit_all hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem full (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    55.87604445293 * H N + 5.3207547 * Third58.refund N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← BP16.ledger hn]
  linarith only [Integrated56.root hn he hb,BE15.singles hn he hb,BN05.pair_bound hn he,
    BP17.explicit000 hn he,Band55.small_error hn hb,rebate hn he hb,P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    55.87604445293 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  have h : 0 ≤ Third58.refund N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith only [full hn he hb,h]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 2.137241935 := by
  refine ⟨(small N ordinary).card,?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [lower hn he hb,P13.hpos (above hn)]

theorem gap (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + 5.3207547 * Third58.refund N -
      sumAP N (small N ordinary) (Joint.combined N) < 140.14787854707 * H N := by
  linarith only [full hn he hb,BP12.joint_sharp hn he hb]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    55.87604445293 * H N < sumAP N (small N ordinary) (Joint.combined N) ∧
    Joint.Pooled N 2.137241935 ∧
    (OffDiagonal.count N : ℝ) ≤ 5.25675948 * H N ∧
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤ 196.023923 * H N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold,BP06.eventual] with N hb hn ho he
  exact ⟨lower hn he hb,pooled hn he hb,(ho he).1,BP12.joint_sharp hn he hb⟩

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Sharp54.bill N - 5.3207547 * Third58.refund N ≤ 55.87598254628 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold Sharp54.bill at h
  exact lt_of_lt_of_le (by linarith only [h,full hn he hb,P13.hpos (above hn)])
    (Sharp54.account hn)

def sufficient (N : ℕ) : Prop :=
  Sharp54.bill N - 5.3207547 * Third58.refund N ≤ 55.87598254628 * H N ∨
  Shift59.shiftedNet N 0.2945 ≤ 0.72973934188 * H N

theorem combine (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : sufficient N) : (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases h with h|h
  · exact count hn he hb h
  · exact Shift59.count hn he hb h (by norm_num [Band59.index,b170])

theorem eventual_count : ∀ᶠ N : ℕ in atTop, Even N → sufficient N →
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact combine hn he hb

theorem article (h : ∀ N, Even N → threshold ≤ N →
    Prefix54.Uniform N ∧ sufficient N) : Statement312 := by
  intro N he hn
  exact combine hn he (h N he hn).1 (h N he hn).2

end Article169.Pool59
