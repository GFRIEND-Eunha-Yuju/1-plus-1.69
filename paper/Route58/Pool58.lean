import Route58.Third58
import Route58.N05
import Route58.N12
import Route58.N06
import Route58.N16
import Route58.N17

/-! A third-order bound on the signed sum, with an explicit nonnegative refund. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.Pool58
open Finset Sift Tables Filter Book52 Third58
variable {N : ℕ}

theorem raw (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    49.175831915007 * H N + 5.3207547 * refund N + BN16.refund N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  refine lt_of_lt_of_le ?_ (BN16.ledger hn)
  linarith only [Integrated56.root hn he hb, BE15.singles hn he hb,BN17.explicit000 hn he,
    BN05.pair_bound hn he, Band55.small_error hn hb,P13.hpos (above hn)]

theorem full (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    49.95247574361 * H N + 5.3207547 * refund N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  linarith only [raw hn he hb,BN16.refund_lower hn he hb,P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    49.95247574361 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  have hr : 0 ≤ refund N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith only [full hn he hb,hr]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 2.466329085 := by
  refine ⟨(small N ordinary).card,?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [lower hn he hb,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    49.95247574361 * H N < sumAP N (small N ordinary) (Joint.combined N) ∧
    Joint.Pooled N 2.466329085 ∧
    (OffDiagonal.count N : ℝ) ≤ 5.71652 * H N ∧
    Top.total N + 18 * (OffDiagonal.count N : ℝ) + BG12.credit N ≤ 197.534851019062 * H N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold,BN06.eventual] with N hb hn ho he
  exact ⟨lower hn he hb,pooled hn he hb,(ho he).1,BN12.joint_sharp hn he hb⟩

theorem gap (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + BG12.credit N + 5.3207547 * refund N -
      sumAP N (small N ordinary) (Joint.combined N) < 147.582375275452 * H N := by
  linarith only [full hn he hb,BN12.joint_sharp hn he hb]

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Sharp54.bill N - 5.3207547 * refund N ≤ 49.95241383696 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold Sharp54.bill at h
  exact lt_of_lt_of_le (by linarith only [h,full hn he hb,P13.hpos (above hn)])
    (Sharp54.account hn)

end Article169.Pool58
