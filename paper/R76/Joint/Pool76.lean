import A76N06
import A76N17
import A76N20

/-! Lower the row allowance. Combine the new lower bound for S, the
signed losses, and the upper estimate on ranks five through seven. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.Pool76
open Finset Sift Base57 BQ16 Anchor57 Charge55
variable {N p : ℕ}

open Filter

theorem floor (hn : threshold ≤ N) (he : Even N) :
    65.057013867218609260 * H N - 55.334241100001585040524 * totalErr N ≤
      Budget64.S N := A76N17.floor_bound hn he

theorem pooled_of_error (hn : threshold ≤ N) (he : Even N)
    (h : totalErr N ≤ 0.023684766814990394 * H N) : Joint.Pooled N 1.699998 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  have hs := floor hn he
  unfold Budget64.S at hs
  unfold R
  linarith only [hs,h,P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    65.057013867218609259 * H N < Budget64.S N := by
  linarith only [floor hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.627188077925666937 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  have hs := lower hn he hb
  unfold Budget64.S at hs
  unfold R
  linarith only [hs,P13.hpos (above hn)]

def bill (N : ℕ) := Sharp54.bill N - A76N20.negative N

theorem count (hn : threshold ≤ N) (he : Even N) :
    65.057013867218609259 * H N - 55.334241100001585040524 * totalErr N -
      bill N < 18 * (D b170 N:ℝ) := by
  unfold bill
  linarith only [floor hn he,A76N20.account hn,P13.hpos (above hn)]

def low (N : ℕ) := Next75A10.low N + 18 * (OffDiagonal.count N:ℝ) -
    J07a.credit N - V17.saving N - A76N06.credits N - A76N20.negative N

theorem low_count (hn : threshold ≤ N) (he : Even N) :
    45.037551400448609259 * H N - 453.249339100001585040524 * totalErr N -
      low N < 18 * (D b170 N:ℝ) := by
  have h := count hn he
  have hh := A76N06.bill hn he
  unfold A76N06.low at hh
  unfold bill at h
  unfold low
  linarith only [h,hh]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    65.057013867218609259 * H N < Budget64.S N ∧
    Joint.Pooled N 1.627188077925666937 ∧
    65.057013867218609258 * H N - bill N < 18 * (D b170 N:ℝ) ∧
    45.037551400448609258 * H N - low N < 18 * (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  have hp := P13.hpos (above hn)
  have hs := Band55.small_error hn hb
  exact ⟨lower hn he hb,pooled hn he hb,by linarith only [hp,hs,count hn he],
    by linarith only [hp,hs,low_count hn he]⟩

#print axioms eventual
#print axioms pooled_of_error
end Article169.Pool76
