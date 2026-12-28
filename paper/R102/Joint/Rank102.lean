import A102N01
import A102N02
import A102N04
import A102N13
import Gap101
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.Rank102
open Finset Real Sift Charge55 Angle Tables Pricing
open A99N13 (gain diagonal tailDebt)
open Rank101 (last lower)
variable {N : ℕ}

theorem transfer (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (13.0783838851556698351940489660047764142479 * H N + Rank100.credits N + Rank101.newCredit N +
        A102N13.recovered N - tailDebt N - reduced N (charge N) 3) / 18 < (D b170 N:ℝ) := by
  have h := A102N13.joint hn he
  rw [P01.split b170,Nat.cast_add,A99N13.rank_eq] at h
  unfold Rank100.credits A98N14.credit
  linarith only [h,A100N05.two hn he,P13.hpos (above hn)]

def rebate3 (N : ℕ) := max (17.982 * A102N02.unspent N)
  (max (A102N02.refund N - 0.077562285220832102064125307851512904 * H N)
    (A102N02.bonus N - 0.03589638248 * H N))
def rebate4 (N : ℕ) := max (A102N04.Switch.refund N)
  (max (A102N04.refund N - 0.302407509611 * H N) (A101N04.refund N - 0.366894229429 * H N))

theorem three (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 3 + A101N02.best N + rebate3 N ≤
      lower N + 7.667635209058620051999174504497952896443 * H N := by
  rw [rebate3,add_max,max_le_iff]
  constructor
  · rw [A100N02.rank_exact,Rank101.lower]
    linarith only [A102N01.remainder_bound_sharp hn he,A102N02.high hn he]
  rw [add_max,max_le_iff]
  exact ⟨by linarith only [A102N02.rank3 hn he],by linarith only [A102N02.sharp_rank3 hn he]⟩

theorem four (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 4 + rebate4 N ≤ 1.026174633708 * H N := by
  rw [rebate4,add_max,max_le_iff]
  refine ⟨A102N04.Switch.rank4_refund hn he,?_⟩
  rw [add_max,max_le_iff]
  exact ⟨by linarith only [A102N04.rank4_refund hn he],by linarith only [A101N04.rank4_refund hn he]⟩

def available (N : ℕ) := 5.4398363882277304144796793176078091035569 * H N +
  Rank101.credits N + A102N13.recovered N + rebate3 N + rebate4 N

theorem improved (hn : threshold ≤ N) (he : Even N) :
    Rank101.available N + 0.08413622 * H N < available N := by
  unfold Rank101.available available
  have h3 : 0 ≤ rebate3 N :=
    le_max_of_le_left (mul_nonneg (by norm_num) (A102N02.unspent_nn hn he))
  have h4 : A101N04.refund N - 0.366894229429 * H N ≤ rebate4 N :=
    le_max_of_le_right (le_max_right _ _)
  linarith only [h3,h4,A102N13.recovered_pos hn he,P13.hpos (above hn)]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (available N - lower N - last N) / 18 < (D b170 N:ℝ) := by
  unfold available Rank101.credits
  linarith only [transfer hn he,three hn he,four hn he,Rank101.tail N]

#print axioms improved
#print axioms margin
end Article169.Rank102

