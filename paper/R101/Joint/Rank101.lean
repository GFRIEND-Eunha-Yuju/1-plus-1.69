import Projected101
import A101N01
import A101N02
import A101N03
import A101N04
import A101N13

/-! Joint charging of the two disjoint rank-three sectors, with the
fourth rank paid separately.  No presumed rank estimate enters the bound. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.Rank101
open Finset Real Sift Charge55 Angle Tables Pricing
open A99N13 (gain diagonal tailDebt)
open A100N02 (remainder)
variable {N : ℕ}

def newCredit (N : ℕ) := A101N13.cash N + A101N03.room N

theorem joint (hn : threshold ≤ N) (he : Even N) :
    65.49530989835885244812911104855999528904311801145647129 * H N +
      A98N14.returned N + gain N + Rank100.extra N + newCredit N <
    18 * (D12 N:ℝ) + Rows93.ranks N := by
  have hs := A101N03.signed_room hn he
  unfold A94N09.Pool.gain A95N09.Pool.uplift A93N09.gain A94N09.scale at hs
  unfold Rank100.extra gain A98N14.returned diagonal A94N09.scale newCredit
  linarith only [A101N13.net hn,hs,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem three (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (13.07838228953952445765080 * H N + Rank100.credits N + newCredit N -
        tailDebt N - reduced N (charge N) 3) / 18 < (D b170 N:ℝ) := by
  have h := joint hn he
  rw [P01.split b170,Nat.cast_add,A99N13.rank_eq] at h
  unfold Rank100.credits A98N14.credit
  linarith only [h,A100N05.two hn he,P13.hpos (above hn)]

def credits (N : ℕ) := Rank100.credits N + newCredit N + A101N02.best N

theorem gain_pos (hn : threshold ≤ N) (he : Even N) :
    Rank100.credits N < credits N := by
  unfold credits newCredit
  linarith only [A101N13.cash_nn N,A101N03.room_nn hn he,A101N02.best_pos hn he]

theorem high (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (8.636922250480904405651625495502047102 * H N + credits N -
        tailDebt N - A100N02.remainder N) / 18 < (D b170 N:ℝ) := by
  unfold credits
  linarith only [three hn he,A101N02.rank3 hn he]

def lower (N : ℕ) := A101N01.rest N

theorem projected (hn : threshold ≤ N) (he : Even N) :
    lower N ≤ Projected101.balance N - A101N01.cost N := by
  unfold lower
  linarith only [A101N01.split N,Projected101.estimate hn he]

theorem layer (hn : threshold ≤ N) (he : Even N) :
    A100N02.remainder N ≤ lower N + 3.310309801 * H N :=
  A101N01.remainder_bound hn he

theorem both (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (5.326612449480904405651625495502047102 * H N + credits N -
        tailDebt N - lower N) / 18 < (D b170 N:ℝ) := by
  linarith only [high hn he,layer hn he]

def last (N : ℕ) := ∑ j ∈ Ico 5 8, reduced N (charge N) j

theorem tail (N : ℕ) :
    tailDebt N + 1.055262345838680631284804856100985585752 * H N =
    reduced N (charge N) 4 + last N := by
  have h := A99N13.rank_eq N
  unfold Rows93.ranks at h
  rw [show Ico 3 8 = insert 3 (Ico 4 8 : Finset ℕ) by decide,
    sum_insert (by decide : 3 ∉ (Ico 4 8 : Finset ℕ)),
    show Ico 4 8 = insert 4 (Ico 5 8 : Finset ℕ) by decide,
    sum_insert (by decide : 4 ∉ (Ico 5 8 : Finset ℕ))] at h
  unfold last
  linarith only [h]

def available (N : ℕ) := 4.988805932182585036936430351603032687752 * H N + credits N + A101N04.refund N

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (available N - lower N - last N) / 18 <
      (D b170 N:ℝ) := by
  unfold available
  linarith only [both hn he,tail N,A101N04.rank4_refund hn he]

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N →
    lower N + last N ≤ available N) : Statement312 := by
  intro N he hn
  linarith only [margin hn he,h N he hn]

#print axioms joint
#print axioms three
#print axioms gain_pos
#print axioms margin
#print axioms article
end Article169.Rank101
