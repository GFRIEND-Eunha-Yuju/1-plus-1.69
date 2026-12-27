import Effective78

/-! Sufficient inequalities at the article threshold and necessary
conditions on any sufficiently large even counterexample. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
open scoped Classical
namespace Article169.Close78
open Finset Charge55 Filter
variable {N : ℕ}

def retained (N : ℕ) : Prop :=
  Pair77.cost N + (OffDiagonal.count N:ℝ) + 30.244 * totalErr N ≤
    5.36211087412325264 * H N + 6.04386807470544197 * (H N / Real.log N) + Window78.credit N

theorem extends_pair (hn : threshold ≤ N) (h : Pair77.bound N) : retained N := by
  unfold Pair77.bound at h
  unfold retained
  have hp := P13.hpos (above hn)
  linarith only [h,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),Band55.total_nonneg N,
    Window78.credit_nonneg N]

def Remaining (N : ℕ) : Prop :=
  Window78.shortNet N + 29.528529 * totalErr N ≤
    0.00185884849041234 * H N + 0.63745000412080076 * (H N / Real.log N) ∨
  Cover78.net N + A78N09.net N + 4.475 * totalErr N ≤
    0.07510021267386996 * H N + 5.53573939858681188 * (H N / Real.log N) + A78N09.credit N ∨
  Window78.cost N + A78N09.net N + 29.983 * totalErr N ≤
    0.17483929937046230 * H N + 6.16568954546229764 * (H N / Real.log N) +
      Window78.credit N + A78N09.credit N ∨
  Pair77.cost N + A78N09.net N + 30.244 * totalErr N ≤
    0.10867246543788333 * H N + 6.04386807470544197 * (H N / Real.log N) +
      Window78.credit N + A78N09.credit N ∨
  retained N ∨
  Sieve76.marked N + 45.556006900000635560069 * totalErr N ≤
    20.614943465846571334027 * H N + Ledger77.refund N + A77N10.bonus N ∨
  Close77.Remaining N

theorem point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases h with h|h|h|h|h|h|h
  · refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
      (show Band59.index ≤ b170 by norm_num [Band59.index,b170])))
    linarith only [h,Window78.short hn he]
  · linarith only [h,Effective78.other_count hn he]
  · linarith only [h,(Window78.effective hn he).1]
  · linarith only [h,(Window78.effective hn he).2]
  · unfold retained at h
    linarith only [h,Window78.earlier hn he]
  · linarith only [h,A78N06.marked hn he]
  · exact Close77.point hn he h

theorem printed (h : ∀ N : ℕ, Even N → threshold ≤ N → Remaining N) : Statement312 :=
  fun N he hn ↦ point hn he (h N he hn)

theorem public_point (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N)
    (h : Remaining N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D GoldbachBelowTwo.b170 N:ℝ) ∧
    GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  rw [← Nero.e] at hn
  rw [← Nero.h, ← Nero.d]
  have hd := point hn he h
  exact ⟨hd,(Nero.positive b170 N).mp (positive_count (above hn) (by norm_num) hd)⟩

theorem obstruction : ∀ᶠ N : ℕ in atTop, Even N →
    (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N →
    0.07510021267386996 * H N + A77N09.gain N < ((Balance78.rows N).card:ℝ) ∧
    0.07510021267386996 * H N + 5.53573939858681188 * (H N / Real.log N) +
      A78N19.improvement N < Cover78.net N ∧
    0.17483929937046230 * H N + Window78.credit N + A78N19.improvement N < Window78.cost N ∧
    0.10867246543788333 * H N + Window78.credit N + A78N19.improvement N < Pair77.cost N ∧
    0.00185884849041233 * H N < Window78.shortNet N ∧
    20.614943465846571334026 * H N + Ledger77.refund N + A77N10.bonus N + A78N06.saving N <
      Sieve76.marked N := by
  filter_upwards [eventually_ge_atTop threshold,Cover78.support,Effective78.eventual_other,
    Window78.eventual,Prefix54.eventual,A78N06.eventual] with N hn hs ho hw hb hm he hd
  have hh := hs he
  have hx : Disjoint (Reduced77.other N) (Balance78.rows N) :=
    (Cover78.disjoint hn).mono_left sdiff_subset
  rw [card_union_of_disjoint hx,Nat.cast_add] at hh
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linarith only [hh,hd,Reduced77.split hn,Nat.cast_nonneg (α:=ℝ) (Band59.short N).card]
  · linarith only [ho he,hd]
  · linarith only [(hw he).1,hd,hq]
  · linarith only [(hw he).2,hd,hq]
  · have hj : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) :=
      Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
    linarith only [Window78.short hn he,hj,hd,hp,hq,Band55.small_error hn hb]
  · linarith only [hm he,hd]

#print axioms extends_pair
#print axioms obstruction
#print axioms printed
end Article169.Close78
