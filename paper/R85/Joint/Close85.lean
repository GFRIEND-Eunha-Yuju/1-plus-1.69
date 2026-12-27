import A85N06
import A85N11
import A85N05
import A85N08
import A85N09
import A85N12
import A85N15
import A85N17
import Major85

/-! A common numerical budget for the improved 190-row sieve and two
independently justified returns. We take the larger return, so no overlap
between their supports is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Close85
open Real Charge55
variable {N : ℕ}

theorem rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.699998 ∧ 66.623022643200101611 * H N < Budget64.S N ∧
    Joint.Pooled N 1.540187590371139584 ∧ Budget64.rowFee N < 1.540187590371139584 := by
  rw [← Nero.e] at hn
  exact ⟨Prime82.pooled N he hn,A85N17.positive hn he,A85N17.improved hn he⟩

def extra (N : ℕ) := max (A85N09.gain N) (A85N08.credit N)
def limit (N : ℕ) := 66.622960736556101611 * H N +
  66.626403365276472309 * (H N / log N) + A85N17.retained N + A85N17.rest N +
  extra N - 2 * (H N / 10^143)

theorem margin (hn : threshold ≤ N) (he : Even N) :
    limit N < Close83.rowBill N +
      18 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have hs := (A85N17.compare hn he).trans_lt (A85N17.signed hn he)
  have ha := A85N08.account hn
  unfold A85N17.strengthened at hs
  unfold A85N08.net Close83.rowBill at ha
  unfold limit extra Close83.rowBill
  rcases le_total (A85N09.gain N) (A85N08.credit N) with h|h
  · rw [max_eq_right h]; linarith only [hs,ha]
  rw [max_eq_left h]
  linarith only [hs,A85N09.account hn]

theorem lower (hn : threshold ≤ N) (he : Even N) :
    66.622960736556101610 * H N < limit N := by
  have hp := P13.hpos (above hn)
  have hx : 0 < extra N := (A85N09.gain_pos hn).trans_le (le_max_left _ _)
  unfold limit
  linarith only [hp,hx,A85N17.retained_nn hn he,A85N17.rest_nn N,
    div_nonneg hp.le (log_natCast_nonneg N)]

def marked (N : ℕ) := A85N08.fees N + A85N08.reserve N + A80N06.Reserve.payment N +
  A85N08.book N - A85N08.hold N

theorem marked_bound (hn : threshold ≤ N) (he : Even N) :
    Close83.rowBill N ≤ 60.603787118316512901879853813 * H N + marked N := by
  unfold Close83.rowBill marked
  linarith only [A85N08.rowBill_upper hn he]

def pairLimit (N : ℕ) := 0.2009707331245437 * H N +
  6.191978599049586524147227031460674157 * (H N / log N) + A85N15.refunds N

def rankLimit (N : ℕ) := 0.199791423265933046 * H N +
  6.188800375842063396 * (H N / log N) + A85N12.rankCredit N

def shortLimit (N : ℕ) := Close83.islandLimit N - 0.00074400006032000745 * H N +
  A85N12.sharedCredit N

def compact (N : ℕ) := A81N14.residual N + (500/89)*(A85N11.rest N - A85N11.returned N) -
  2 * A78N17.plus00 N - A80N19.offGain80 N - A85N12.saved N

/-- Both steps use the corrected estimate. No fee for the uncorrected
sum of absolute errors remains, even when a Page candidate exists. -/
theorem compact_margin (hn : threshold ≤ N) (he : Even N) :
    0.00166853196351730 * H N + 6.189014563191332844 * (H N / log N) <
      compact N + ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := A85N12.rank_margin hn he
  unfold B81N14.remaining at h
  unfold compact
  linarith only [h,A85N11.higher hn he,P13.hpos (above hn)]

def eighth (N : ℕ) := A85N06.cost N + B81N19.remain N

def Remaining (N : ℕ) : Prop :=
  Close83.rowBill N ≤ limit N ∨ Window78.cost N ≤ pairLimit N ∨
  B81N14.remaining N ≤ rankLimit N ∨ A81N14.residual N ≤ shortLimit N ∨
  compact N ≤ 0.00166853196351730 * H N ∨ eighth N ≤ 2.35179282 * H N ∨
  Close84.Remaining N

theorem point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases h with h|h|h|h|h|h|h
  · linarith only [h,margin hn he]
  · exact A85N15.count hn he h
  · unfold rankLimit at h
    linarith only [h,A85N12.rank hn he]
  · unfold shortLimit Close83.islandLimit at h
    linarith only [h,A85N12.island_short hn he]
  · linarith only [h,compact_margin hn he,
      div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]
  · unfold eighth at h
    linarith only [h,A85N06.margin hn he]
  exact Close84.point hn he h

theorem sufficient (hn : threshold ≤ N) (he : Even N)
    (h : Pool76.bill N - Ledger77.refund N ≤ 66.622960736556101610 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  point hn he (.inl (le_trans h (lower hn he).le))

theorem marked_sufficient (hn : threshold ≤ N) (he : Even N)
    (h : marked N ≤ 6.019173618239588708120146187 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply sufficient hn he
  change Close83.rowBill N ≤ _
  linarith only [h,marked_bound hn he]

theorem product (hn : threshold ≤ N) (he : Even N)
    {z : ℕ} {a : ℕ → ℝ} (ha : Product85.Upper N z a) :
    Close83.rowBill N ≤ A85N05.other N + 18 *
      min (A85N05.limit N) (Product85.price N z a) := by
  rw [A85N05.bill_eq hn]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_min (A85N05.direct hn he) (Product85.sieve hn he ha)) (by norm_num))

theorem via_sieve (hn : threshold ≤ N) (he : Even N)
    {z : ℕ} {a : ℕ → ℝ} (ha : Product85.Upper N z a)
    (h : A85N05.other N + 18 * min (A85N05.limit N) (Product85.price N z a) ≤ limit N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  point hn he (.inl ((product hn he ha).trans h))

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

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    6.019173618239588708120146187 * H N < marked N ∧
    limit N < Close83.rowBill N ∧
    pairLimit N < Window78.cost N ∧ rankLimit N < B81N14.remaining N ∧
    shortLimit N < A81N14.residual N ∧
    0.00166853196351730 * H N < compact N ∧ 2.35179282 * H N < eighth N ∧
    ¬ Close84.Remaining N := by
  have h : ¬ Remaining N := fun h => (not_lt.mpr hd) (point hn he h)
  unfold Remaining at h
  push Not at h
  exact ⟨lt_of_not_ge fun h => (not_lt.mpr hd) (marked_sufficient hn he h),h⟩

#print axioms rows
#print axioms product
#print axioms marked_sufficient
#print axioms obstruction
#print axioms printed
#print axioms public_point
end Article169.Close85
