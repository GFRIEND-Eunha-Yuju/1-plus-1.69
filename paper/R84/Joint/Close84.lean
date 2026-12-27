import Sieve84

/-! Convert the signed row estimate into a concrete budget on the
remaining count. Each term in the retained credit is used only once. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1700000
open scoped Classical
namespace Article169.Close84
open Real Charge55
variable {N : ℕ}

theorem rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.699998 ∧ 66.58371991338459 * H N < Budget64.S N ∧
    Joint.Pooled N 1.542371076 ∧ Budget64.rowFee N < 1.542371076 := by
  rw [← Nero.e] at hn
  exact ⟨Prime82.pooled N he hn,Sieve84.positive hn he,Sieve84.improved hn he⟩

def limit (N : ℕ) :=
  66.58365800674059 * H N + 66.587100635461 * (H N / log N) +
    Sieve84.saved N - 2 * (H N / 10^143)

theorem margin (hn : threshold ≤ N) (he : Even N) :
    limit N < Close83.rowBill N +
      18 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := Sieve84.signed hn he
  unfold limit Close83.rowBill
  unfold Sieve84.main at h
  linarith only [h,Ledger77.account hn]

theorem lower (hn : threshold ≤ N) (he : Even N) :
    66.583658006740589 * H N < limit N := by
  have hp := P13.hpos (above hn)
  unfold limit
  linarith only [hp,Sieve84.nonneg hn he,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem simultaneous (hn : threshold ≤ N) (he : Even N) :
    max (limit N) (Close83.rowLimit N) < Close83.rowBill N +
      18 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) :=
  max_lt (margin hn he) (Tight83.row_margin hn he)

def Remaining (N : ℕ) : Prop := Close83.rowBill N ≤ limit N ∨ Close83.Remaining N

theorem point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases h with h|h
  · linarith only [h,margin hn he]
  exact Close83.point hn he h

theorem sufficient (hn : threshold ≤ N) (he : Even N)
    (h : Pool76.bill N - Ledger77.refund N ≤ 66.583658006740589 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  point hn he (.inl (le_trans h (lower hn he).le))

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
    Joint.Pooled N 1.542371076 ∧ Budget64.rowFee N < 1.542371076 ∧
    66.583658006740589 * H N < Close83.rowBill N ∧
    max (limit N) (Close83.rowLimit N) < Close83.rowBill N ∧
    ¬ Close83.Remaining N ∧
    ((∃! t : A80N05.Pair × ℂ, Range83.Window N t.1 t.2) ∨
      Close83.Over N 0.20057475053654379483 0.001294515401382328 0.1997089978997789436) := by
  obtain ⟨hp,hf⟩ := Sieve84.improved hn he
  have ha : max (limit N) (Close83.rowLimit N) < Close83.rowBill N := by
    linarith only [hd,simultaneous hn he]
  exact ⟨hp,hf,lt_trans (lower hn he) ((max_lt_iff.mp ha).1),ha,
    fun h => (not_lt.mpr hd) (Close83.point hn he h),Close83.alternative hn he hd⟩

#print axioms rows
#print axioms simultaneous
#print axioms obstruction
#print axioms printed
#print axioms public_point
