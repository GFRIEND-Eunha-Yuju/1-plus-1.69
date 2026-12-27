import MarkedReduction74
import R74PairGrid

/-!
Joint estimate. The row inequality contains +35.7946184 times the unused
triple allowance. The rank estimate contains -3 times the same quantity.
Eliminate it exactly before estimating the remaining costs.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 11000000
namespace Article169.JointRank74
open Filter Sift Charge55
variable {N : ℕ}

theorem pointwise (hn : threshold ≤ N) (he : Even N)
    (herr : totalErr N ≤ 0.00276915932938307454 * H N) :
    Joint.Pooled N 1.699998 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  change (R - 18 * 1.699998) * H N ≤ Budget64.S N
  unfold R
  linarith only [R74PairGrid.finite hn he, R74PairGrid.bonus_nonneg hn he,
    herr, P13.hpos (above hn)]

theorem fee (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Budget64.rowFee N < 1.62782898738267356134 := by
  have hp := P13.hpos (above hn)
  have hs : 65.0454774969924900113899 < Budget64.S N / H N := by
    rw [lt_div_iff₀ hp]
    linarith only [R74PairGrid.finite hn he, R74PairGrid.bonus_nonneg hn he,
      Band55.small_error hn hb, hp]
  unfold Budget64.rowFee R
  linarith only [hs]

theorem pooled : ∀ᶠ N : ℕ in atTop, Even N →
    ∀ er : ℝ, 1.62782898738267356134 ≤ er → Joint.Pooled N er := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he er her
  exact (Budget64.exact_rows hn er).mpr ((fee hn he hb).le.trans her)

theorem target : ∀ᶠ N : ℕ in atTop, Even N → Joint.Pooled N 1.699998 :=
  pooled.mono fun _ h he => h he _ (by norm_num)

def rowCredit (N : ℕ) : ℝ :=
  55.9693683265151958491167262140640071610207185495416 * (H N / Real.log N) +
    5.3207547 * Third58.refund N + 3.169811299999 * R70A12.markedErr N

def rowNet (N : ℕ) : ℝ :=
  65.04547749699249001138 * H N + rowCredit N -
    469.11068400000018 * totalErr N - Sharp54.bill N

def rankNet (N : ℕ) : ℝ :=
  0.658360829561892974279682432 * H N +
    0.666422255849401385566806518337971361168 * (H N / Real.log N) +
    MarkedRank74.saved N - (16.7307399 + 41/566 + 589/2547) * totalErr N - Reduction74.cost N

theorem rank (hn : threshold ≤ N) (he : Even N) :
    rankNet N - 3 * R74PairGrid.unused N < (D b170 N : ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170])))
  unfold rankNet R74PairGrid.unused
  linarith only [MarkedRank74.ranks hn he, Reduction74.price hn he, R71A08.base_tight hn he]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    3 * rowNet N + 35.7946184 * rankNet N < 89.7946184 * (D b170 N : ℝ) := by
  have h := R74PairGrid.count_with_bill hn he
  unfold R74PairGrid.bonus at h
  unfold rowNet rowCredit
  linarith only [h,rank hn he]

theorem count (hn : threshold ≤ N) (he : Even N)
    (h : 89.7946184 * ((3439258 : ℝ) / 10^12 * H N) ≤
      3 * rowNet N + 35.7946184 * rankNet N) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  linarith only [h,joint hn he]

theorem printed
    (h : ∀ N : ℕ, Even N → threshold ≤ N →
      MarkedReduction74.Remaining N ∨
      89.7946184 * ((3439258 : ℝ) / 10^12 * H N) ≤
        3 * rowNet N + 35.7946184 * rankNet N) : Statement312 := by
  intro N he hn
  rcases h N he hn with hc | hj
  · exact MarkedReduction74.count hn he hc
  · exact count hn he hj

end Article169.JointRank74
