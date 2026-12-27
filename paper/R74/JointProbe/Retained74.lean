import JointRank74

/-! Retain the panel surplus and the excess unused payment. The same
quantity appears only once in each route. The cubic slack cancels in
the joint inequality and is used separately in the rank-only bound. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 11000000
namespace Article169.Retained74
open Filter Finset Charge55 Sift
variable {N : ℕ}

def panelCredit (N : ℕ) : ℝ :=
  Panel74.surplus N +
  (Panel74.unused N - (0.000946797650831 * H N - 589/2547 * totalErr N)) +
  (R66A11.rankWeight N 3 + R66A11.rankWeight N 4 - Rank70.debit N)

theorem panel_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ panelCredit N := by
  have hp : 0 ≤ Panel74.surplus N :=
    sum_nonneg fun _ h => (R70A04.surplus_pos h).le
  unfold panelCredit
  linarith only [hp, Refund74.analytic hn he, Rank70.debit_le hn]

theorem price (hn : threshold ≤ N) (he : Even N) :
    Rank70.debit N + panelCredit N ≤ Reduction74.cost N +
      0.005440019503287 * H N + (41/566 + 589/2547) * totalErr N := by
  unfold Reduction74.cost panelCredit
  linarith only [Panel74.priced hn he]

def tripleCredit (N : ℕ) : ℝ :=
  3 * (Base58.triples N -
    (0.00749985724539 * (H N + 0.99999999999 * (H N / Real.log N)) - 3 * totalErr N))

theorem triple_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ tripleCredit N := by
  unfold tripleCredit
  linarith only [R71A13.triples_with_log_finer hn he]

def direct (N : ℕ) : ℝ :=
  0.6185839394657493122510436 * H N + 0.6266453657530950042826383 * (H N / Real.log N) +
    MarkedRank74.saved N + panelCredit N + tripleCredit N -
    (34.7307399 + 41/566 + 589/2547) * totalErr N - Reduction74.cost N

theorem lower (hn : threshold ≤ N) (he : Even N) {b : ℝ} (hb : Band59.index ≤ b) :
    direct N < (D b N : ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn hb))
  unfold direct tripleCredit
  linarith only [MarkedRank74.ranks hn he, price hn he]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    3 * JointRank74.rowNet N + 35.7946184 * (JointRank74.rankNet N + panelCredit N) <
      89.7946184 * (D b170 N : ℝ) := by
  have hr : JointRank74.rankNet N + panelCredit N - 3 * R74PairGrid.unused N <
      (D b170 N : ℝ) := by
    refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
      (by norm_num [Band59.index,b170])))
    unfold JointRank74.rankNet R74PairGrid.unused
    linarith only [MarkedRank74.ranks hn he, price hn he, R71A08.base_tight hn he]
  have hs := R74PairGrid.count_with_bill hn he
  unfold R74PairGrid.bonus at hs
  unfold JointRank74.rowNet JointRank74.rowCredit
  linarith only [hr,hs]

/-- Each lower bound is evaluated at the same N. No addition of
independently maximised savings is used. -/
def best (N : ℕ) : ℝ :=
  max (direct N)
    (max ((JointRank74.rowNet N + 35.7946184 * R74PairGrid.unused N) / 18)
      ((3 * JointRank74.rowNet N + 35.7946184 * (JointRank74.rankNet N + panelCredit N)) /
        89.7946184))

theorem best_lower (hn : threshold ≤ N) (he : Even N) :
    best N < (D b170 N : ℝ) := by
  have hs := R74PairGrid.count_with_bill hn he
  unfold R74PairGrid.bonus at hs
  refine max_lt (lower hn he (by norm_num [Band59.index,b170])) (max_lt ?_ ?_)
  · unfold JointRank74.rowNet JointRank74.rowCredit
    linarith only [hs]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 89.7946184), mul_comm (↑(D b170 N) : ℝ)]
    exact joint hn he

def row (N : ℕ) : ℝ :=
  (JointRank74.rowNet N + 35.7946184 * R74PairGrid.unused N) / 18

/-- After retaining actual cubic slack the third option is dominated. -/
theorem two_routes (hn : threshold ≤ N) (he : Even N) :
    best N = max (direct N) (row N) := by
  have h : JointRank74.rankNet N + panelCredit N - 3 * R74PairGrid.unused N ≤ direct N := by
    unfold JointRank74.rankNet R74PairGrid.unused direct tripleCredit
    linarith only [R71A08.base_tight hn he]
  have h1 : direct N ≤ max (direct N) (row N) := le_max_left _ _
  have h2 : (JointRank74.rowNet N + 35.7946184 * R74PairGrid.unused N) / 18 ≤
      max (direct N) (row N) := le_max_right _ _
  apply le_antisymm
  · refine max_le h1 (max_le h2 ?_)
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 89.7946184)]
    linarith only [h,h1,h2]
  · exact max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))

theorem of_remaining (hn : threshold ≤ N) (he : Even N)
    (h : MarkedReduction74.Remaining N) :
    (3439258 : ℝ) / 10^12 * H N ≤ best N := by
  refine le_trans ?_ (le_max_left _ _)
  unfold MarkedReduction74.Remaining at h
  unfold direct
  linarith only [h,panel_nonneg hn he,triple_nonneg hn he]

theorem printed
    (h : ∀ N : ℕ, Even N → threshold ≤ N → (3439258 : ℝ) / 10^12 * H N ≤ best N) :
    Statement312 :=
  fun N he hn => lt_of_le_of_lt (h N he hn) (best_lower hn he)

end Article169.Retained74
