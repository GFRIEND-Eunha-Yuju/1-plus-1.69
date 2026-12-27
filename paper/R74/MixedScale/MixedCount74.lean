import MixedPool74
import Count74

/-! Cancel first-band triples against the rank bound. The resulting
inequality still needs an estimate of the remaining expenses. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.MixedScale74
open Finset Filter Real Sift Charge55
variable {N : ℕ}

/-- Match Count74's logarithmic correction by spending less than
181 / 10^20 of the leading coefficient. -/
theorem unpriced (hn : threshold ≤ N) (he : Even N) :
    65.78853163830933113 * H N + Count74.correction N -
      35.7946184 * Base58.triples N - 298.84812300000018 * totalErr N <
        sumAP N (small N ordinary) (Joint.combined N) := by
  have hp := mixed hn he
  have ha := all_scaled hn he
  have h := P13.hpos (above hn)
  have hq : H N / log N ≤ H N / 10^20 :=
    div_le_div_of_nonneg_left h.le (by positivity) (by linarith only [K15.huge hn])
  unfold mass at hp ha
  unfold Count74.correction
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [Tail74.moments hn, Pool74.reserve_lower hn he,
    R71A08.anchor_full_tight hn he, R66A08.pair01 hn he, R66A08.pair02 hn he,
    Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he,
    R70A12.root_complement hn he, R70A12.singles_marked hn he, hp, ha,
    R71A08.base_tight hn he, h, hq]

theorem rows (hn : threshold ≤ N) (he : Even N) :
    65.78853163830933112 * H N + Count74.correction N -
      35.7946184 * Base58.triples N - 298.84812300000018 * totalErr N -
      Sharp54.bill N < 18 * (D b170 N : ℝ) := by
  unfold Sharp54.bill
  linarith only [unpriced hn he, Sharp54.account hn, P13.hpos (above hn)]

def expenses (N : ℕ) : ℝ :=
  3 * (Sharp54.bill N - Count74.correction N) +
    35.7946184 * (Rank70.debit N - 0.60414579401715 * (H N / log N))

theorem joint (hn : threshold ≤ N) (he : Even N) :
    218.8763846730992592 * H N - expenses N -
      1817.5663848701547 * totalErr N < 89.7946184 * (D b170 N : ℝ) := by
  have hs : ((Band59.short N).card : ℝ) ≤ (D b170 N : ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index, b170]))
  unfold expenses
  linarith only [rows hn he, Count74.ranks hn he, hs, P13.hpos (above hn)]

/-- This gives a new sufficient budget without supplying a bound on expenses. -/
theorem count_of_expenses (hn : threshold ≤ N) (he : Even N)
    (h : expenses N + 1817.5663848701547 * totalErr N ≤ 218.87607584623957 * H N) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  linarith only [joint hn he, h, P13.hpos (above hn)]

theorem improves_joint_budget (hn : threshold ≤ N) :
    (3 * 65.04541355132990154 + 35.7946184 * 0.663223573817642) * H N -
        (3 * 469.11068400000018 + 35.7946184 * 16.7307399) * totalErr N +
        0.00000045356313 * H N + 188.6361174 * totalErr N <
      218.87607584623957 * H N - 1817.5663848701547 * totalErr N := by
  linarith only [P13.hpos (above hn)]

end Article169.MixedScale74
