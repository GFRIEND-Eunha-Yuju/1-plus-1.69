import Route60.Pool60

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6500000
open scoped Classical

namespace Article169.R62Q03

open Finset Filter Sift Tables
variable {N : ℕ}

/-- The first branch of Pool60.sufficient, isolated for a producer search. -/
def firstBranch (N : ℕ) : Prop :=
  Sharp54.bill N - 5.3207547 * Third58.refund N ≤
    60.91237722627 * H N

/-- The exact reserve balance that would feed the first branch through BQ06.charged. -/
def balance (N : ℕ) : Prop :=
  Top.total N + 38.68592337772 * H N ≤
    J07a.credit N + V17.saving N +
      5.3207547 * Third58.refund N +
      18 * (BQ06.credit N + (Q06.diagonal N).card)

/-- The target branch, after expanding Sharp54.bill. -/
theorem normalized :
    firstBranch N ↔
      Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤
        J07a.credit N + V17.saving N +
          5.3207547 * Third58.refund N +
          60.91237722627 * H N := by
  unfold firstBranch Sharp54.bill
  constructor
  · intro h
    linarith [h]
  · intro h
    linarith [h]

/-- The numerical margin available after the wider charged estimate. -/
theorem charged_margin :
    18 * (5.253439218 : ℝ) - 38.68592337772 <
      60.91237722627 := by
  norm_num

/-- A real producer conditional only on the explicit balance missing from Route60. -/
theorem firstBranch_of_charged
    (hn : threshold ≤ N)
    (hc :
      (OffDiagonal.count N : ℝ) + BQ06.credit N +
          (Q06.diagonal N).card ≤ 5.253439218 * H N)
    (hb : balance N) :
    firstBranch N := by
  unfold firstBranch Sharp54.bill
  unfold balance at hb
  linarith only [hc, hb, charged_margin, P13.hpos (above hn)]

/-- The same bridge at the eventual level, with the balance hypothesis kept explicit. -/
theorem eventual_firstBranch_of_eventual_balance
    (hb : ∀ᶠ N : ℕ in atTop, Even N → balance N) :
    ∀ᶠ N : ℕ in atTop, Even N → firstBranch N := by
  filter_upwards [eventually_ge_atTop threshold, BQ06.eventual_charged, hb]
    with N hn hc hbalance he
  exact firstBranch_of_charged hn (hc he) (hbalance he)

end Article169.R62Q03

