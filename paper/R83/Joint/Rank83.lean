import Close82
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2500000
open scoped Classical

namespace Article169.Rank83
open Charge55 B81N14
open private Article169.B81N14.mixed_price
  Article169.B81N14.grouped from B81N14
open private Article169.A77N16.exact0 from A77N16

def net (N : ℕ) :=
  kept N - A81N20.recovered N +
  (B81N20.recovered N - B81N20.margin N) +
  (B81N19.combined N - A80N19.offGain80 N)

set_option maxHeartbeats 12000000 in
theorem joint {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    0.200567437157778955 * H N +
    6.189014563191332845 * (H N / Real.log N) -
    3.00000000000004 * totalErr N -
    remaining N + net N < (D b170 N : ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have ha := aggregate true hn
  norm_num [third, fourth, side] at ha
  have hg := Article169.B81N14.grouped N
  unfold baseErr at hg
  unfold net remaining kept refund common
    A79N08.higher B81N20.margin
  linarith only [hp, hh, ha, hg, before hn he,
    B81N20.balance hn he, B81N19.off_diagonal hn he,
    A79N04.book hn, Balance78.separate hn,
    Article169.B81N14.mixed_price hn he,
    Article169.A77N16.exact0 hn he,
    A81N18.Reserve.third_joint hn he,
    A81N18.Reserve.fourth_sharp hn he,
    A81N14.signed_eq N, low_price hn he]

#print axioms joint

