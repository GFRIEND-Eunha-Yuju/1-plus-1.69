import C86N02
import C86N11
import C86N13
import C86N18
import Close86

/-! Combine the corrected direct argument with the exact signed mixed
price. Use the actual short count and the unused part of the product
bound. No lower bound for the anchor contribution is needed here. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.Balance87
open Real Finset Charge55
open Close86 (gap)
open B86N11 (due refund)
variable {N : ℕ}

def productSlack (N : ℕ) := 2.854462295816931 * H N - (OffDiagonal.count N:ℝ)

def credit (N : ℕ) :=
    0.990079189835159897 * (H N / log N) +
    0.178 * ((Band59.short N).card + C86N18.retained N + productSlack N)

theorem credit_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ credit N := by
  unfold credit productSlack
  linarith only [Product86.off_diagonal hn he,C86N18.retained_nn hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N),
    Nat.cast_nonneg (α:=ℝ) (Band59.short N).card]

theorem direct (hn : threshold ≤ N) (he : Even N) :
    0.445044440058724178 * H N + credit N <
      Balance78.charge N - Balance78.rebate N - 0.356 * A78N17.plus00 N +
        0.178 * gap N := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have hp := P13.hpos (above hn)
  unfold credit productSlack C86N18.retained B81N20.margin gap
  linarith only [C86N18.error a hn,C86N11.triple_cap hn he,A85N12.balance a hn he,
    A79N04.book hn,Balance78.separate hn,hp,div_nonneg hp.le (log_natCast_nonneg N)]

def thinNet (N : ℕ) := due N - refund N - credit N

theorem thin_bound (hn : threshold ≤ N) (he : Even N) :
    0.362632359159724178 * H N < thinNet N + 0.178 * gap N := by
  unfold thinNet
  linarith only [direct hn he,C86N13.high hn he]

def remainder (N : ℕ) := C86N02.rest N - (refund N + C86N02.saved N) - credit N

theorem reduced (hn : threshold ≤ N) (he : Even N) :
    0.279492359159724178 * H N < remainder N + 0.178 * gap N := by
  have h := thin_bound hn he
  unfold thinNet at h
  unfold remainder
  linarith only [h,C86N02.thin_upper hn he]

theorem sufficient (hn : threshold ≤ N) (he : Even N)
    (h : remainder N ≤ 0.279492359159724178 * H N ∨
      thinNet N ≤ 0.362632359159724178 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply sub_pos.mp
  change 0 < gap N
  rcases h with h|h
  · linarith only [h,reduced hn he]
  linarith only [h,thin_bound hn he]

theorem gross (hn : threshold ≤ N) (he : Even N)
    (h : C86N02.rest N ≤ 0.279492359159724178 * H N ∨
      due N ≤ 0.362632359159724178 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply sufficient hn he
  rcases h with h|h
  · left
    unfold remainder
    linarith only [h,C86N02.saved_nn hn,B86N11.refund_nn hn,credit_nn hn he]
  right
  unfold thinNet
  linarith only [h,B86N11.refund_nn hn,credit_nn hn he]

#print axioms direct
#print axioms thin_bound
#print axioms reduced
#print axioms gross
end Article169.Balance87
